# Timings of the two fixed-part whiteners (author's question, 17 October 2026): for every design of
# the paper and n in `ns`, one replicate of the paper's data is fitted by ML, and the construction
# of the package model with the structured Cholesky factor (`whitening=:cholesky`, F_C) and with the
# symmetric root (`whitening=:symmetric`) and the full test (B = 999, the six scales, all processes)
# with each are timed (minimum of `repeats` runs after a warm-up), on one BLAS thread as in the
# workers of the study. Also recorded: the number of random-effect columns q and the size of the
# largest connected component of the grouping graph, which is the dimension of the symmetric
# eigenproblem, and the resident memory after each construction.
#
#   VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 GOFLMM_PROJECTION=P1 julia +1.12 -t 1 --project=. scripts/whitener_timing.jl [ns=1000,4000,16000,32000] [designs=single,nested,crossed,finite,three] [repeats=2]
#
# Writes data/exp_pro/whitener/whitener_timing.csv.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Random, Statistics, LinearAlgebra, Printf
using GOFLMMSimulations: replicate_seed, SCALES, build_scenario, DEFAULT_EFFECTS
using GOFLMM: paper_lmm, redraw!

kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
const NS = parse.(Int, split(get(kv, :ns, "1000,4000,16000,32000"), ','))
const DES = Symbol.(split(get(kv, :designs, "single,nested,crossed,finite,three"), ','))
const REPEATS = parse(Int, get(kv, :repeats, "2"))
const PAPER_SEED = 20260925
BLAS.set_num_threads(1)
println("BLAS threads: ", BLAS.get_num_threads(), "; Julia threads: ", Threads.nthreads())

rss_gb() = Sys.maxrss() / 2^30
largest_component(lmm) = lmm.sqrtV isa GOFLMM.PrincipalRootFactor ? maximum(length, lmm.sqrtV.indices; init=0) : 0
q_of(lmm) = Int(lmm.col_starts[end])

function timeit(f; repeats=REPEATS)
    f()                                            # warm-up (compilation)
    minimum(@elapsed(f()) for _ in 1:repeats)
end

rows = DataFrame(design=String[], n=Int[], q=Int[], component=Int[], t_fit=Float64[],
    t_build_C=Float64[], t_build_S=Float64[], t_gof_C=Float64[], t_gof_S=Float64[], rss_after_S_GB=Float64[])
for n in NS, d in DES
    sc = build_scenario(d, :H0, n, DEFAULT_EFFECTS)
    lmd = paper_lmm(sc.levels, n, sc.β, sc.σ; mfit=sc.mfit)
    Random.seed!(replicate_seed(PAPER_SEED, d, n, 1))
    redraw!(lmd, sc.levels)
    t_fit = timeit(() -> GOFLMM.fit(lmd; REML=false, progress=false); repeats=max(1, REPEATS - (n >= 16000 ? 1 : 0)))   # the ML fit with MixedModels.jl
    fm = GOFLMM.fit(lmd; REML=false, progress=false)
    t_build_C = timeit(() -> GOFLMM.LMM_P1(fm; whitening=:cholesky))
    lmmC = GOFLMM.LMM_P1(fm; whitening=:cholesky)
    t_build_S = timeit(() -> GOFLMM.LMM_P1(fm; whitening=:symmetric))
    lmmS = GOFLMM.LMM_P1(fm; whitening=:symmetric)
    rss = rss_gb()
    Random.seed!(1)
    t_gof_C = timeit(() -> gof(lmmC, 1000, SCALES; relative=true, processes=false); repeats=max(1, REPEATS - (n >= 16000 ? 1 : 0)))
    Random.seed!(1)
    t_gof_S = timeit(() -> gof(lmmS, 1000, SCALES; relative=true, processes=false); repeats=max(1, REPEATS - (n >= 16000 ? 1 : 0)))
    push!(rows, (string(d), n, q_of(lmmS), largest_component(lmmS), t_fit, t_build_C, t_build_S, t_gof_C, t_gof_S, rss))
    @printf("%-8s n=%6d q=%6d component=%6d  fit %7.2f s | build C %7.3f S %7.3f s | gof(B=999) C %7.2f S %7.2f s | test/fit: C %5.2f S %5.2f | S/C %5.2f | rss %.2f GB\n",
        d, n, q_of(lmmS), largest_component(lmmS), t_fit, t_build_C, t_build_S, t_gof_C, t_gof_S, (t_build_C + t_gof_C) / t_fit, (t_build_S + t_gof_S) / t_fit, (t_build_S + t_gof_S) / (t_build_C + t_gof_C), rss)
    flush(stdout)
    GC.gc()
end
mkpath(datadir("exp_pro", "whitener"))
CSV.write(datadir("exp_pro", "whitener", "whitener_timing.csv"), rows)
println("wrote ", datadir("exp_pro", "whitener", "whitener_timing.csv"))
