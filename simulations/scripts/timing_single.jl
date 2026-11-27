# Running times of one complete test on one thread.
#
#   VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 julia +1.12 --project=. -t 1 scripts/timing_single.jl
#
# One replicate each: the kb07 random-intercept model (n = 1789, ML fit of the application) and the
# nested and crossed designs under H0 at n = 4000 and 32,000 (replicate 1 of the paper's seeds, ML
# fit). The test is the complete test of the paper: the four processes F, O, O_1, O_2, both
# statistics, indicator weights, the five relative scales and the minimum-p rule, B = 999 Gaussian
# secondary processes, with the paths not stored (as in the simulations). Reported separately:
#   t_fit     the ML fit (MixedModels),
#   t_prep    the package's model structures (blocked Cholesky factorizations of ZᵀZ, ZλᵀZλ and
#             S = I + ZλᵀZλ, the square-root factor of V̂ and Xᵀ V̂⁻¹ X): GOFLMM.LMM(fm),
#   t_chol    the structured Cholesky step of the F whitening alone (S = L D Lᵀ and its G factors),
#   t_whiten  the whitening of the B + 1 pseudo-residuals in the random-effect space (apply_B! on
#             the n_p × q matrix), the per-test cost of F beyond the projections,
#   t_test    the test proper (gof: draws, reductions, solves, marks, all scales and statistics,
#             p-values and the data-driven rules).
# "Test excluding the fit" = t_prep + t_test, "including the fit" = t_fit + t_prep + t_test. Every
# case is run twice and the second run is reported (the first includes compilation).
# Writes tables/benchmark/timing.{tex,csv} and a copy of the .tex in ../paper1/tables/.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Printf, Random, LinearAlgebra
using GOFLMMSimulations: SCALES, APPLICATIONS, EFFECTS_CODING, replicate_seed
BLAS.set_num_threads(1)
Threads.nthreads() == 1 || @warn "run with -t 1 for single-thread timings" Threads.nthreads()
println("Julia threads: ", Threads.nthreads(), ", BLAS: ", BLAS.get_config(), ", VECLIB_MAXIMUM_THREADS=", get(ENV, "VECLIB_MAXIMUM_THREADS", "unset"))
const n_p = 1000

"Time the parts of one complete test of the fitted model `fm`."
function time_test(fm)
    GC.gc()
    t_prep = @elapsed lmm = GOFLMM.LMM(fm)
    t_chol = @elapsed begin
        chol_S = GOFLMM.calculate_S(lmm.ran_efs, lmm.nestedness)
        GOFLMM.SqrtFactor(chol_S)
    end
    t_test = @elapsed g = gof(lmm, n_p, SCALES; relative=true, processes=false)
    q = size(lmm.chol_B, 1)
    M = randn(size(g.ws.Ξ1, 1), q)
    M2 = similar(M)
    t_whiten = @elapsed GOFLMM.apply_B!(M2, M, lmm.sqrtV)
    return (; q, t_prep, t_chol, t_whiten, t_test, p_O_CvM=g.p_vals[2, 2, 1])
end

rows = NamedTuple[]

function record!(label, n, fitter)
    local res, t_fit
    for pass in 1:2                                   # the first pass compiles
        t_fit = @elapsed fm = fitter()
        res = time_test(fm)
        pass == 2 && push!(rows, (; case=label, n, res.q, t_fit, res.t_prep, res.t_chol, res.t_whiten, res.t_test,
            t_excl_fit=res.t_prep + res.t_test, t_incl_fit=t_fit + res.t_prep + res.t_test))
    end
    @printf("%-28s n=%6d q=%6d  fit %.3f  prep %.3f (chol S %.3f)  whiten %.3f  test %.3f  | excl. fit %.3f, incl. fit %.3f s\n",
        label, n, res.q, t_fit, res.t_prep, res.t_chol, res.t_whiten, res.t_test, res.t_prep + res.t_test, t_fit + res.t_prep + res.t_test)
end

# kb07, random-intercept model
let df = load_dataset(:kb07), f = last(APPLICATIONS[:kb07][1]), contrasts = EFFECTS_CODING[:kb07]
    record!("kb07, intercepts", nrow(df), () -> fit(MixedModel, f, df; contrasts, progress=false))
end

# the simulation designs under H0, replicate 1
for design in (:nested, :crossed), n in (4000, 32000)
    sc = build_scenario(design, :H0, n)
    lmd = GOFLMM.paper_lmm(sc.levels, n, sc.β, sc.σ; mfit=sc.mfit)
    record!("$design, H0", n, () -> begin
        Random.seed!(replicate_seed(20260925, design, n, 1))
        GOFLMM.redraw!(lmd, sc.levels)
        GOFLMM.fit(lmd; REML=false, progress=false)
    end)
end

tm = DataFrame(rows)
out = projectdir("tables", "benchmark")
mkpath(out)
CSV.write(joinpath(out, "timing.csv"), tm)

fmt(x) = @sprintf("%.3f", x)
io = IOBuffer()
println(io, "\\begin{table}[htbp]\n\\centering\n\\footnotesize\n\\setlength{\\tabcolsep}{3pt}")
println(io, "\\caption{Wall-clock times in seconds of one complete test on a single thread (Apple M2 Ultra; Julia 1.12, Accelerate BLAS): " *
            "the four processes, both statistics, indicator weights, the five relative scales and the minimum-\$p\$ rule, \$B=999\$ Gaussian " *
            "secondary processes; ML fits, one replicate each, after a warm-up run. \$q\$ is the number of random-effect columns. " *
            "``fit'' is the ML fit (MixedModels.jl); ``struct.'' the package's model structures (the blocked Cholesky factorizations and " *
            "\$\\bm X^{\\mathsf T}\\widehat{\\bm V}^{-1}\\bm X\$), of which ``Chol.\\,\$S\$'' is the structured factorization " *
            "\$\\bm S=\\bm I+\\bm Z_\\lambda^{\\mathsf T}\\bm Z_\\lambda\$ behind the \$F\$ whitening; ``whiten'' the whitening of the \$B+1\$ " *
            "pseudo-residuals in the random-effect space; ``test'' the remainder of the test (draws, projections, marks, all scales, statistics, " *
            "\$p\$-values); ``excl.'' = struct.\\ + test is the test without the fit and ``incl.'' includes the fit.}")
println(io, "\\label{tab:timing}")
println(io, "\\begin{tabular}{@{}lrrrrrrrrr@{}}\n\\toprule")
println(io, "Case & \$n\$ & \$q\$ & fit & struct. & Chol.\\,\$S\$ & whiten & test & excl. & incl. \\\\\n\\midrule")
for r in eachrow(tm)
    println(io, replace(r.case, "_" => "\\_"), " & ", r.n, " & ", r.q, " & ", fmt(r.t_fit), " & ", fmt(r.t_prep), " & ", fmt(r.t_chol), " & ",
        fmt(r.t_whiten), " & ", fmt(r.t_test), " & ", fmt(r.t_excl_fit), " & ", fmt(r.t_incl_fit), " \\\\")
end
println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
tex = String(take!(io))
write(joinpath(out, "timing.tex"), tex)
paper_tables = joinpath(dirname(projectdir()), "tables")
isdir(paper_tables) && write(joinpath(paper_tables, "timing.tex"), tex)
show(tm; allrows=true, allcols=true)
println("\nwrote ", joinpath(out, "timing.tex"))
