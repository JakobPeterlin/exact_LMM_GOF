# The fixed-part process with the structured whitener of the implementation (F_C, the package's
# default, `whitening=:cholesky`) against the symmetric root V̂^{-1/2} of the theory (F,
# `whitening=:symmetric`), on the paper's own replicates and with the same secondary draws
# (round-8 referee request, 17 October 2026): nested and crossed designs, H0, the omitted x1^2
# (F's power) and the omitted subject slope (F at its size), ML fits, B = 999, the six scales and
# the minimum-p rule.  The O-type processes do not depend on the whitener and are not recorded.
#
#   GOFLMM_PROJECTION=P1 julia +1.12 --project=. scripts/whitener_compare.jl [workers=8] [reps=1000] [reps4000=300] [chunk=50] [ns=250,1000,4000] [designs=nested,crossed] [hypotheses=H0,fixed,slope1] [smoke=0] [copy=1]
#
# One job = one chunk of replicates of one scenario at one n, saved to
# data/sims/whitener/<design>/<hypothesis>/chunk=…_n=….jld2 (finished chunks are skipped).  Summaries:
#   data/exp_pro/whitener/whitener_rates.csv   rejection rates of F_C and F, the paired difference and its
#                                              standard error, the agreement of the decisions and the mean |Δp| per cell
#   data/exp_pro/whitener/whitener_replicates.csv   singular flag, times, status per replicate
#   tables/whitener/whitener-compare.tex       the table of the supplement (and a copy in ../paper/tables/)
using DrWatson
@quickactivate "GOFLMMSimulations"
using Distributed, Dates, Printf

kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
const SMOKE = get(kv, :smoke, "0") == "1"
const NWORKERS = SMOKE ? 1 : parse(Int, get(kv, :workers, "8"))
const REPS = SMOKE ? 2 : parse(Int, get(kv, :reps, "1000"))
const REPS4000 = SMOKE ? 2 : parse(Int, get(kv, :reps4000, "300"))
const CHUNK = SMOKE ? 2 : parse(Int, get(kv, :chunk, "50"))
const NS = parse.(Int, split(get(kv, :ns, SMOKE ? "250" : "250,1000,4000"), ','))
const DESIGNS_W = Symbol.(split(get(kv, :designs, "nested,crossed"), ','))
const HYPS_W = Symbol.(split(get(kv, :hypotheses, "H0,fixed,slope1"), ','))
const COPY = get(kv, :copy, "1") == "1"
const RAW = datadir("sims", SMOKE ? "whitener_smoke" : "whitener")
const OUT = datadir("exp_pro", SMOKE ? "whitener_smoke" : "whitener")
const TAB = projectdir("tables", "whitener")

NWORKERS > 1 && addprocs(NWORKERS; exeflags=["--project=$(projectdir())", "--threads=1"],
    env=["VECLIB_MAXIMUM_THREADS" => "1", "OPENBLAS_NUM_THREADS" => "1", "GOFLMM_PROJECTION" => "P1"])

@everywhere using DrWatson
@everywhere begin
    using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, JLD2, CSV, Random, Statistics, LinearAlgebra, Printf, Dates
    using GOFLMMSimulations: replicate_seed, weights_label, SCALES, build_scenario, DEFAULT_EFFECTS
    using GOFLMM: paper_lmm, redraw!
    const PAPER_SEED = 20260925                      # the seed of the paper configuration (src/configs.jl)

    Base.@kwdef struct WJob
        design::Symbol
        hypothesis::Symbol
        n::Int
        chunk::Int
        reps::UnitRange{Int}
        n_p::Int = 1000
        raw::String
    end
    wfile(job::WJob) = joinpath(job.raw, string(job.design), string(job.hypothesis), savename((; n=job.n, chunk=job.chunk), "jld2"))

    "Both F processes of every replicate of the job: the p-values of F_C (`p_C`) and of the symmetric-root F (`p_S`)."
    function run_w_job(job::WJob)
        (; design, hypothesis, n, n_p) = job
        sc = build_scenario(design, hypothesis, n, DEFAULT_EFFECTS)
        lmd = paper_lmm(sc.levels, n, sc.β, sc.σ; mfit=sc.mfit)
        wsC = nothing; wsS = nothing
        labels_w = [weights_label(λ, true) for λ in SCALES]
        pv = (rep=Int[], statistic=String[], weights=String[], p_C=Float64[], p_S=Float64[])
        rp = (rep=Int[], singular=Bool[], same_draws=Bool[], t_fit=Float64[], t_C=Float64[], t_S=Float64[], status=String[])
        for r in job.reps
            Random.seed!(replicate_seed(PAPER_SEED, design, n, r))
            try
                redraw!(lmd, sc.levels)                                 # the paper's data set
                t_fit = @elapsed fm = GOFLMM.fit(lmd; REML=false, progress=false)
                rng_draw = copy(Random.default_rng())                   # the same secondary draws for both whiteners
                t_C = @elapsed begin
                    lmmC = GOFLMM.LMM_P1(fm; whitening=:cholesky)
                    gC = wsC === nothing ? gof(lmmC, n_p, SCALES; relative=true, processes=false) : gof(wsC, lmmC, SCALES; relative=true)
                end
                wsC = gC
                copy!(Random.default_rng(), rng_draw)
                t_S = @elapsed begin
                    lmmS = GOFLMM.LMM_P1(fm; whitening=:symmetric)
                    gS = wsS === nothing ? gof(lmmS, n_p, SCALES; relative=true, processes=false) : gof(wsS, lmmS, SCALES; relative=true)
                end
                wsS = gS
                same = gS.ws.Ξ0 == gC.ws.Ξ0
                for (k, w) in enumerate(labels_w), s in 1:2
                    push!(pv.rep, r); push!(pv.statistic, s == 1 ? "KS" : "CvM"); push!(pv.weights, w)
                    push!(pv.p_C, gC.p_vals[s, 1, k]); push!(pv.p_S, gS.p_vals[s, 1, k])
                end
                for s in 1:2
                    push!(pv.rep, r); push!(pv.statistic, s == 1 ? "KS" : "CvM"); push!(pv.weights, "minp")
                    push!(pv.p_C, gC.p_minp[s, 1]); push!(pv.p_S, gS.p_minp[s, 1])
                end
                push!(rp.rep, r); push!(rp.singular, issingular(fm)); push!(rp.same_draws, same)
                push!(rp.t_fit, t_fit); push!(rp.t_C, t_C); push!(rp.t_S, t_S); push!(rp.status, "ok")
            catch err
                err isa InterruptException && rethrow()
                msg = first(sprint(showerror, err), 300)
                @warn "whitener comparison failed" design hypothesis n r msg
                push!(rp.rep, r); push!(rp.singular, false); push!(rp.same_draws, false)
                push!(rp.t_fit, NaN); push!(rp.t_C, NaN); push!(rp.t_S, NaN); push!(rp.status, msg)
            end
        end
        return DataFrame(pv), DataFrame(rp)
    end

    function run_and_save_w(job::WJob)
        t = @elapsed (pv, rp) = run_w_job(job)
        mkpath(dirname(wfile(job)))
        jldsave(wfile(job); pv, rp, design=string(job.design), hypothesis=string(job.hypothesis), n=job.n, chunk=job.chunk)
        return t
    end
end

function logline(msg)
    line = string(Dates.format(now(), "yyyy-mm-dd HH:MM:SS"), "  ", msg)
    println(line); flush(stdout)
    mkpath(RAW)
    open(io -> println(io, line), joinpath(RAW, "log.txt"), "a")
end

## ---------------------------------------------------------------- run
jobs = WJob[]
for d in DESIGNS_W, h in HYPS_W, n in NS
    reps = n >= 4000 ? REPS4000 : REPS
    for (c, lo) in enumerate(1:CHUNK:reps)
        push!(jobs, WJob(; design=d, hypothesis=h, n, chunk=c, reps=lo:min(lo + CHUNK - 1, reps), raw=RAW))
    end
end
todo = filter(j -> !isfile(wfile(j)), jobs)
sort!(todo; by=j -> -j.n)
logline("whitener comparison: $(length(todo)) jobs to run ($(length(jobs) - length(todo)) done), $NWORKERS worker(s); reps $REPS ($REPS4000 at n = 4000), chunk $CHUNK, ns $NS")
t0 = time()
ndone = Threads.Atomic{Int}(0)
if !isempty(todo)
    if NWORKERS > 1
        queue = copy(todo)
        lk = ReentrantLock()
        @sync for w in workers()
            @async while true
                job = lock(lk) do
                    isempty(queue) ? nothing : popfirst!(queue)
                end
                job === nothing && break
                try
                    t = remotecall_fetch(run_and_save_w, w, job)
                    Threads.atomic_add!(ndone, 1)
                    logline(@sprintf("[%d/%d] %s/%s n=%d chunk %d: %.1f s (elapsed %.2f h)", ndone[], length(todo), job.design, job.hypothesis, job.n, job.chunk, t, (time() - t0) / 3600))
                catch err
                    logline("FAILED $(job.design)/$(job.hypothesis) n=$(job.n) chunk $(job.chunk): " * first(sprint(showerror, err), 500))
                end
            end
        end
    else
        for job in todo
            t = run_and_save_w(job)
            logline(@sprintf("%s/%s n=%d chunk %d: %.1f s", job.design, job.hypothesis, job.n, job.chunk, t))
        end
    end
    logline(@sprintf("whitener comparison: finished %d jobs in %.2f h", length(todo), (time() - t0) / 3600))
end
NWORKERS > 1 && rmprocs(workers())

## ---------------------------------------------------------------- summaries
pvs = DataFrame[]; rps = DataFrame[]
for job in jobs
    isfile(wfile(job)) || continue
    f = load(wfile(job))
    pv = copy(f["pv"]); rp = copy(f["rp"])
    for df in (pv, rp)
        df.design .= string(job.design); df.hypothesis .= string(job.hypothesis); df.n .= job.n
    end
    push!(pvs, pv); push!(rps, rp)
end
pv = reduce(vcat, pvs); rp = reduce(vcat, rps)
const α = 0.05
rates = combine(groupby(pv, [:design, :hypothesis, :n, :statistic, :weights]),
    nrow => :reps,
    :p_C => (p -> mean(p .<= α)) => :rate_C,
    :p_S => (p -> mean(p .<= α)) => :rate_S,
    [:p_C, :p_S] => ((a, b) -> mean((b .<= α) .- (a .<= α))) => :diff_SmC,
    [:p_C, :p_S] => ((a, b) -> (x = (b .<= α) .- (a .<= α); sqrt(var(x) / length(x)))) => :se_SmC,
    [:p_C, :p_S] => ((a, b) -> mean((a .<= α) .== (b .<= α))) => :agree,
    [:p_C, :p_S] => ((a, b) -> mean(abs.(a .- b))) => :mean_abs_dp,
    [:p_C, :p_S] => ((a, b) -> maximum(abs.(a .- b))) => :max_abs_dp)
sing = combine(groupby(rp, [:design, :hypothesis, :n]), :singular => mean => :singular, :same_draws => all => :same_draws,
    :t_C => mean => :t_C, :t_S => mean => :t_S, :status => (s -> count(!=("ok"), s)) => :failed)
mkpath(OUT)
CSV.write(joinpath(OUT, "whitener_rates.csv"), rates)
CSV.write(joinpath(OUT, "whitener_replicates.csv"), rp)
println(nrow(rp), " replicates, ", count(!=("ok"), rp.status), " failed; same draws in every replicate: ", all(sing.same_draws))
show(sing; allrows=true, allcols=true, truncate=0); println()
show(filter(r -> r.statistic == "CvM" && r.weights in ("indicator", "minp"), rates); allrows=true, allcols=true, truncate=0); println()
@printf("CvM, I and D: max |rate_S - rate_C| = %.3f; max mean|Δp| = %.4f; min agreement = %.3f\n",
    (s = filter(r -> r.statistic == "CvM" && r.weights in ("indicator", "minp"), rates); maximum(abs.(s.diff_SmC))), maximum(s.mean_abs_dp), minimum(s.agree))

## ---------------------------------------------------------------- the table of the supplement
f3s(x) = replace(@sprintf("%.3f", x), r"^0\." => ".")
HYP_SHORT = Dict("H0" => "\$H_0\$", "fixed" => "\$x_1^2\$", "slope1" => "slope 1", "slope2" => "slope 2")
cellrow(d, h, n, s, w) = (r = filter(x -> x.design == d && x.hypothesis == h && x.n == n && x.statistic == s && x.weights == w, rates); nrow(r) == 1 ? r[1, :] : nothing)
io = IOBuffer()
println(io, "\\begin{table}[htbp]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{2.4pt}")
reps_small = any(rates.n .< 4000) ? maximum(rates.reps[rates.n .< 4000]) : maximum(rates.reps)
reps_large = any(rates.n .== 4000) ? maximum(rates.reps[rates.n .== 4000]) : reps_small
println(io, "\\caption{The fixed-part process with the symmetric root \$\\widehat{\\bm V}^{-1/2}\$, the whitener of \$F\$ (S), and with the structured factor of the one-level implementation (\$F_{\\rm C}\$, C): rejection rates at \$\\alpha=0.05\$ on the first $(reps_small) replicates of the paper's study at \$n=250\$ and 1000 and the first $(reps_large) at \$n=4000\$ (ML fits, \$B=999\$, the same Gaussian draws for both), with indicator weights (I) and the minimum-\$p\$ rule (D); ``agree'' is the share of replicates in which the two CvM tests with the minimum-\$p\$ rule reach the same decision and \$\\overline{|\\Delta p|}\$ the mean absolute difference of their \$p\$-values. Hypotheses: \$H_0\$; \$x_1^2\$, the quadratic term omitted from the fit; slope 1, the subject slope omitted. Monte Carlo standard error of a rate at most $(@sprintf("%.3f", sqrt(0.25 / reps_large))) ($(@sprintf("%.3f", sqrt(0.05 * 0.95 / reps_small))) at the nominal level with $(reps_small) replicates); the paired standard error of a difference is smaller. Leading zeros are omitted.}")
println(io, "\\label{tab:whitener-compare}")
println(io, "\\begin{tabular}{@{}llr rrrr rrrr rr@{}}\n\\toprule")
println(io, " & & & \\multicolumn{4}{c}{KS} & \\multicolumn{4}{c}{CvM} & & \\\\")
println(io, "\\cmidrule(lr){4-7}\\cmidrule(lr){8-11}")
println(io, " & & & \\multicolumn{2}{c}{I} & \\multicolumn{2}{c}{D} & \\multicolumn{2}{c}{I} & \\multicolumn{2}{c}{D} & & \\\\")
println(io, "\\cmidrule(lr){4-5}\\cmidrule(lr){6-7}\\cmidrule(lr){8-9}\\cmidrule(lr){10-11}")
println(io, "design & hypothesis & \$n\$ & C & S & C & S & C & S & C & S & agree & \$\\overline{|\\Delta p|}\$ \\\\\n\\midrule")
ds = [string(d) for d in DESIGNS_W if string(d) in unique(rates.design)]
for (i, d) in enumerate(ds)
    hyps = [string(h) for h in HYPS_W if string(h) in unique(rates.hypothesis[rates.design .== d])]
    ns = sort(unique(rates.n[rates.design .== d]))
    first_d = true
    for (j, h) in enumerate(hyps), (k, n) in enumerate(ns)
        cells = String[]
        for s in ("KS", "CvM"), w in ("indicator", "minp")
            r = cellrow(d, h, n, s, w)
            push!(cells, r === nothing ? "--" : f3s(r.rate_C)); push!(cells, r === nothing ? "--" : f3s(r.rate_S))
        end
        r = cellrow(d, h, n, "CvM", "minp")
        println(io, first_d ? "\\multirow{$(length(hyps) * length(ns))}{*}{$d}" : "", " & ", k == 1 ? "\\multirow{$(length(ns))}{*}{$(HYP_SHORT[h])}" : "", " & ", n, " & ",
            join(cells, " & "), " & ", r === nothing ? "--" : f3s(r.agree), " & ", r === nothing ? "--" : @sprintf("%.3f", r.mean_abs_dp), " \\\\")
        first_d = false
        (k == length(ns) && j < length(hyps)) && println(io, "\\addlinespace[1pt]")
    end
    i < length(ds) && println(io, "\\midrule")
end
println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
tex = String(take!(io))
mkpath(TAB)
write(joinpath(TAB, "whitener-compare.tex"), tex)
paper_tables = joinpath(dirname(projectdir()), "tables")
copied = COPY && !SMOKE && isdir(paper_tables)
copied && write(joinpath(paper_tables, "whitener-compare.tex"), tex)
println("wrote ", joinpath(TAB, "whitener-compare.tex"), copied ? " (+ copy in paper/tables)" : "")
