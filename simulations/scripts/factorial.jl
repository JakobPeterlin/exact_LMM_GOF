# Few-profile factorial scenario (referee request, 2026-10-11): a crossed subjects × items layout with
# one binary factor varying within subjects and within items, as in the kb07 application.
#
#   julia +1.12 --project=. scripts/factorial.jl [workers=16] [reps=1000] [chunk=50] [n_p=1000] [smoke=0]
#
# Data: S subjects × I items, every pair observed once, a_{si} = (−1)^{s+i} ∈ {−1, +1} (half the items
# of every subject and half the subjects of every item at each level),
#   y = β₀ + β₁ a + b₀ₛ + b₁ₛ a + c₀ᵢ + c₁ᵢ a + ε,  β = (1, 0.2), SD(b₀) = 1, SD(b₁) = 0.5, SD(c₀) = 0.7,
#   SD(c₁) = τ, σ = 1, all Gaussian and independent.
# Layouts 56 × 32 (n = 1792, the kb07 size) and 112 × 64 (n = 7168); τ ∈ {0, 0.25, 0.5, 0.75}. Fitted
# model (ML): y ~ 1 + a + (1 + a | subj) + (1 | item), i.e. the item slope is omitted (τ = 0 is the
# null); under τ = 0.5 also the correct model y ~ 1 + a + (1 + a | subj) + (1 + a | item) on the same
# data sets, as a null check. Tests: gof(GOFLMM.LMM(fm), n_p, SCALES; relative=true, processes=false),
# B = n_p − 1 = 999, indicator weights, the five relative scales and the data-driven rules.
# Seeds: Random.seed!(factorial_seed(S, I, τ, r)) before the draws of replicate r (b₀, b₁, c₀, c₁, ε in
# this order, τ = 0 still draws c₁); the fit uses no random numbers and the package's secondary draws
# follow from the same stream, so the correct-model cell at τ = 0.5 uses the data sets and the
# Gaussian draws of the omitted-slope cell at τ = 0.5, and the error draws agree across τ.
# Results: data/sims/factorial/<cell>_chunk=<c>.jld2 (finished chunks are skipped; the raw results are
# not kept); summaries data/exp_pro/factorial/factorial_rates.csv, tables/round2/factorial.{tex,csv}
# and a copy of the table in ../paper/tables/. With the summary stored and no raw results the script
# only rebuilds the table from it; `run=1` simulates again.
using DrWatson
@quickactivate "GOFLMMSimulations"
using Distributed, Dates, Printf
using GOFLMMSimulations: has_raw, run_requested, read_summary, run_provenance

kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
const SMOKE = get(kv, :smoke, "0") == "1"
const RUN = run_requested(ARGS, datadir("sims", (SMOKE ? "factorial_smoke" : "factorial") * (get(ENV, "GOFLMM_PROJECTION", "P") == "P1" ? "R" : "") * (get(ENV, "GOFLMM_WHITENING", "cholesky") == "symmetric" ? "S" : "")),
    datadir("exp_pro", (SMOKE ? "factorial_smoke" : "factorial") * (get(ENV, "GOFLMM_PROJECTION", "P") == "P1" ? "R" : "") * (get(ENV, "GOFLMM_WHITENING", "cholesky") == "symmetric" ? "S" : ""), "factorial_rates.csv"))
const NWORKERS = RUN ? parse(Int, get(kv, :workers, "16")) : 1
const REPS = parse(Int, get(kv, :reps, SMOKE ? "4" : "1000"))
const CHUNK = parse(Int, get(kv, :chunk, SMOKE ? "2" : "50"))
const NP = parse(Int, get(kv, :n_p, SMOKE ? "100" : "1000"))
const COPY = get(kv, :copy, "1") == "1"
ENV["FACTORIAL_ROOT"] = (SMOKE ? "factorial_smoke" : "factorial") * (get(ENV, "GOFLMM_PROJECTION", "P") == "P1" ? "R" : "") * (get(ENV, "GOFLMM_WHITENING", "cholesky") == "symmetric" ? "S" : "")   # the root follows the projection and the whitener

NWORKERS > 1 && addprocs(NWORKERS; exeflags=["--project=$(projectdir())", "--threads=1"],
    env=["VECLIB_MAXIMUM_THREADS" => "1", "OPENBLAS_NUM_THREADS" => "1", "FACTORIAL_ROOT" => ENV["FACTORIAL_ROOT"], "GOFLMM_PROJECTION" => get(ENV, "GOFLMM_PROJECTION", "P")])

@everywhere using DrWatson
@everywhere begin
    using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, JLD2, CSV, Random, Statistics, LinearAlgebra, Printf, Dates
    using GOFLMMSimulations: SCALES, weights_label, weights_rank
end
@everywhere begin                                 # a second block: @formula must be loaded before this block is expanded
    const FACTORIAL_SEED = 20261011
    const LAYOUTS = [(56, 32), (112, 64)]
    const TAUS = [0.0, 0.25, 0.5, 0.75]
    const BETA = (1.0, 0.2)
    const SDS = (b0=1.0, b1=0.5, c0=0.7, σ=1.0)
    const FORMULAS = Dict(:omitted => @formula(y ~ 1 + a + (1 + a | subj) + (1 | item)),
        :correct => @formula(y ~ 1 + a + (1 + a | subj) + (1 + a | item)))

    struct FactorialJob
        S::Int
        I::Int
        τ::Float64
        fit::Symbol                              # :omitted (item slope omitted) or :correct
        chunk::Int
        reps::UnitRange{Int}
        n_p::Int
    end

    cell_name(j::FactorialJob) = "S=$(j.S)_I=$(j.I)_tau=$(j.τ)_fit=$(j.fit)"
    factorial_file(j::FactorialJob) = datadir("sims", ENV["FACTORIAL_ROOT"], cell_name(j) * "_chunk=$(j.chunk).jld2")
    "The seed of replicate r: a function of the layout, τ and r only (not of the fitted model)."
    factorial_seed(S, I, τ, r) = ((Int128(FACTORIAL_SEED) * 1000 + S) * 1000 + I) * 10^8 + round(Int, 100τ) * 10^6 + r

    "The layout: subjects × items, every pair once, a = (−1)^(s+i)."
    function factorial_frame(S, I)
        s = repeat(1:S; inner=I)
        i = repeat(1:I; outer=S)
        a = [isodd(si + ii) ? -1.0 : 1.0 for (si, ii) in zip(s, i)]
        return DataFrame(y=zeros(S * I), a=a, subj=string.(s), item=string.(i), s=s, i=i)
    end

    "Draw y of the data frame: b₀, b₁ (subjects), c₀, c₁ (items), ε, in this order."
    function draw_y!(df, S, I, τ)
        b0 = SDS.b0 .* randn(S)
        b1 = SDS.b1 .* randn(S)
        c0 = SDS.c0 .* randn(I)
        c1 = τ .* randn(I)
        ε = SDS.σ .* randn(nrow(df))
        @. df.y = BETA[1] + BETA[2] * df.a + b0[df.s] + b1[df.s] * df.a + c0[df.i] + c1[df.i] * df.a + ε
        return df
    end

    function run_factorial_job(job::FactorialJob)
        df = factorial_frame(job.S, job.I)
        f = FORMULAS[job.fit]
        ws = nothing
        out = (rep=Int[], process=String[], statistic=String[], weights=String[], p=Float64[], c_sel=Float64[], singular=Bool[],
            degenerate=Bool[], n_distinct_F=Int[], n_distinct_O_item=Int[], n_distinct_O_subj=Int[], t_fit=Float64[], t_gof=Float64[], status=String[])
        push_row!(args...) = foreach(((v, x),) -> push!(v, x), zip(out, args))
        for r in job.reps
            Random.seed!(factorial_seed(job.S, job.I, job.τ, r))
            try
                draw_y!(df, job.S, job.I, job.τ)
                t_fit = @elapsed fm = fit(MixedModel, f, df; REML=false, progress=false)
                lmm = projection_model(fm)
                labels = ["F"; "O"; ["O_" * string(rt.trm.sym) for rt in fm.reterms]]
                singular = issingular(fm)
                t_gof = @elapsed g = ws === nothing ? gof(lmm, job.n_p, SCALES; relative=true, processes=false) :
                                     gof(ws, lmm, SCALES; relative=true)
                ws = g
                nF = length(unique(g.procsF.y))
                nOi = length(unique(g.procsO_ls[findfirst(==("O_item"), labels)-2].y))
                nOs = length(unique(g.procsO_ls[findfirst(==("O_subj"), labels)-2].y))
                # a process whose statistics vanish for the primary and every secondary process at every scale (weight
                # vectors in col(Z), annihilated by P): its p-values are rounding noise
                deg = [maximum(view(g.stats, 1, 1:job.n_p, j, :)) < 1e-9 for j in eachindex(labels)]
                for (k, λ) in enumerate(SCALES), (j, lab) in enumerate(labels), (s, stat) in enumerate(("KS", "CvM"))
                    push_row!(r, lab, stat, weights_label(λ, true), g.p_vals[s, j, k], NaN, singular, deg[j], nF, nOi, nOs, t_fit, t_gof, "ok")
                end
                for (j, lab) in enumerate(labels), (s, stat) in enumerate(("KS", "CvM"))
                    k = g.k_minp[s, j]
                    push_row!(r, lab, stat, "minp", g.p_minp[s, j], k > 0 ? SCALES[k] : NaN, singular, deg[j], nF, nOi, nOs, t_fit, t_gof, "ok")
                    k = g.k_adapt[s, j]
                    push_row!(r, lab, stat, "adaptive", g.p_adapt[s, j], k > 0 ? SCALES[k] : NaN, singular, deg[j], nF, nOi, nOs, t_fit, t_gof, "ok")
                end
            catch err
                err isa InterruptException && rethrow()
                push_row!(r, "", "", "", NaN, NaN, false, false, 0, 0, 0, NaN, NaN, first(sprint(showerror, err), 300))
            end
        end
        return DataFrame(out)
    end

    function run_and_save_factorial(job::FactorialJob)
        file = factorial_file(job)
        isfile(file) && return 0.0
        mkpath(dirname(file))
        t = @elapsed df = run_factorial_job(job)
        meta = Dict("julia" => string(VERSION), "threads" => Threads.nthreads(), "date" => string(now()), "host" => gethostname())
        wsave(file, Dict("results" => df, "job" => Dict("S" => job.S, "I" => job.I, "tau" => job.τ, "fit" => string(job.fit), "chunk" => job.chunk,
            "reps" => [first(job.reps), last(job.reps)], "n_p" => job.n_p), "meta" => meta))
        GC.gc()
        return t
    end
end

function logline(msg)
    line = string(Dates.format(now(), "yyyy-mm-dd HH:MM:SS"), "  ", msg)
    println(line); flush(stdout)
    mkpath(datadir("sims", ENV["FACTORIAL_ROOT"]))
    open(io -> println(io, line), datadir("sims", ENV["FACTORIAL_ROOT"], "log.txt"), "a")
end

## ---------------------------------------------------------------- run

jobs = FactorialJob[]
for (S, I) in LAYOUTS, (τ, fitm) in [[(τ, :omitted) for τ in TAUS]; (0.5, :correct)], c in 1:cld(REPS, CHUNK)
    push!(jobs, FactorialJob(S, I, τ, fitm, c, ((c - 1) * CHUNK + 1):min(c * CHUNK, REPS), NP))
end
RUN || empty!(jobs)
todo = filter(j -> !isfile(factorial_file(j)), jobs)
sort!(todo; by=j -> -j.S * j.I)
RUN && logline("factorial: $(length(todo)) jobs to run ($(length(jobs) - length(todo)) done), $NWORKERS worker(s) × 1 thread; reps $REPS, chunk $CHUNK, n_p $NP")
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
                    t = remotecall_fetch(run_and_save_factorial, w, job)
                    Threads.atomic_add!(ndone, 1)
                    logline(@sprintf("[%d/%d] %s chunk %d: %.1f s (elapsed %.2f h)", ndone[], length(todo), cell_name(job), job.chunk, t, (time() - t0) / 3600))
                catch err
                    logline("FAILED $(cell_name(job)) chunk $(job.chunk): " * first(sprint(showerror, err), 500))
                end
            end
        end
    else
        for job in todo
            t = run_and_save_factorial(job)
            logline(@sprintf("%s chunk %d: %.1f s", cell_name(job), job.chunk, t))
        end
    end
    logline(@sprintf("factorial: finished %d jobs in %.2f h (%.0f s)", length(todo), (time() - t0) / 3600, time() - t0))
end
NWORKERS > 1 && rmprocs(workers())

## ---------------------------------------------------------------- summaries

root = datadir("sims", ENV["FACTORIAL_ROOT"])
out = datadir("exp_pro", ENV["FACTORIAL_ROOT"])
tabdir = projectdir("tables", "round2" * (get(ENV, "GOFLMM_PROJECTION", "P") == "P1" ? "R" : "") * (get(ENV, "GOFLMM_WHITENING", "cholesky") == "symmetric" ? "S" : ""))
mkpath(out)
mkpath(tabdir)
if has_raw(root)
    dfs = DataFrame[]
    for f in readdir(root)
        endswith(f, ".jld2") || continue
        d = wload(joinpath(root, f))
        df = copy(d["results"])
        job = d["job"]
        nr = nrow(df)
        df.S = fill(Int(job["S"]), nr); df.I = fill(Int(job["I"]), nr); df.tau = fill(Float64(job["tau"]), nr); df.fit = fill(String(job["fit"]), nr)
        push!(dfs, df)
    end
    res = reduce(vcat, dfs)
    ok = filter(r -> r.status == "ok" && !isnan(r.p), res)
    nfail = nrow(unique(filter(r -> r.status != "ok", res), [:S, :I, :tau, :fit, :rep]))
    rates = combine(groupby(ok, [:S, :I, :tau, :fit, :weights, :process, :statistic]),
        nrow => :reps, :p => (p -> mean(p .<= 0.05)) => :rate, :singular => mean => :singular, :degenerate => mean => :degenerate,
        :n_distinct_F => minimum => :n_distinct_F_min, :n_distinct_F => maximum => :n_distinct_F_max,
        :n_distinct_O_item => minimum => :n_distinct_O_item_min, :n_distinct_O_item => maximum => :n_distinct_O_item_max,
        :n_distinct_O_subj => minimum => :n_distinct_O_subj_min, :n_distinct_O_subj => maximum => :n_distinct_O_subj_max,
        :t_fit => mean => :t_fit, :t_gof => mean => :t_gof)
    rates.se = sqrt.(rates.rate .* (1 .- rates.rate) ./ rates.reps)
    sort!(rates, [:S, :tau, :fit, order(:weights; by=weights_rank), :statistic, :process])
    CSV.write(joinpath(out, "factorial_rates.csv"), rates)
    CSV.write(joinpath(out, "provenance.csv"), run_provenance(root))
    CSV.write(joinpath(tabdir, SMOKE ? "factorial-smoke.csv" : "factorial.csv"), rates)
    println(nrow(unique(res, [:S, :I, :tau, :fit, :rep])), " replicates, ", nfail, " failed")
else
    println("no raw results in ", root, ": using the stored summary in ", out)
end

# the table is built from the stored summary
rates = read_summary(joinpath(out, "factorial_rates.csv"))
println("distinct ordering values: F ", (minimum(rates.n_distinct_F_min), maximum(rates.n_distinct_F_max)),
    ", O_item ", (minimum(rates.n_distinct_O_item_min), maximum(rates.n_distinct_O_item_max)),
    ", O_subj ", (minimum(rates.n_distinct_O_subj_min), maximum(rates.n_distinct_O_subj_max)))

## ---------------------------------------------------------------- table

procs = ["F", "O", "O_subj", "O_item"]
plab = Dict("F" => "\$F\$", "O" => "\$O\$", "O_subj" => "\$O_{\\mathrm{subj}}\$", "O_item" => "\$O_{\\mathrm{item}}\$")
reps = maximum(rates.reps)
fmt(x) = @sprintf("%.3f", x)
cell(S, τ, fitm, w, p, s) = (r = filter(x -> x.S == S && x.tau == τ && x.fit == fitm && x.weights == w && x.process == p && x.statistic == s, rates);
    nrow(r) == 1 ? (r.degenerate[1] == 1.0 ? "\\textemdash" : fmt(r.rate[1])) : "--")
sing(S, τ, fitm) = (r = filter(x -> x.S == S && x.tau == τ && x.fit == fitm && x.weights == "indicator" && x.process == "F" && x.statistic == "CvM", rates);
    nrow(r) == 1 ? fmt(r.singular[1]) : "--")
io = IOBuffer()
println(io, "\\begin{table}[htbp]\n\\centering\n\\footnotesize\n\\setlength{\\tabcolsep}{2.4pt}")
println(io, "\\caption{Factorial scenario with few covariate patterns: rejection rates at \$\\alpha=0.05\$ of the \$F\$, \$O\$, " *
            "\$O_{\\mathrm{subj}}\$ and \$O_{\\mathrm{item}}\$ tests (KS and CvM; I: indicator weights, D: minimum-\$p\$ rule over the " *
            "scales) and the share of singular ML fits, 1000 replicates per cell, \$B=999\$; layouts \$56\\times32\$ " *
            "(\$n=1792\$, the size of \\texttt{kb07}) and \$112\\times64\$ (\$n=7168\$); fitted model " *
            "\$y\\sim1+a+(1+a\\mid\\mathrm{subj})+(1\\mid\\mathrm{item})\$, the item slope omitted (\$\\tau=0\$: the fitted model is " *
            "correct), and the rows ``correct'' with \$(1+a\\mid\\mathrm{item})\$ at \$\\tau=0.5\$. The data and the two degeneracies " *
            "are described in the text; dashes denote processes that are identically zero in every replicate. " *
            "Monte Carlo standard error at most " * fmt(sqrt(0.25 / reps)) * ".}")
println(io, "\\label{tab:factorial}")
println(io, "\\begin{tabular}{@{}lllc rrrr rrrr r@{}}\n\\toprule")
println(io, " & & & & \\multicolumn{4}{c}{KS} & \\multicolumn{4}{c}{CvM} & \\\\\n\\cmidrule(lr){5-8}\\cmidrule(lr){9-12}")
println(io, "layout & \$\\tau\$ & fitted model & & ", join([plab[p] for p in procs], " & "), " & ", join([plab[p] for p in procs], " & "), " & sing. \\\\\n\\midrule")
for (li, (S, I)) in enumerate(LAYOUTS)
    cases = [[(τ, :omitted) for τ in TAUS]; (0.5, :correct)]
    first_l = true
    for (ci, (τ, fitm)) in enumerate(cases), (wi, w) in enumerate(("indicator", "minp"))
        ll = first_l ? "\\multirow{$(2 * length(cases))}{*}{\\shortstack[l]{\$$S\\times$I\$\\\\\$n=$(S * I)\$}}" : ""
        tl = wi == 1 ? "\\multirow{2}{*}{$(@sprintf("%g", τ))}" : ""
        fl = wi == 1 ? "\\multirow{2}{*}{$(fitm == :omitted ? "item slope omitted" : "correct")}" : ""
        cells = [cell(S, τ, string(fitm), w, p, s) for s in ("KS", "CvM") for p in procs]
        println(io, ll, " & ", tl, " & ", fl, " & ", w == "indicator" ? "I" : "D", " & ", join(cells, " & "), " & ", wi == 1 ? sing(S, τ, string(fitm)) : "", " \\\\")
        first_l = false
        (wi == 2 && ci < length(cases)) && println(io, "\\addlinespace[1pt]")
    end
    li < length(LAYOUTS) && println(io, "\\midrule")
end
println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
tex = String(take!(io))
texname = SMOKE ? "factorial-smoke.tex" : "factorial.tex"
write(joinpath(tabdir, texname), tex)
paper_tables = joinpath(dirname(projectdir()), "tables")
if COPY && !SMOKE && isdir(paper_tables)
    write(joinpath(paper_tables, "factorial.tex"), tex)
    println("copied factorial.tex to ", paper_tables)
end
show(unstack(select(filter(r -> r.weights in ("indicator", "minp") && r.statistic == "CvM", rates), :S, :tau, :fit, :weights, :process, :rate), [:S, :tau, :fit, :weights], :process, :rate); allrows=true, allcols=true)
println("\nwrote ", joinpath(tabdir, texname))
