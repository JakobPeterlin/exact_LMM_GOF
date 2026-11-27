# The paper's marks P ê against the marks R y (R the projection onto col[X, Z]^⊥, the thesis's P₁′,
# the package's LMM_P1) for the O-type processes, each with the Gaussian and the exact-conditional
# calibration, on the paper's own replicates (author's question, 2026-10-16); see scripts/pcompare_lib.jl.
#
#   julia +1.12 --project=. scripts/projection_compare.jl [workers=12] [reps=1000] [reps4000=500] [chunk=50] [ns=250,1000,4000] [only=nested] [root=pcompare]
#
# Designs single, nested, crossed, finite, three; hypotheses H0, fixed, slope1 and (where defined)
# slope2; ML fits, B = 999.  One job = one chunk of replicates of one scenario at one n, saved to
# data/sims/<root>/<design>/<hypothesis>/chunk=…_n=….jld2 (finished chunks are skipped).  Summaries:
#   data/exp_pro/<root>/pcompare_rates.csv        rejection rates of the four variants and paired differences per cell
#   data/exp_pro/<root>/pcompare_replicates.csv   r, d, ‖c_O‖, the checks and the times per replicate
#   data/exp_pro/<root>/pcompare_summary.md       the comparison in Markdown (CvM, indicator weights and min-p rule)
using DrWatson
@quickactivate "GOFLMMSimulations"
using Distributed, Dates, Printf
using GOFLMMSimulations: has_raw, read_summary, run_provenance

kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
haskey(kv, :root) && (ENV["PC_ROOT"] = kv[:root])
const ROOT = get(ENV, "PC_ROOT", "pcompare")
const RAW = datadir("sims", ROOT)
const OUT = datadir("exp_pro", ROOT)
const RUN = get(kv, :run, "1") == "1"
const NWORKERS = RUN ? parse(Int, get(kv, :workers, "12")) : 1
const REPS = parse(Int, get(kv, :reps, "1000"))
const REPS4000 = parse(Int, get(kv, :reps4000, "500"))
const CHUNK = parse(Int, get(kv, :chunk, "50"))
const NS = parse.(Int, split(get(kv, :ns, "250,1000,4000"), ','))
const ONLY = get(kv, :only, "")

NWORKERS > 1 && addprocs(NWORKERS; exeflags=["--project=$(projectdir())", "--threads=1"],
    env=["VECLIB_MAXIMUM_THREADS" => "1", "OPENBLAS_NUM_THREADS" => "1", "PC_ROOT" => ROOT])

@everywhere using DrWatson
@everywhere begin
    using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, JLD2, CSV, Random, Statistics, LinearAlgebra, SparseArrays, Printf, Dates
    using GOFLMMSimulations: replicate_seed, process_labels, weights_label, weights_rank, SCALES, build_scenario, DEFAULT_EFFECTS,
        DESIGNS, HYPOTHESES
    using GOFLMM: paper_lmm, redraw!
end
@everywhere include($(scriptsdir("pcompare_lib.jl")))

function logline(msg)
    line = string(Dates.format(now(), "yyyy-mm-dd HH:MM:SS"), "  ", msg)
    println(line); flush(stdout)
    mkpath(pc_root())
    open(io -> println(io, line), joinpath(pc_root(), "log.txt"), "a")
end

## ---------------------------------------------------------------- run

jobs = RUN ? pc_jobs(; ns=NS, reps=REPS, reps4000=REPS4000, chunk=CHUNK) : PCJob[]
isempty(ONLY) || (jobs = filter(j -> occursin(ONLY, "$(j.design)/$(j.hypothesis)"), jobs))
todo = filter(j -> !isfile(pc_file(j)), jobs)
sort!(todo; by=j -> (-j.n, j.design == :three ? 0 : 1))
RUN && logline("projection comparison: $(length(todo)) jobs to run ($(length(jobs) - length(todo)) done), $NWORKERS worker(s); reps $REPS ($REPS4000 at n = 4000), chunk $CHUNK, ns $NS")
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
                    t = remotecall_fetch(run_and_save_pc, w, job)
                    Threads.atomic_add!(ndone, 1)
                    logline(@sprintf("[%d/%d] %s/%s n=%d chunk %d: %.1f s (elapsed %.2f h)", ndone[], length(todo), job.design, job.hypothesis, job.n, job.chunk, t, (time() - t0) / 3600))
                catch err
                    logline("FAILED $(job.design)/$(job.hypothesis) n=$(job.n) chunk $(job.chunk): " * first(sprint(showerror, err), 500))
                end
            end
        end
    else
        for job in todo
            t = run_and_save_pc(job)
            logline(@sprintf("%s/%s n=%d chunk %d: %.1f s", job.design, job.hypothesis, job.n, job.chunk, t))
        end
    end
    logline(@sprintf("projection comparison: finished %d jobs in %.2f h (%.0f s)", length(todo), (time() - t0) / 3600, time() - t0))
end
NWORKERS > 1 && rmprocs(workers())

## ---------------------------------------------------------------- summaries

mkpath(OUT)
if has_raw(RAW)
    pv, rp = collect_pc()
    wide = pc_rates(pv, rp)
    CSV.write(joinpath(OUT, "pcompare_rates.csv"), wide)
    CSV.write(joinpath(OUT, "pcompare_replicates.csv"), rp)
    CSV.write(joinpath(OUT, "provenance.csv"), run_provenance(RAW))
else
    println("no raw results in ", RAW, ": using the stored summaries in ", OUT)
end
wide = read_summary(joinpath(OUT, "pcompare_rates.csv"))
rp = read_summary(joinpath(OUT, "pcompare_replicates.csv"))
nfail = count(!=("ok"), rp.status)
println(nrow(rp), " replicates, ", nfail, " failed; ", nrow(wide), " cells")
@printf("checks: max |p_dense − p_package(LMM_P1)| (G_R) = %.3g over %d checked replicates; r (SPQR) ≠ r (eigenvalues) in %d of %d checked; different draws in the two package runs: %d\n",
    (v = filter(!isnan, rp.max_dev_GR); isempty(v) ? NaN : maximum(v)), count(!isnan, rp.max_dev_GR),
    count((rp.r_eig .> 0) .& (rp.r .!= rp.r_eig)), count(rp.r_eig .> 0), count(!, rp.same_draws))

## the Markdown summary: CvM, indicator weights and the min-p rule
f3(x) = ismissing(x) || isnan(x) ? "--" : @sprintf("%.3f", x)
fd(x, s) = ismissing(x) || isnan(x) ? "--" : @sprintf("%+.3f (%.3f)", x, s)
io = IOBuffer()
println(io, "# O-type processes: P marks versus R marks, Gaussian (G) and exact (E) calibration\n")
println(io, "Rejection rates at α = 0.05 on the paper's replicates (ML fits, B = 999), CvM statistic. ",
    "Columns: the four variants, then the paired differences R − P (standard error) for each calibration, ",
    "then mean d, the singular share and the mean ‖c_O‖ of the cell (‖c_O‖ = 0 under containment).\n")
for w in ("indicator", "minp")
    println(io, "\n## CvM, ", w == "indicator" ? "indicator weights" : "minimum-p rule", "\n")
    println(io, "| design | hypothesis | n | process | G_P | E_P | G_R | E_R | G: R−P (se) | E: R−P (se) | R: E−G (se) | d̄ | sing. | ‖c_O‖ |")
    println(io, "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for r in eachrow(filter(x -> x.statistic == "CvM" && x.weights == w, wide))
        println(io, "| ", r.design, " | ", r.hypothesis, " | ", r.n, " | ", r.process, " | ", f3(r.rate_GP), " | ", f3(r.rate_EP), " | ",
            f3(r.rate_GR), " | ", f3(r.rate_ER), " | ", fd(r.diff_G_RmP, r.se_G_RmP), " | ", fd(r.diff_E_RmP, r.se_E_RmP), " | ",
            fd(r.diff_R_EmG, r.se_R_EmG), " | ", @sprintf("%.3f", r.mean_d), " | ", @sprintf("%.2f", r.singular), " | ", @sprintf("%.2g", r.mean_norm_cO), " |")
    end
end
println(io, "\n## Times per replicate (s, means over the cell's replicates; one thread)\n")
println(io, "| design | n | fit | LMM (P) | LMM_P1 | package gof (P) | package gof (P1) | R ξ, R y (blocked) | rank [X,Z] (SPQR) | statistics E_P, E_R (+ check) |")
println(io, "|---|---|---|---|---|---|---|---|---|---|")
for r in eachrow(combine(groupby(filter(x -> x.status == "ok", rp), [:design, :n]), :t_fit => mean => :t_fit, :t_lmm => mean => :t_lmm, :t_lmm1 => mean => :t_lmm1,
        :t_gof => mean => :t_gof, :t_gof1 => mean => :t_gof1, :t_R => mean => :t_R, :t_rank => mean => :t_rank, :t_stats => mean => :t_stats))
    println(io, "| ", r.design, " | ", r.n, " | ", f3(r.t_fit), " | ", f3(r.t_lmm), " | ", f3(r.t_lmm1), " | ", f3(r.t_gof), " | ", f3(r.t_gof1), " | ", f3(r.t_R), " | ", f3(r.t_rank), " | ", f3(r.t_stats), " |")
end
write(joinpath(OUT, "pcompare_summary.md"), String(take!(io)))
println("wrote ", joinpath(OUT, "pcompare_summary.md"))
