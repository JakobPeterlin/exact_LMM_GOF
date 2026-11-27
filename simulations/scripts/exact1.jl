# The simulation study of paper 1 (the exact tests): exact calibration of the O-type and fixed-part
# processes and the permutation reference O_P on the paper's replicates (grid A: the 28 scenarios of the
# study, Gaussian errors, n = 250, 1000, 4000) and on intercept-only designs under Gaussian, t3 and
# exponential errors (grid B).
#
#   julia +1.12 --project=. scripts/exact1.jl [workers=12] [reps=1000] [reps4000=500] [chunk=50] [ns=250,1000,4000] [grids=A,B] [only=nested/gauss/H0] [root=exact1]
#
# One job = one chunk of replicates of one scenario at one n, saved to
# data/sims/<root>/<design>/<law>/<hypothesis>/n=…_chunk=….jld2 (finished chunks are skipped; an interrupted
# run resumes).  Then the summaries in data/exp_pro/<root>/:
#   rates.csv            rejection rates per cell, calibration (gauss, exact, perm), statistic and scale
#   replicates.csv       r, d, σ̂, singular flag, condition (D), block counts and times per replicate
#   rejection_rates.csv  the exact calibration in the schema of the paper's rejection_rates.csv (plus the law column)
#   provenance.csv
# Raw chunks are not kept in the repository; with the summaries stored and no raw results the script rebuilds nothing and
# only prints the summaries (`run=1` forces a run).
using DrWatson
@quickactivate "GOFLMMSimulations"
using Distributed, Dates, Printf
using GOFLMMSimulations: has_raw, run_requested, read_summary, run_provenance

kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
haskey(kv, :root) && (ENV["EXACT1_ROOT"] = kv[:root])
const RAW = datadir("sims", get(ENV, "EXACT1_ROOT", "exact1"))
const OUT = datadir("exp_pro", get(ENV, "EXACT1_ROOT", "exact1"))
const RUN = run_requested(ARGS, RAW, joinpath(OUT, "rates.csv"), joinpath(OUT, "replicates.csv"))
const NWORKERS = RUN ? parse(Int, get(kv, :workers, "12")) : 1
const REPS = parse(Int, get(kv, :reps, "1000"))
const REPS4000 = parse(Int, get(kv, :reps4000, "500"))
const CHUNK = parse(Int, get(kv, :chunk, "50"))
const NS = parse.(Int, split(get(kv, :ns, "250,1000,4000"), ','))
const GRIDS = Tuple(split(get(kv, :grids, "A,B"), ','))
const ONLY = get(kv, :only, "")

NWORKERS > 1 && addprocs(NWORKERS; exeflags=["--project=$(projectdir())", "--threads=1"],
    env=["VECLIB_MAXIMUM_THREADS" => "1", "OPENBLAS_NUM_THREADS" => "1", "EXACT1_ROOT" => get(ENV, "EXACT1_ROOT", "exact1"),
         "GOFLMM_PROJECTION" => "P1", "GOFLMM_WHITENING" => "symmetric"])
@everywhere using DrWatson
@everywhere begin
    using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, JLD2, CSV, Random, Statistics, LinearAlgebra, SparseArrays, Printf, Dates
    using GOFLMMSimulations: replicate_seed, process_labels, weights_label, SCALES, build_scenario, DEFAULT_EFFECTS, DESIGNS, HYPOTHESES, projection_model
    using GOFLMM: paper_lmm, redraw!, LevelDesign
end
@everywhere include($(scriptsdir("exact_lib.jl")))
@everywhere include($(scriptsdir("exact1_lib.jl")))

function logline(msg)
    line = string(Dates.format(now(), "yyyy-mm-dd HH:MM:SS"), "  ", msg)
    println(line); flush(stdout)
    mkpath(exact1_root())
    open(io -> println(io, line), joinpath(exact1_root(), "log.txt"), "a")
end

jobs = RUN ? exact1_jobs(; ns=NS, reps=REPS, reps4000=REPS4000, chunk=CHUNK, grids=GRIDS) : Exact1Job[]
isempty(ONLY) || (jobs = filter(j -> occursin(ONLY, "$(j.design)/$(j.law)/$(j.hypothesis)"), jobs))
todo = filter(j -> !isfile(exact1_file(j)), jobs)
sort!(todo; by=j -> (-j.n, j.design == :three ? 0 : 1, string(j.design)))
RUN && logline("exact1: $(length(todo)) jobs to run ($(length(jobs) - length(todo)) done), $NWORKERS worker(s); reps $REPS ($REPS4000 at n = 4000), chunk $CHUNK, ns $NS, grids $GRIDS")
t0 = time()
ndone = Threads.Atomic{Int}(0)
if !isempty(todo)
    if NWORKERS > 1
        queue = copy(todo); lk = ReentrantLock()
        @sync for w in workers()
            @async while true
                job = lock(lk) do
                    isempty(queue) ? nothing : popfirst!(queue)
                end
                job === nothing && break
                try
                    t = remotecall_fetch(run_and_save_exact1, w, job)
                    Threads.atomic_add!(ndone, 1)
                    logline(@sprintf("[%d/%d] %s/%s/%s n=%d chunk %d: %.1f s (elapsed %.2f h)", ndone[], length(todo), job.design, job.law, job.hypothesis, job.n, job.chunk, t, (time() - t0) / 3600))
                catch err
                    logline("FAILED $(job.design)/$(job.law)/$(job.hypothesis) n=$(job.n) chunk $(job.chunk): " * first(sprint(showerror, err), 500))
                end
            end
        end
    else
        for job in todo
            t = run_and_save_exact1(job)
            logline(@sprintf("%s/%s/%s n=%d chunk %d: %.1f s", job.design, job.law, job.hypothesis, job.n, job.chunk, t))
        end
    end
    logline(@sprintf("exact1: finished %d jobs in %.2f h", length(todo), (time() - t0) / 3600))
end
NWORKERS > 1 && rmprocs(workers())

mkpath(OUT)
if has_raw(RAW)
    pv, rp = collect_exact1()
    rates = exact1_rates(pv, rp)
    CSV.write(joinpath(OUT, "rates.csv"), rates)
    CSV.write(joinpath(OUT, "replicates.csv"), rp)
    CSV.write(joinpath(OUT, "provenance.csv"), run_provenance(RAW))
    ex = filter(r -> r.calibration == "exact", rates)
    paper_schema = DataFrame(design=ex.design, law=ex.law, hypothesis=ex.hypothesis, n=ex.n, weights=ex.weights, process=ex.process,
        statistic=ex.statistic, rate=ex.rate, reps=ex.reps, singular=ex.singular, se=ex.se, failed=ex.failed, α=ex.α)
    CSV.write(joinpath(OUT, "rejection_rates.csv"), paper_schema)
else
    println("no raw results in ", RAW, ": the stored summaries in ", OUT, " stand")
end
rates = read_summary(joinpath(OUT, "rates.csv"))
rp = read_summary(joinpath(OUT, "replicates.csv"))
println(nrow(rp), " replicates, ", count(!=("ok"), rp.status), " failed; ", nrow(rates), " cells; condition (D) held in ",
    round(100 * mean(rp.condD); digits=1), "% of the replicates")
show(sort(select(filter(r -> string(r.statistic) == "CvM" && string(r.weights) in ("indicator", "minp") && string(r.hypothesis) == "H0" && string(r.process) in ("O", "F"),
    rates), :design, :law, :n, :process, :calibration, :weights, :rate, :reps, :singular), [:design, :law, :n, :process, :calibration, :weights]);
    allrows=true, allcols=true, truncate=0)
println()
