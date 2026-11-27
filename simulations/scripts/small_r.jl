# Rotations against Gaussian draws along the residual dimension r (scripts/small_r_lib.jl describes
# the three situations, the two hypotheses and the three calibrations).
#
#   julia +1.12 --project=. scripts/small_r.jl [workers=16] [reps=10000] [reps_alt=10000] [chunk=250] [cases=short,fixed20,fixedprop] [root=small_r]
#
# One job = one chunk of replicates of one case, m and hypothesis, saved to
# data/sims/<root>/<case>/<hypothesis>/m=…_chunk=….jld2 (finished chunks are skipped; an interrupted run
# resumes).  Then the summaries in data/exp_pro/<root>/:
#   rates.csv   rejection rates per cell, fit, process, statistic, weights and calibration, with the
#               paired difference to the rotations at α = 0.05
#   cells.csv   n, p, r, the radial factor d, singular fits and failures per cell and fit
# Raw chunks are not kept in the repository; without them the script prints the stored summaries.
# scripts/small_r_tables.jl writes the tables of the supplement and scripts/calibration_figures.jl the figure.
using DrWatson
@quickactivate "GOFLMMSimulations"
using Distributed, Dates, Printf

kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
haskey(kv, :root) && (ENV["SMALLR_ROOT"] = kv[:root])
const ROOT = get(ENV, "SMALLR_ROOT", "small_r")
const RAW = datadir("sims", ROOT)
const OUT = datadir("exp_pro", ROOT)
const RUN = !isfile(joinpath(OUT, "rates.csv")) || isdir(RAW) || get(kv, :run, "0") == "1"
const NWORKERS = RUN ? parse(Int, get(kv, :workers, "16")) : 1
const REPS = parse(Int, get(kv, :reps, "10000"))
const REPS_ALT = parse(Int, get(kv, :reps_alt, string(REPS)))
const CHUNK = parse(Int, get(kv, :chunk, "250"))
const CASES = Symbol.(split(get(kv, :cases, "short,fixed20,fixedprop"), ','))

NWORKERS > 1 && addprocs(NWORKERS; exeflags=["--project=$(projectdir())", "--threads=1", "--startup-file=no"],
    env=["VECLIB_MAXIMUM_THREADS" => "1", "OPENBLAS_NUM_THREADS" => "1", "SMALLR_ROOT" => ROOT,
         "GOFLMM_PROJECTION" => "P1", "GOFLMM_WHITENING" => "symmetric"])
@everywhere using DrWatson
@everywhere begin
    using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, JLD2, CSV, Random, Statistics, LinearAlgebra, SparseArrays, Printf, Dates
    using GOFLMMSimulations: weights_label, SCALES, projection_model
end
@everywhere include($(scriptsdir("exact_lib.jl")))
@everywhere include($(scriptsdir("small_r_lib.jl")))

function logline(msg)
    line = string(Dates.format(now(), "yyyy-mm-dd HH:MM:SS"), "  ", msg)
    println(line); flush(stdout)
    mkpath(RAW)
    open(io -> println(io, line), joinpath(RAW, "log.txt"), "a")
end

jobs = RUN ? smallr_jobs(; reps=REPS, reps_alt=REPS_ALT, chunk=CHUNK, cases=CASES) : SmallRJob[]
todo = filter(j -> !isfile(smallr_file(j)), jobs)
sort!(todo; by=j -> (-SMALLR_CASES[j.case].per * j.m * (j.case == :fixedprop ? 2 : 1), string(j.case), string(j.hypothesis), j.chunk))
RUN && logline("small_r: $(length(todo)) jobs to run ($(length(jobs) - length(todo)) done), $NWORKERS worker(s); reps $REPS (alternative $REPS_ALT), chunk $CHUNK, cases $CASES")
t0 = time()
ndone = Threads.Atomic{Int}(0)
if !isempty(todo)
    queue = copy(todo); lk = ReentrantLock()
    run_one(w, job) = NWORKERS > 1 ? remotecall_fetch(run_and_save_smallr, w, job) : run_and_save_smallr(job)
    @sync for w in (NWORKERS > 1 ? workers() : [1])
        @async while true
            job = lock(lk) do
                isempty(queue) ? nothing : popfirst!(queue)
            end
            job === nothing && break
            try
                t = run_one(w, job)
                Threads.atomic_add!(ndone, 1)
                (ndone[] % 50 == 0 || ndone[] == length(todo)) &&
                    logline(@sprintf("[%d/%d] last: %s/%s m=%d chunk %d, %.1f s (elapsed %.2f h)", ndone[], length(todo), job.case, job.hypothesis, job.m, job.chunk, t, (time() - t0) / 3600))
            catch err
                logline("FAILED $(job.case)/$(job.hypothesis) m=$(job.m) chunk $(job.chunk): " * first(sprint(showerror, err), 500))
            end
        end
    end
    logline(@sprintf("small_r: finished %d jobs in %.2f h", length(todo), (time() - t0) / 3600))
end
NWORKERS > 1 && rmprocs(workers())

using DataFrames, CSV, Statistics
mkpath(OUT)
if isdir(RAW) && any(f -> endswith(f, ".jld2"), reduce(vcat, [fs for (_, _, fs) in walkdir(RAW)]; init=String[]))
    rates, cells = collect_smallr()
    CSV.write(joinpath(OUT, "rates.csv"), rates)
    CSV.write(joinpath(OUT, "cells.csv"), cells)
else
    println("no raw results in ", RAW, ": the stored summaries in ", OUT, " stand")
end
rates = CSV.read(joinpath(OUT, "rates.csv"), DataFrame)
cells = CSV.read(joinpath(OUT, "cells.csv"), DataFrame)
println(nrow(cells), " cells and fits; failed replicates ", sum(cells.failed), "; largest deviation of Glik from the package's p-values ", maximum(cells.max_dev))
show(cells; allrows=true, allcols=true, truncate=0); println()
main = filter(r -> r.statistic == "CvM" && r.weights == "minp", rates)
wide = unstack(select(main, :case, :hypothesis, :fit, :process, :m, :calibration, :rate05), :calibration, :rate05)
wide = leftjoin(wide, select(cells, :case, :hypothesis, :fit, :m, :r); on=[:case, :hypothesis, :fit, :m])
sort!(wide, [:case, :hypothesis, :fit, :process, :m])
println("\nCvM with the minimum-p rule, rejection rates at 0.05:")
show(wide; allrows=true, allcols=true, truncate=0); println()
