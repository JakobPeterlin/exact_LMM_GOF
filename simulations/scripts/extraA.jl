# Additional studies for the Biometrika draft paper1_A (see scripts/extraA_lib.jl).
#
#   julia +1.12 --project=. scripts/extraA.jl <study> [workers=8] [threads=2] [reps=2000] [chunk=100] [smoke=1]
#
# Studies: robust (non-Gaussian errors and random effects), lrt (targeted likelihood-ratio and
# RESET comparators on the paper's replicates), stress (unbalanced crossed, weak slopes, near-zero
# components, correlated covariates), boot (fully refitted parametric bootstrap reference),
# localise (joint decisions on the main study), robust_pts and mult_pts (robust and mult
# with smoothing windows of at most 1/10, 1/20, 1/50, 1/100 of the points), robust_pts3 and mult_pts3
# (the same with windows of 1/3 of the points added), analyse (collect every study to CSV).
# Results: data/sims/extraA/<study>/*.jld2 (one file per chunk; finished chunks are skipped),
# summaries: data/exp_pro/extraA/*.csv. The raw results are not kept: the summaries are what is
# stored, `analyse` rewrites the summary of a study only when its raw results are present, and a
# study argument simulates that study again.
using DrWatson
@quickactivate "GOFLMMSimulations"
using Distributed, Dates

const STUDY = isempty(ARGS) ? "robust" : ARGS[1]
kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS[2:end]), '='; limit=2))
const NWORKERS = parse(Int, get(kv, :workers, "8"))
const NTHREADS = parse(Int, get(kv, :threads, "2"))
const REPS = parse(Int, get(kv, :reps, "2000"))
const CHUNK = parse(Int, get(kv, :chunk, "100"))
const SMOKE = get(kv, :smoke, "0") == "1"
const NP = parse(Int, get(kv, :n_p, SMOKE ? "100" : "1000"))
ENV["EXTRA_ROOT"] = (SMOKE ? "extraA_smoke" : "extraA") * (get(ENV, "GOFLMM_PROJECTION", "P") == "P1" ? "R" : "") *
    (get(ENV, "GOFLMM_WHITENING", "cholesky") == "symmetric" ? "S" : "")   # the raw-result root follows the projection and the whitener

if STUDY in ("robust", "lrt", "stress", "boot", "mult", "proj", "robust_pts", "mult_pts", "robust_pts3", "mult_pts3") && NWORKERS > 1
    addprocs(NWORKERS; exeflags=["--project=$(projectdir())", "--threads=$NTHREADS"],
        env=["VECLIB_MAXIMUM_THREADS" => string(NTHREADS), "OPENBLAS_NUM_THREADS" => string(NTHREADS), "EXTRA_ROOT" => ENV["EXTRA_ROOT"], "GOFLMM_PROJECTION" => get(ENV, "GOFLMM_PROJECTION", "P")])
end

@everywhere using DrWatson
@everywhere begin
    using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, JLD2, CSV, Random, Statistics, LinearAlgebra, Printf, Dates
    using GOFLMMSimulations: replicate_seed, process_labels, weights_label, weights_rank, SCALES, build_scenario, DEFAULT_EFFECTS, DESIGN_ID
    using GOFLMM: LevelDesign, paper_lmm, redraw!
end
@everywhere include($(scriptsdir("extraA_lib.jl")))

function logline(msg)
    line = string(Dates.format(now(), "yyyy-mm-dd HH:MM:SS"), "  ", msg)
    println(line); flush(stdout)
    mkpath(datadir("sims", ENV["EXTRA_ROOT"]))
    open(io -> println(io, line), datadir("sims", ENV["EXTRA_ROOT"], "log.txt"), "a")
end

if STUDY in ("robust", "lrt", "stress", "boot", "mult", "proj", "robust_pts", "mult_pts", "robust_pts3", "mult_pts3")
    jobs = build_jobs(STUDY; reps=SMOKE ? 4 : REPS, chunk=SMOKE ? 2 : CHUNK, n_p=NP, smoke=SMOKE)
    only = get(kv, :only, "")
    isempty(only) || (jobs = filter(j -> occursin(only, j.cell), jobs))
    SMOKE && (jobs = jobs[1:min(end, 6)])
    todo = filter(j -> !isfile(job_file(j)), jobs)
    logline("study $STUDY: $(length(todo)) jobs to run ($(length(jobs) - length(todo)) done), $NWORKERS worker(s) × $NTHREADS thread(s)")
    sort!(todo; by=j -> -j.n)
    t0 = time()
    ndone = Threads.Atomic{Int}(0)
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
                    t = remotecall_fetch(run_and_save_extra, w, job)
                    Threads.atomic_add!(ndone, 1)
                    logline(@sprintf("[%d/%d] %s chunk %d: %.1f s (elapsed %.2f h)", ndone[], length(todo), job.cell, job.chunk, t, (time() - t0) / 3600))
                catch err
                    logline("FAILED $(job.cell) chunk $(job.chunk): " * first(sprint(showerror, err), 500))
                end
            end
        end
    else
        for job in todo
            t = run_and_save_extra(job)
            logline(@sprintf("%s chunk %d: %.1f s", job.cell, job.chunk, t))
        end
    end
    logline("study $STUDY: finished in $(round((time() - t0) / 3600; digits=2)) h")
    NWORKERS > 1 && rmprocs(workers())
end

if STUDY == "localise"
    root = get(kv, :root, datadir("sims", "paper" * projection_suffix()))
    has_raw(root) || error("no raw results of the main study in $root: the stored summary is data/exp_pro/extraA/localisation.csv " *
                           "(the joint decisions need the p-values of the replicates; run the `paper` configuration again to recompute it)")
    logline("localisation analysis of $root")
    out = localisation(root)
    mkpath(datadir("exp_pro", "extraA" * projection_suffix()))
    CSV.write(datadir("exp_pro", "extraA" * projection_suffix(), "localisation.csv"), out)
    show(out; allrows=true, allcols=true); println()
end

function analyse_all()
    mkpath(datadir("exp_pro", "extraA" * projection_suffix()))
    for study in ("robust", "stress", "mult", "proj", "robust_pts", "mult_pts", "robust_pts3", "mult_pts3")
        isdir(extra_root(study)) || continue
        try
            df = collect_extra(study)
            rates = extra_rates(df)
            CSV.write(datadir("exp_pro", "extraA" * projection_suffix(), "$(study)_rates.csv"), rates)
            logline("$study: $(nrow(rates)) rate cells from $(length(unique(df.cell))) cells")
        catch err
            logline("$study: analysis failed: " * first(sprint(showerror, err), 300))
        end
    end
    if isdir(extra_root("lrt"))
        try
            df = collect_extra("lrt")
            rates = comparator_rates(df)
            CSV.write(datadir("exp_pro", "extraA" * projection_suffix(), "lrt_rates.csv"), rates)
            logline("lrt: $(nrow(rates)) cells")
        catch err
            logline("lrt: analysis failed: " * first(sprint(showerror, err), 300))
        end
    end
    if isdir(extra_root("boot"))
        try
            df = collect_extra("boot")
            rates = boot_rates(df)
            CSV.write(datadir("exp_pro", "extraA" * projection_suffix(), "boot_rates.csv"), rates)
            logline("boot: $(nrow(rates)) cells")
        catch err
            logline("boot: analysis failed: " * first(sprint(showerror, err), 300))
        end
    end
    prov = DataFrame[]                               # software and machine of the runs, kept with the summaries
    for study in ("robust", "stress", "mult", "proj", "robust_pts", "mult_pts", "robust_pts3", "mult_pts3", "lrt", "boot")
        has_raw(extra_root(study)) || continue
        p = run_provenance(extra_root(study))
        insertcols!(p, 1, :study => study)
        push!(prov, p)
    end
    isempty(prov) || CSV.write(datadir("exp_pro", "extraA" * projection_suffix(), "provenance.csv"), reduce(vcat, prov; cols=:union))
end
STUDY == "analyse" && analyse_all()
