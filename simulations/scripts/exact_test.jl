# The exact conditional calibration (Theorem 4) in the simulation designs at small n (referee
# request, 2026-10-11): Gaussian versus exact-conditional p-values of the O-type processes on the
# first replicates of the paper's own seeds.
#
#   julia +1.12 --project=. scripts/exact_test.jl [workers=16] [reps=1000] [reps4000=1000] [chunk=50] [ns=250,1000,4000] [only=nested]
#
# Designs single, nested, crossed, finite, three; hypotheses H0, slope1 and (where defined) slope2;
# ML fits, B = 999; see scripts/exact_lib.jl for the construction.  One job = one chunk of
# replicates of one scenario at one n, saved to data/sims/exact/<design>/<hypothesis>/chunk=…_n=….jld2
# (finished chunks are skipped; the Gaussian p-values are recomputed densely for every replicate at
# n ≤ 1000 and for the first chunk at n = 4000).  Then the summaries:
#   data/exp_pro/exact/exact_rates.csv        rejection rates per cell and calibration (long format)
#   data/exp_pro/exact/exact_rates_wide.csv   the same, one row per cell
#   data/exp_pro/exact/exact_replicates.csv   r, d, ranks, singular flag and times per replicate
#   data/exp_pro/exact/paper_crosscheck.csv   agreement of the Gaussian p-values with data/sims/paper
#   tables/round2/exact-main.tex              the main-text table (CvM, indicator and min-p, n = 250, 1000)
#   tables/round2/exact-supplement.tex        one table per design with all n, statistics and scales
#   tables/round2/exact-rates.csv             a copy of the long-format rates
# and copies of the two .tex files in ../paper1/tables/.
#
# The raw results are not kept. With the summaries of data/exp_pro/exact stored and no raw results
# the script only rebuilds the two tables from them; `run=1` simulates again.
using DrWatson
@quickactivate "GOFLMMSimulations"
using Distributed, Dates, Printf
using GOFLMMSimulations: has_raw, run_requested, read_summary, run_provenance

kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
haskey(kv, :root) && (ENV["EXACT_ROOT"] = kv[:root])
const RAW = datadir("sims", get(ENV, "EXACT_ROOT", "exact"))
const OUT = datadir("exp_pro", get(ENV, "EXACT_ROOT", "exact"))
const RUN = run_requested(ARGS, RAW, joinpath(OUT, "exact_rates.csv"), joinpath(OUT, "exact_rates_wide.csv"), joinpath(OUT, "exact_replicates.csv"))
const NWORKERS = RUN ? parse(Int, get(kv, :workers, "16")) : 1
const REPS = parse(Int, get(kv, :reps, "1000"))
const REPS4000 = parse(Int, get(kv, :reps4000, string(REPS)))
const CHUNK = parse(Int, get(kv, :chunk, "50"))
const NS = parse.(Int, split(get(kv, :ns, "250,1000,4000"), ','))
const ONLY = get(kv, :only, "")
const COPY = get(kv, :copy, "1") == "1"

NWORKERS > 1 && addprocs(NWORKERS; exeflags=["--project=$(projectdir())", "--threads=1"],
    env=["VECLIB_MAXIMUM_THREADS" => "1", "OPENBLAS_NUM_THREADS" => "1", "EXACT_ROOT" => get(ENV, "EXACT_ROOT", "exact")])

@everywhere using DrWatson
@everywhere begin
    using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, JLD2, CSV, Random, Statistics, LinearAlgebra, SparseArrays, Printf, Dates
    using GOFLMMSimulations: replicate_seed, process_labels, weights_label, weights_rank, SCALES, build_scenario, DEFAULT_EFFECTS,
        DESIGNS, HYPOTHESES, HYPOTHESIS_LATEX, latex_process
    using GOFLMM: paper_lmm, redraw!
end
@everywhere include($(scriptsdir("exact_lib.jl")))

function logline(msg)
    line = string(Dates.format(now(), "yyyy-mm-dd HH:MM:SS"), "  ", msg)
    println(line); flush(stdout)
    mkpath(exact_root())
    open(io -> println(io, line), joinpath(exact_root(), "log.txt"), "a")
end

## ---------------------------------------------------------------- run

jobs = RUN ? exact_jobs(; ns=NS, reps=REPS, reps4000=REPS4000, chunk=CHUNK) : ExactJob[]
isempty(ONLY) || (jobs = filter(j -> occursin(ONLY, "$(j.design)/$(j.hypothesis)"), jobs))
todo = filter(j -> !isfile(exact_file(j)), jobs)
sort!(todo; by=j -> (-j.n, j.design == :three ? 0 : 1))
RUN && logline("exact test: $(length(todo)) jobs to run ($(length(jobs) - length(todo)) done), $NWORKERS worker(s) × 1 thread; reps $REPS ($REPS4000 at n = 4000), chunk $CHUNK, ns $NS")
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
                    t = remotecall_fetch(run_and_save_exact, w, job)
                    Threads.atomic_add!(ndone, 1)
                    logline(@sprintf("[%d/%d] %s/%s n=%d chunk %d: %.1f s (elapsed %.2f h)", ndone[], length(todo), job.design, job.hypothesis, job.n, job.chunk, t, (time() - t0) / 3600))
                catch err
                    logline("FAILED $(job.design)/$(job.hypothesis) n=$(job.n) chunk $(job.chunk): " * first(sprint(showerror, err), 500))
                end
            end
        end
    else
        for job in todo
            t = run_and_save_exact(job)
            logline(@sprintf("%s/%s n=%d chunk %d: %.1f s", job.design, job.hypothesis, job.n, job.chunk, t))
        end
    end
    logline(@sprintf("exact test: finished %d jobs in %.2f h (%.0f s)", length(todo), (time() - t0) / 3600, time() - t0))
end
NWORKERS > 1 && rmprocs(workers())

## ---------------------------------------------------------------- summaries

out = OUT
tabdir = get(ENV, "EXACT_ROOT", "exact") == "exact" ? projectdir("tables", "round2") : out   # smoke runs stay in data/exp_pro
mkpath(out)
mkpath(tabdir)
if has_raw(RAW)
    pv, rp = collect_exact()
    long, wide = exact_rates(pv, rp)
    CSV.write(joinpath(out, "exact_rates.csv"), long)
    CSV.write(joinpath(out, "exact_rates_wide.csv"), wide)
    CSV.write(joinpath(out, "exact_replicates.csv"), rp)
    CSV.write(joinpath(out, "provenance.csv"), run_provenance(RAW))
    CSV.write(joinpath(tabdir, "exact-rates.csv"), long)
    cc = paper_crosscheck_exact(pv)                 # needs the chunks of the paper run; otherwise the stored file stands
    sum(cc.cells) > 0 && CSV.write(joinpath(out, "paper_crosscheck.csv"), cc)
else
    println("no raw results in ", RAW, ": using the stored summaries in ", out)
end

# the tables are built from the stored summaries
long = read_summary(joinpath(out, "exact_rates.csv"))
wide = read_summary(joinpath(out, "exact_rates_wide.csv"))
rp = read_summary(joinpath(out, "exact_replicates.csv"))
nfail = count(!=("ok"), rp.status)
println(nrow(rp), " replicates, ", nfail, " failed; ", nrow(long) ÷ 2, " cells")
@printf("validated replicates: %d of %d, max |p_dense − p_package| = %.3g, replicates with any mismatch > 1e-12: %d\n",
    count(rp.validated .& (rp.status .== "ok")), nrow(rp), maximum(filter(!isnan, rp.max_dev_gauss); init=0.0),
    count(x -> !isnan(x) && x > 1e-12, rp.max_dev_gauss))
if isfile(joinpath(out, "paper_crosscheck.csv"))
    cc = read_summary(joinpath(out, "paper_crosscheck.csv"))
    @printf("cross-check against the chunks of the paper run: %d cells, %d identical, max |Δp| = %.4g, %d decisions changed\n",
        sum(cc.cells), sum(cc.identical), maximum(cc.max_abs_diff; init=0.0), sum(cc.decisions_changed))
end
println("rank Z (eigenvalues) ≠ rank Z (SPQR) in ", count(rp.rank_Z .!= rp.rank_Z_spqr), " replicates")
show(sort(select(filter(r -> r.calibration == "exact" && r.statistic == "CvM" && r.weights in ("indicator", "minp") && r.hypothesis == :H0, long),
        :design, :n, :process, :weights, :rate, :agreement, :mean_abs_dp, :mean_d, :q05_d, :singular), [:design, :n, :weights, :process]); allrows=true, allcols=true, truncate=0)
println()

## ---------------------------------------------------------------- tables

const PROC_LATEX = Dict("O" => "\$O\$", "O_1" => "\$O_1\$", "O_2" => "\$O_2\$", "O_3" => "\$O_3\$")
const HYP_SHORT = Dict(:H0 => "\$H_0\$", :slope1 => "slope 1", :slope2 => "slope 2")
const DESIGN_SHORT = Dict(:single => "one level", :nested => "nested", :crossed => "crossed", :finite => "5 centres", :three => "three levels")
f3(x) = ismissing(x) || isnan(x) ? "--" : @sprintf("%.3f", x)
f3s(x) = ismissing(x) || isnan(x) ? "--" : replace(@sprintf("%.3f", x), r"^0\." => ".")
f2(x) = @sprintf("%.2f", x)

cellrow(wide, d, h, n, p, s, w) = (r = filter(x -> x.design == d && x.hypothesis == h && x.n == n && x.process == p && x.statistic == s && x.weights == w, wide); nrow(r) == 1 ? r[1, :] : nothing)

"The main-text table: CvM, indicator weights and min-p as column groups, O, O_1, O_2, n = 250 and 1000."
function main_table(wide; ns=[250, 1000], statistic="CvM")
    reps = maximum(wide.reps)
    procs = ["O", "O_1", "O_2"]
    rules = ["indicator", "minp"]
    io = IOBuffer()
    println(io, "\\begin{table}[htbp]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{1.7pt}")
    println(io, "\\caption{Gaussian (G) and exact-conditional (E) calibrations of the $statistic tests of the \$O\$-type processes " *
                "at \$\\alpha=0.05\$ in the simulation designs at \$n=250\$ and \$1000\$: rejection rates on the first $reps replicates " *
                "of the paper's study (ML fits, \$B=999\$; the Gaussian \$p\$-values are those of the main study), with indicator " *
                "weights (\$\\lambda=\\infty\$) and the data-driven scale (minimum-\$p\$ rule over \$\\lambda=c/I\$, \$c\\in\\{1,2,10,100,1000\\}\$). " *
                "E replaces the \$b\$th secondary mark vector of every \$O\$-type process by " *
                "\$\\bm c_O+d\\sqrt r\\,\\bm R\\bm\\xi_b/\\|\\bm R\\bm\\xi_b\\|\$ with the same Gaussian draws \$\\bm\\xi_b\$, orderings, " *
                "scales and statistics, where \$\\bm R\$ projects onto \$\\operatorname{col}[\\bm X,\\bm Z]^{\\perp}\$ of the fitted model, " *
                "\$r=n-\\operatorname{rank}[\\bm X,\\bm Z]\$, \$d=\\|\\bm R\\bm y\\|/(\\widehat\\sigma\\sqrt r)\$ and " *
                "\$\\bm c_O=\\widehat\\sigma^{-1}\\bm P\\bm M\\bm S\\bm y\$ (\$\\bm P=\\bm I-\\bm Z\\bm Z^{+}\$, \$\\bm M\$ the GLS residual map " *
                "at \$\\widehat{\\bm V}\$, \$\\bm S=\\bm I-\\bm R\$), so that the primary marks \$\\widehat\\sigma^{-1}\\bm P\\widehat{\\bm e}" *
                "=\\bm c_O+\\widehat\\sigma^{-1}\\bm R\\bm y\$ are unchanged. \$\\bar d\$ is the mean of \$d\$ and ``sing.'' the share of " *
                "singular ML fits over the replicates of the row. Under \$H_0\$ the entries are sizes, under the omitted-slope " *
                "alternatives (slope 1: the subject slope omitted from the fit; slope 2: the slope of level 2) powers. " *
                "\$O_1\$ indexes level 1 (subjects), \$O_2\$ level 2 (clusters, items or centres); the five-centre design has no " *
                "level-2 slope. Monte Carlo standard error at most " * f3(sqrt(0.25 / reps)) * " (" * f3(sqrt(0.05 * 0.95 / reps)) * " at the nominal level). Leading zeros are omitted.}")
    println(io, "\\label{tab:exact-simulation}")
    println(io, "\\begin{tabular}{@{}llr rrrrrr rrrrrr rr@{}}\n\\toprule")
    println(io, " & & & \\multicolumn{6}{c}{indicator weights} & \\multicolumn{6}{c}{data-driven scale} & & \\\\")
    println(io, "\\cmidrule(lr){4-9}\\cmidrule(lr){10-15}")
    println(io, " & & & \\multicolumn{2}{c}{\$O\$} & \\multicolumn{2}{c}{\$O_1\$} & \\multicolumn{2}{c}{\$O_2\$} & " *
                "\\multicolumn{2}{c}{\$O\$} & \\multicolumn{2}{c}{\$O_1\$} & \\multicolumn{2}{c}{\$O_2\$} & & \\\\")
    println(io, "\\cmidrule(lr){4-5}\\cmidrule(lr){6-7}\\cmidrule(lr){8-9}\\cmidrule(lr){10-11}\\cmidrule(lr){12-13}\\cmidrule(lr){14-15}")
    println(io, "design & hypothesis & \$n\$ & ", join(["G & E" for _ in 1:6], " & "), " & \$\\bar d\$ & sing. \\\\\n\\midrule")
    for (i, d) in enumerate(DESIGNS)
        hyps = filter(in(unique(wide.hypothesis[wide.design.==d])), EXACT_HYPOTHESES)
        nrows_d = length(hyps) * length(ns)
        first_d = true
        for (j, h) in enumerate(hyps), (k, n) in enumerate(ns)
            cells = String[]
            for w in rules, p in procs
                r = cellrow(wide, d, h, n, p, statistic, w)
                push!(cells, r === nothing ? "--" : f3s(r.rate_gaussian))
                push!(cells, r === nothing ? "--" : f3s(r.rate_exact))
            end
            r = cellrow(wide, d, h, n, "O", statistic, "indicator")
            dl = first_d ? "\\multirow{$nrows_d}{*}{$(DESIGN_SHORT[d])}" : ""
            hl = k == 1 ? "\\multirow{$(length(ns))}{*}{$(HYP_SHORT[h])}" : ""
            println(io, dl, " & ", hl, " & ", n, " & ", join(cells, " & "), " & ",
                r === nothing ? "--" : f2(r.mean_d), " & ", r === nothing ? "--" : f2(r.singular), " \\\\")
            first_d = false
            (k == length(ns) && j < length(hyps)) && println(io, "\\addlinespace[1pt]")
        end
        i < length(DESIGNS) && println(io, "\\midrule")
    end
    println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
    return String(take!(io))
end

"The supplement: one table per design with all n, both statistics and all scale columns."
function supplement_tables(wide; ns=sort(unique(wide.n)))
    reps = maximum(wide.reps)
    ws = ["indicator", "c=1", "c=2", "c=10", "c=100", "c=1000", "minp"]
    wl = Dict("indicator" => "I", "c=1" => "\$c=1\$", "c=2" => "\$c=2\$", "c=10" => "\$c=10\$", "c=100" => "\$c=100\$", "c=1000" => "\$c=1000\$", "minp" => "D")
    io = IOBuffer()
    for (i, d) in enumerate(DESIGNS)
      dsub = filter(r -> r.design == d, wide)
      isempty(dsub) && continue
      dhyps = filter(in(unique(dsub.hypothesis)), EXACT_HYPOTHESES)
      nrows_total = sum(2 * length(unique(filter(r -> r.hypothesis == h, dsub).process)) * length(unique(filter(r -> r.hypothesis == h, dsub).n)) for h in dhyps)
      parts = nrows_total > 60 ? [[h] for h in dhyps] : [dhyps]         # one table per hypothesis when a design's table would exceed a page
      for hyps in parts
        sub = filter(r -> r.hypothesis in hyps, dsub)
        procs = filter(in(unique(sub.process)), ["O", "O_1", "O_2", "O_3"])
        println(io, "\\begin{table}[p]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{1.3pt}")
        println(io, "\\caption{Gaussian (G) and exact-conditional (E) rejection rates at \$\\alpha=0.05\$ of the \$O\$-type processes, " *
                    "design: $(DESIGN_SHORT[d])" * (length(parts) > 1 ? ", hypothesis $(HYP_SHORT[hyps[1]])" : "") * "; KS and CvM statistics, indicator weights (I), the fixed relative scales \$\\lambda=c/I\$ " *
                    "and the data-driven scale (D, minimum-\$p\$ rule over \$c\\in\\{1,2,10,100,1000\\}\$); the first $reps replicates of " *
                    "the paper's study at every \$n\$" * (any(r -> r.n == 4000 && r.reps < reps, eachrow(sub)) ? " ($(minimum(sub.reps[sub.n.==4000])) at \$n=4000\$)" : "") *
                    ", ML fits, \$B=999\$. Construction as in Table~\\ref{tab:exact-simulation}: E replaces the secondary marks of every " *
                    "\$O\$-type process by \$\\bm c_O+d\\sqrt r\\,\\bm R\\bm\\xi_b/\\|\\bm R\\bm\\xi_b\\|\$ with the same draws, orderings, " *
                    "scales and statistics; \$\\bar d\$ and \$d_{0.05}\$ are the mean and the 5\\% quantile of " *
                    "\$d=\\|\\bm R\\bm y\\|/(\\widehat\\sigma\\sqrt r)\$ and ``sing.'' the share of singular fits in the cell " *
                    "(given once per \$n\$). Leading zeros are omitted.}")
        println(io, "\\label{tab:exact-$(d)" * (length(parts) > 1 ? "-$(hyps[1])" : "") * "}")
        println(io, "\\begin{tabular}{@{}llll", "rr"^length(ws), "@{}}\n\\toprule")
        println(io, " & & & & ", join(["\\multicolumn{2}{c}{$(wl[w])}" for w in ws], " & "), " \\\\")
        println(io, join(["\\cmidrule(lr){$(5 + 2(k - 1))-$(6 + 2(k - 1))}" for k in eachindex(ws)]))
        println(io, "hypothesis & \$n\$ & process & stat. & ", join(["G & E" for _ in ws], " & "), " \\\\\n\\midrule")
        for (j, h) in enumerate(hyps)
            hsub = filter(r -> r.hypothesis == h, sub)
            nsh = filter(in(unique(hsub.n)), ns)
            first_h = true
            for n in nsh
                nsub = filter(r -> r.n == n, hsub)
                dr = nsub[1, :]
                procs_n = filter(in(unique(nsub.process)), procs)
                nrows_n = 2 * length(procs_n)
                first_n = true
                for p in procs_n, s in ("KS", "CvM")
                    cells = String[]
                    for w in ws
                        r = cellrow(wide, d, h, n, p, s, w)
                        push!(cells, r === nothing ? "--" : f3s(r.rate_gaussian))
                        push!(cells, r === nothing ? "--" : f3s(r.rate_exact))
                    end
                    hl = first_h ? "\\multirow{$(length(nsh) * nrows_n)}{*}{$(HYP_SHORT[h])}" : ""
                    nl = first_n ? "\\multirow{$nrows_n}{*}{\\shortstack[l]{$n\\\\\$\\bar d=$(f2(dr.mean_d))\$\\\\\$d_{0.05}=$(f2(dr.q05_d))\$\\\\sing. $(f2(dr.singular))}}" : ""
                    println(io, hl, " & ", nl, " & ", s == "KS" ? PROC_LATEX[p] : "", " & ", s, " & ", join(cells, " & "), " \\\\")
                    first_h = false
                    first_n = false
                end
                n != last(nsh) && println(io, "\\addlinespace[2pt]")
            end
            j < length(hyps) && println(io, "\\midrule")
        end
        println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}\n")
      end
    end
    return String(take!(io))
end

tex_main = main_table(wide)
tex_supp = supplement_tables(wide)
write(joinpath(tabdir, "exact-main.tex"), tex_main)
write(joinpath(tabdir, "exact-supplement.tex"), tex_supp)
paper_tables = joinpath(dirname(projectdir()), "tables")
if COPY && isdir(paper_tables) && get(ENV, "EXACT_ROOT", "exact") == "exact"
    write(joinpath(paper_tables, "exact-main.tex"), tex_main)
    write(joinpath(paper_tables, "exact-supplement.tex"), tex_supp)
    println("copied exact-main.tex and exact-supplement.tex to ", paper_tables)
end
println("wrote ", joinpath(tabdir, "exact-main.tex"), " and exact-supplement.tex; summaries in ", out)
