# Benchmark of the paper's tests against named-alternative tests (configuration `benchmark`).
#
#   julia +1.12 --project=. scripts/benchmark.jl [key=value ...]
#
# Runs (1) the paper's tests (F, O, O_l; KS and CvM; indicator weights, the five relative scales and
# the data-driven rules; B = 999; ML fits) on the first 1000 of the paper's replicates of the nested
# and crossed designs under H0, `fixed`, `slope1` and `slope2` at n = 1000 and 4000, and (2) on the
# same data sets the named-alternative tests of src/named_tests.jl: the Wald z-test of x₁² and the
# boundary-corrected likelihood-ratio tests of an additional random slope per level. Overrides as for
# scripts/run_simulations.jl (e.g. `workers=8 threads=2`, `reps=500`). Finished chunks are skipped.
#
# The raw results (data/sims/benchmark/<design>/<hypothesis>/{chunk=…,named_chunk=…}_n=….jld2) are not
# kept: the stored summaries are tables/benchmark/benchmark_rates_{gof,named}.csv (rejection rates) and
# tables/benchmark/paper_crosscheck.csv (agreement of the recomputed p-values with the chunks of the
# paper run, which used the same seeds). With the summaries stored and no raw results the script only
# rebuilds tables/benchmark/benchmark.tex (the table: CvM rejection rates with the minimum-p rule and
# the named tests) from them; `run=1` simulates again, `copy=0` leaves ../paper/tables alone.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, DataFrames, CSV, JLD2, Printf, Statistics
using GOFLMMSimulations: HYPOTHESIS_LATEX, DESIGN_LABELS, PROCESS_ORDER, latex_process, job_file, weights_rank

parse_override(k, v) = k == "ns" ? parse.(Int, split(v, ',')) : parse(Int, v)
overrides = Dict(Symbol(k) => parse_override(k, v) for (k, v) in split.(filter(a -> occursin('=', a) && !startswith(a, "run=") && !startswith(a, "copy="), ARGS), '='))
copy_to_paper = !("copy=0" in ARGS)
config = get_config("benchmark"; overrides...)
out = projectdir("tables", config.name)
raw = datadir("sims", config.name)
gof_csv = joinpath(out, "benchmark_rates_gof.csv")
named_csv = joinpath(out, "benchmark_rates_named.csv")

if run_requested(ARGS, raw, gof_csv, named_csv)
    println("configuration ", config.name, ": ", length(scenarios(config)), " scenarios × ", length(config.ns), " sizes × ",
        config.reps, " replicates, B = ", config.n_p - 1)
    run_config(config)                                   # the paper's tests
    run_config(config; kind=:named)                      # the named-alternative tests on the same data sets
end

## ---------------------------------------------------------------- summaries

if has_raw(raw)
    pvalues = collect_pvalues(config)
    named = collect_named(config)
    mkpath(out)
    CSV.write(gof_csv, rejection_rates(pvalues; α=0.05))
    CSV.write(named_csv, named_rates(named; α=0.05))
    CSV.write(joinpath(out, "provenance.csv"), run_provenance(raw))
    nfail = nrow(GOFLMMSimulations.failures(pvalues))
    println(nrow(unique(pvalues, [:design, :hypothesis, :n, :rep])), " replicates with the paper's tests, ", nfail, " failed; ",
        nrow(unique(named, [:design, :hypothesis, :n, :rep])), " replicates with the named tests, ",
        count(!=("ok"), named.status), " failed")
else
    println("no raw results in ", raw, ": using the stored summaries in ", out)
end

# the table is built from the stored summaries
rates = read_summary(gof_csv)
nrates = read_summary(named_csv)

## ---------------------------------------------------------------- cross-check against the paper run

"Compare the recomputed p-values with the stored chunks of the paper run (same seeds, B and scales)."
function paper_crosscheck(config)
    paper = get_config("paper")
    rows = NamedTuple[]
    for (d, h) in scenarios(config), n in config.ns, c in 1:cld(config.reps, config.chunk)
        f_new = job_file(config, d, h, n, c)
        f_old = job_file(paper, d, h, n, c)
        (isfile(f_new) && isfile(f_old)) || continue
        a = select(wload(f_new)["results"], :rep, :weights, :process, :statistic, :p, :singular)
        b = select(wload(f_old)["results"], :rep, :weights, :process, :statistic, :p => :p_paper)
        m = innerjoin(filter(r -> r.weights != "", a), filter(r -> r.weights != "", b); on=[:rep, :weights, :process, :statistic])
        diff = abs.(m.p .- m.p_paper)
        push!(rows, (; design=d, hypothesis=h, n, chunk=c, cells=nrow(m), identical=count(iszero, diff),
            max_abs_diff=maximum(diff; init=0.0), decisions_changed=count((m.p .<= 0.05) .!= (m.p_paper .<= 0.05))))
    end
    return DataFrame(rows)
end

cc = has_raw(raw) ? paper_crosscheck(config) : DataFrame()      # needs the chunks of both runs; otherwise the stored file stands
if nrow(cc) > 0
    CSV.write(joinpath(out, "paper_crosscheck.csv"), cc)
    @printf("cross-check against data/sims/paper: %d chunks, %d of %d p-values identical, max |Δp| = %.4f, %d decisions at α = 0.05 changed\n",
        nrow(cc), sum(cc.identical), sum(cc.cells), maximum(cc.max_abs_diff), sum(cc.decisions_changed))
end

## ---------------------------------------------------------------- the table

"The benchmark table: CvM rejection rates of F, O, O_1, O_2 with the minimum-p rule and of the named tests."
function benchmark_table(rates, nrates, config; statistic="CvM", weights="minp")
    procs = ["F", "O", "O_1", "O_2"]
    tests = ["Wald", "LRT_1", "LRT_2"]
    reps = maximum(rates.reps)
    α = first(rates.α)
    sub = filter(r -> r.statistic == statistic && r.weights == weights, rates)
    fmt(x) = @sprintf("%.3f", x)
    io = IOBuffer()
    println(io, "\\begin{table}[htbp]\n\\centering\n\\footnotesize\n\\setlength{\\tabcolsep}{3pt}")
    println(io, "\\caption{Rejection rates at \$\\alpha=$α\$ of the $statistic tests with the minimum-\$p\$ rule (over " *
                "\$\\lambda=c/I\$, \$c\\in\\{1,2,10,100,1000\\}\$) and of the tests that name the alternative, on the same " *
                "$reps replicates of the paper's study (ML fits, \$B=$(config.n_p - 1)\$): the Wald \$z\$-test of \$x_1^2\$ added to the " *
                "fitted model, and the likelihood-ratio tests \$\\mathrm{LRT}_l\$ of one additional correlated random slope at level " *
                "\$l\$ (reference \$\\tfrac12\\chi^2_k+\\tfrac12\\chi^2_{k+1}\$, \$k\$ the number of random coefficients of the level " *
                "in the fitted model).}")
    println(io, "\\label{tab:benchmark}")
    println(io, "\\begin{tabular}{llr", "r"^length(procs), "r"^length(tests), "}\n\\toprule")
    println(io, "design & hypothesis & \$n\$ & ", join(latex_process.(procs), " & "), " & Wald \$x_1^2\$ & \$\\mathrm{LRT}_1\$ & \$\\mathrm{LRT}_2\$ \\\\\n\\midrule")

    for (i, d) in enumerate(config.designs)
        hyps = config.hypotheses[d]
        nd = length(hyps) * length(config.ns)
        first_d = true
        for (j, h) in enumerate(hyps), (k, n) in enumerate(config.ns)
            cells = map(procs) do p
                r = filter(x -> x.design == d && x.hypothesis == h && x.n == n && x.process == p, sub)
                nrow(r) == 1 ? fmt(r.rate[1]) : "--"
            end
            tcells = map(tests) do t
                r = filter(x -> x.design == d && x.hypothesis == h && x.n == n && x.test == t, nrates)
                nrow(r) == 1 || return "--"
                return fmt(r.rate[1]) * (r.k[1] == 2 ? "\$^{\\dagger}\$" : "")
            end
            dl = first_d ? "\\multirow{$nd}{*}{$(d)}" : ""
            hl = k == 1 ? "\\multirow{$(length(config.ns))}{*}{$(HYPOTHESIS_LATEX[h])}" : ""
            println(io, dl, " & ", hl, " & ", n, " & ", join(cells, " & "), " & ", join(tcells, " & "), " \\\\")
            first_d = false
            (k == length(config.ns) && j < length(hyps)) && println(io, "\\addlinespace[2pt]")
        end
        i < length(config.designs) && println(io, "\\midrule")
    end

    println(io, "\\bottomrule\n\\end{tabular}")
    se_max = sqrt(0.25 / reps)
    se_α = sqrt(α * (1 - α) / reps)
    println(io, "\\par\\smallskip\\begin{minipage}{\\linewidth}\\footnotesize")
    println(io, "Monte Carlo standard errors: at most " * @sprintf("%.3f", se_max) * " (rate 0.5), " * @sprintf("%.3f", se_α) *
                " at the nominal level. \$O_1\$ indexes subjects, \$O_2\$ centres (nested) or items (crossed). " *
                "\$\\mathrm{LRT}_l\$ adds the omitted slope of factor \$l\$ (\$x_1\$ for subjects, \$x_2\$ for centres or items; " *
                "\$k=1\$, reference \$\\tfrac12\\chi^2_1+\\tfrac12\\chi^2_2\$) when the fitted model lacks it; " *
                "\$^{\\dagger}\$: the fitted model already contains that slope and a slope of the other covariate, whose true " *
                "variance is zero, is added (\$k=2\$, reference \$\\tfrac12\\chi^2_2+\\tfrac12\\chi^2_3\$), so these entries " *
                "are sizes, or the reaction of the test to a misspecification elsewhere; in the nested design a subject-level " *
                "slope of \$x_2\$ contains the omitted centre slope of \$x_2\$, so \$\\mathrm{LRT}_1\$ in the row " *
                "``omitted slope, level 2'' attributes that slope to the wrong level.")
    println(io, "\\end{minipage}\n\\end{table}")
    return String(take!(io))
end

tex = benchmark_table(rates, nrates, config)
write(joinpath(out, "benchmark.tex"), tex)
paper_tables = joinpath(dirname(projectdir()), "tables")
if copy_to_paper && isdir(paper_tables)
    write(joinpath(paper_tables, "benchmark.tex"), tex)
    println("copied benchmark.tex to ", paper_tables)
end

# a compact overview in the terminal
wide = unstack(filter(r -> r.statistic == "CvM" && r.weights == "minp", rates), [:design, :hypothesis, :n], :process, :rate)
nwide = unstack(select(nrates, :design, :hypothesis, :n, :test, :rate), [:design, :hypothesis, :n], :test, :rate)
show(leftjoin(wide, nwide; on=[:design, :hypothesis, :n]); allrows=true, allcols=true, truncate=0)
println()
println("\nnamed tests (added covariate, k, naive LRT rates, singular augmented fits):")
show(select(nrates, :design, :hypothesis, :n, :test, :added, :k, :rate, :rate_naive, :singular_aug); allrows=true, allcols=true, truncate=0)
println()
println("wrote ", joinpath(out, "benchmark.tex"))
