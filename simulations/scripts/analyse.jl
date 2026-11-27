# Summarize a run: rejection rates (CSV), LaTeX tables and figures.
#
#   julia +1.12 --project=. scripts/analyse.jl [config]
#
# With raw results in data/sims/<config> (a run that has just been made), they are summarised and
# the summaries written to data/exp_pro/<config>/: rejection_rates.csv, selected_scales.csv,
# failures.csv, timings.csv, null_pvalue_ecdf.csv (the distribution functions of the p-values under
# H0 at the largest n) and provenance.csv (software and machine of the run). Without raw results
# (they are not kept, see src/summaries.jl) the stored summaries are used. In both cases
# tables/<config>/*.tex and plots/<config>/*.pdf (PNG copies with GOFLMM_PNG=1) are built from the
# CSV files, so the tables and figures of a run can always be rebuilt from what is stored.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, DataFrames, CSV, Printf
using CairoMakie, AlgebraOfGraphics, LaTeXStrings
using GOFLMMSimulations: DESIGNS, DESIGN_LABELS, HYPOTHESES, HYPOTHESIS_LABELS, failures, timings, selection_rates,
    selection_tables, weights_order, weights_tag, weights_rank
include(srcdir("plots.jl"))

name = isempty(ARGS) ? "smoke" : ARGS[1]
config = get_config(name)
name = config.name                      # with GOFLMM_PROJECTION=P1 the folders carry the suffix "R"
out = datadir("exp_pro", name)
raw = datadir("sims", config.name)

if has_raw(raw)
    pvalues = collect_pvalues(config)
    mkpath(out)
    CSV.write(joinpath(out, "rejection_rates.csv"), rejection_rates(pvalues; α=0.05))
    CSV.write(joinpath(out, "selected_scales.csv"), selection_rates(pvalues))
    CSV.write(joinpath(out, "failures.csv"), failures(pvalues))
    CSV.write(joinpath(out, "timings.csv"), timings(pvalues))
    CSV.write(joinpath(out, "null_pvalue_ecdf.csv"), null_pvalue_ecdf(pvalues))
    CSV.write(joinpath(out, "provenance.csv"), run_provenance(raw))
    println(nrow(unique(pvalues, [:design, :hypothesis, :n, :rep])), " replicates summarised from ", raw)
    pvalues = nothing
else
    println("no raw results in ", raw, ": using the stored summaries in ", out)
end

# everything below works from the stored summaries
rates = read_summary(joinpath(out, "rejection_rates.csv"))
sel = isfile(joinpath(out, "selected_scales.csv")) ? read_summary(joinpath(out, "selected_scales.csv")) : DataFrame()
nullp = isfile(joinpath(out, "null_pvalue_ecdf.csv")) ? read_summary(joinpath(out, "null_pvalue_ecdf.csv")) : DataFrame()
nfail = isfile(joinpath(out, "failures.csv")) ? nrow(CSV.read(joinpath(out, "failures.csv"), DataFrame)) : 0
println(sum(unique(select(rates, :design, :hypothesis, :n, :reps, :failed), [:design, :hypothesis, :n]).reps), " replicates in the summaries, ", nfail, " failed")

# a compact overview in the terminal: KS / CvM rejection rates with indicator weights and the data-driven scale
for w in filter(in(("indicator", "adaptive", "minp")), weights_order(rates.weights))
    println("\n== ", w)
    wide = unstack(filter(r -> r.weights == w, rates), [:design, :hypothesis, :n, :process], :statistic, :rate)
    wide.rates = [@sprintf("%.2f/%.2f", r.KS, r.CvM) for r in eachrow(wide)]
    show(unstack(wide, [:design, :hypothesis, :n], :process, :rates); allrows=true, allcols=true, truncate=0)
    println()
end

tables = vcat(make_tables(rates, config), selection_tables(sel, config))
figures = make_figures(rates, nullp, sel, config)
println("wrote ", length(tables), " tables to ", projectdir("tables", name), " and ", length(figures), " figures to ", plotsdir(name))
