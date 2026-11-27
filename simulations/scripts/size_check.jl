# Targeted size check (H0 only) of the designs whose pilot sizes looked high: crossed (O_1 at
# large n) and finite (F at small n); 500 replicates with an independent base seed.
#
#   julia +1.12 --project=. scripts/size_check.jl
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, DataFrames, Printf
config = get_config("paper"; name="size_check", designs=[:crossed, :finite],
    hypotheses=Dict(:crossed => [:H0], :finite => [:H0]), ns=[250, 1000, 4000, 16000], reps=500, chunk=50,
    seed=1, λs=Dict(:crossed => [Inf], :finite => [Inf]))
run_config(config)
rates = rejection_rates(collect_pvalues(config))
rates.cell = [@sprintf("%.3f (%.3f)", r.rate, r.se) for r in eachrow(rates)]
show(unstack(rates, [:design, :statistic, :n], :process, :cell); allrows=true, allcols=true, truncate=0)
println()
