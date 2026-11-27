# Measure the cost of the paper configuration and extrapolate its total run time.
#
#   julia +1.12 --project=. scripts/timing.jl [target=paper] [speedup=2]
#
# Runs the `timing` configuration (the target's n grid, B and λs, three H0 replicates per
# design, on the target's number of workers, so that memory bandwidth contention is included)
# and extrapolates log-linearly in n to all scenarios and replicates of the target.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, DataFrames, Printf

target = get_config(length(ARGS) >= 1 ? ARGS[1] : "paper")
speedup = length(ARGS) >= 2 ? parse(Float64, ARGS[2]) : 2.0
timing = get_config("timing"; ns=target.ns, n_p=target.n_p, λs=target.λs, designs=target.designs,
    workers=target.workers, threads=target.threads)
run_config(timing)
df = collect_pvalues(timing; save=false)
show(GOFLMMSimulations.timings(df); allrows=true)
println()
est, hours = estimate_runtime(df, target; speedup=1.0)
show(est; allrows=true)
println()
@printf("\n%s: %.0f CPU hours; at least %.1f days on %d workers here (memory budget %.0f GiB), %.1f days on a %.1f× faster machine\n",
    target.name, sum(est.cpu_hours), hours / 24, target.workers, target.mem_budget, hours / 24 / speedup, speedup)
