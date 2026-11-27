# Size of the tests among singular and nonsingular fits at the smallest sample sizes of the
# main study (referee request): reads the per-replicate results of the null hypothesis in
# data/sims/paper (or the directory in the environment variable PAPER_SIMS). The stored summary
# data/exp_pro/extraA/singular_size.csv was computed from the revalidated chunks of the main study,
# which, like all raw results, are not kept.
#
#   julia +1.12 --project=. scripts/extraA_singular.jl
using DrWatson
@quickactivate "GOFLMMSimulations"
using JLD2, DataFrames, CSV, Statistics

root = get(ENV, "PAPER_SIMS", datadir("sims", "paper"))
isdir(root) || error("no raw results of the main study in $root: the stored summary is data/exp_pro/extraA/singular_size.csv " *
                     "(it needs the p-values of the replicates; run the `paper` configuration again to recompute it)")
out = DataFrame(design=Symbol[], n=Int[], weights=String[], statistic=String[], process=String[],
    reps=Int[], singular_share=Float64[], size_all=Float64[], size_singular=Float64[], size_nonsingular=Float64[])
for d in (:single, :nested, :crossed, :finite, :three), n in (250, 500, 1000)
    dir = joinpath(root, string(d), "H0")
    isdir(dir) || continue
    parts = DataFrame[]
    for f in readdir(dir)
        endswith(f, "_n=$(n).jld2") || continue
        df = load(joinpath(dir, f))["results"]
        push!(parts, filter(r -> r.status == "ok" && r.weights in ("indicator", "minp"), df))
    end
    isempty(parts) && continue
    df = reduce(vcat, parts)
    for g in groupby(df, [:weights, :statistic, :process])
        sing = g.singular
        push!(out, (d, n, g.weights[1], g.statistic[1], g.process[1], nrow(g), mean(sing),
            mean(g.p .<= 0.05), any(sing) ? mean(g.p[sing] .<= 0.05) : NaN, any(.!sing) ? mean(g.p[.!sing] .<= 0.05) : NaN))
    end
end
mkpath(datadir("exp_pro", "extraA"))
CSV.write(datadir("exp_pro", "extraA", "singular_size.csv"), out)
show(filter(r -> r.statistic == "CvM", out); allrows=true, allcols=true); println()
