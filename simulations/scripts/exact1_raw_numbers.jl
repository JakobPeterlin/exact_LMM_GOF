# Numbers of paper 1 that need the per-replicate p-values of the exact1 study (data/sims/<root>/**/*.jld2):
# the family-wise null rejection of the level processes and the agreement of the exact and the
# working-Gaussian decisions.   julia +1.12 --project=. scripts/exact1_raw_numbers.jl [root=exact1]
using DrWatson
@quickactivate "GOFLMMSimulations"
using DataFrames, Printf, Statistics
kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
haskey(kv, :root) && (ENV["EXACT1_ROOT"] = kv[:root])
include(joinpath(@__DIR__, "exact1_lib.jl"))
pv, rp = collect_exact1()
nrow(pv) == 0 && error("no raw results under ", exact1_root())
for c in (:design, :law, :hypothesis, :process, :calibration, :statistic, :weights); pv[!, c] = string.(pv[!, c]); end
println("== family-wise null rejection (Gaussian errors, exact, CvM min-p): share of replicates in which some O_l rejects / any of F, O, O_l rejects")
h = filter(x -> x.hypothesis == "H0" && x.law == "gauss" && x.calibration == "exact" && x.statistic == "CvM" && x.weights == "minp", pv)
for d in ("single", "nested", "crossed", "finite", "three"), n in sort(unique(h.n))
    x = filter(y -> y.design == d && y.n == n, h)
    isempty(x) && continue
    lev = combine(groupby(filter(y -> startswith(y.process, "O_"), x), :rep), :p => (p -> any(p .<= 0.05)) => :rej)
    all = combine(groupby(x, :rep), :p => (p -> any(p .<= 0.05)) => :rej)
    @printf("  %-8s n=%5d  some O_l %.3f  any process %.3f  (%d replicates)\n", d, n, mean(lev.rej), mean(all.rej), nrow(all))
end
println("== agreement of the exact and the working-Gaussian decisions at α = 0.05 (Gaussian-error cells; CvM and KS; indicator and min-p)")
g2 = filter(x -> x.law == "gauss" && x.calibration in ("gauss", "exact") && x.weights in ("indicator", "minp"), pv)
w = dropmissing(unstack(select(g2, :design, :hypothesis, :n, :rep, :process, :statistic, :weights, :calibration, :p), :calibration, :p))
agree(v) = mean((v.gauss .<= 0.05) .== (v.exact .<= 0.05))
@printf("  all %.4f (%d decisions); O-type %.4f; F %.4f; F under H0 %.4f; F under alternatives %.4f\n", agree(w), nrow(w),
    agree(filter(y -> y.process != "F", w)), agree(filter(y -> y.process == "F", w)),
    agree(filter(y -> y.process == "F" && y.hypothesis == "H0", w)), agree(filter(y -> y.process == "F" && y.hypothesis != "H0", w)))
for n in sort(unique(w.n))
    x = filter(y -> y.n == n, w)
    @printf("  n=%5d: all %.4f; O-type %.4f; F %.4f\n", n, agree(x), agree(filter(y -> y.process != "F", x)), agree(filter(y -> y.process == "F", x)))
end
println("== mean CvM p-value difference, F exact minus F working-Gaussian, by n and design (min-p)")
for n in sort(unique(w.n)), d in unique(w.design)
    x = filter(y -> y.n == n && y.design == d && y.process == "F" && y.statistic == "CvM" && y.weights == "minp", w)
    isempty(x) || @printf("  n=%5d %-10s %+.4f (H0 rate exact %.3f gauss %.3f)\n", n, d, mean(x.exact .- x.gauss),
        mean(filter(y -> y.hypothesis == "H0", x).exact .<= 0.05), mean(filter(y -> y.hypothesis == "H0", x).gauss .<= 0.05))
end
