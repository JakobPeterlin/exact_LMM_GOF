# Standardized projected residuals of the kb07 fits (ML): for the random-intercept model and the
# maximal zero-correlation model, e_i = (R y)_i / (σ̂ √R_ii) with R the orthogonal projection onto
# col[X, Z]^⊥ (dense, n = 1789) and R_ii its diagonal (`projected_residuals` in src/application.jl);
# skewness, excess kurtosis, empirical quantiles next to the standard normal ones, the share beyond
# ±3 and the range of R_ii. The normal quantile–quantile plot (Fig. S4 of the paper) is drawn by
# scripts/paper_figures.jl.
#
#   julia +1.12 --project=. scripts/kb07_residuals.jl
#
# Writes tables/round2/kb07-residuals.csv.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Statistics, LinearAlgebra, Printf
using GOFLMMSimulations: APPLICATIONS, EFFECTS_CODING
const DIST = MixedModels.Distributions

df = load_dataset(:kb07)
contrasts = EFFECTS_CODING[:kb07]
models = Dict(APPLICATIONS[:kb07])
probs = [0.01, 0.05, 0.25, 0.5, 0.75, 0.95, 0.99]
rows = DataFrame([:model => String[], :n => Int[], :rank_XZ => Int[], :r => Int[], :d => Float64[], :sigma => Float64[], :mean => Float64[],
    :sd => Float64[], :skewness => Float64[], :excess_kurtosis => Float64[], :frac_beyond_3 => Float64[], :max_abs => Float64[],
    :Rii_min => Float64[], :Rii_max => Float64[],
    [Symbol("q", Int(100p)) => Float64[] for p in probs]..., [Symbol("normal_q", Int(100p)) => Float64[] for p in probs]...])
results = Dict{String,Any}()
for label in ("intercepts", "maximal, zero correlations")
    fm = fit(MixedModel, models[label], df; contrasts, progress=false)
    res = projected_residuals(fm)
    e = res.e
    m = mean(e)
    m2 = mean((e .- m) .^ 2); m3 = mean((e .- m) .^ 3); m4 = mean((e .- m) .^ 4)
    push!(rows, (label, res.n, res.rank_XZ, res.r, res.d, res.σ, m, sqrt(m2), m3 / m2^1.5, m4 / m2^2 - 3, mean(abs.(e) .> 3), maximum(abs, e),
        minimum(res.Rii), maximum(res.Rii), quantile(e, probs)..., quantile.(DIST.Normal(), probs)...))
    results[label] = res
    @printf("%s: n = %d, rank[X,Z] = %d, r = %d, d = %.4f, singular %s; mean %.4f, sd %.4f, skewness %.4f, excess kurtosis %.4f, |e| > 3: %.4f, R_ii in [%.4f, %.4f]\n",
        label, res.n, res.rank_XZ, res.r, res.d, issingular(fm), m, sqrt(m2), m3 / m2^1.5, m4 / m2^2 - 3, mean(abs.(e) .> 3), minimum(res.Rii), maximum(res.Rii))
    println("  quantiles ", join([@sprintf("%g%%: %.3f (N %.3f)", 100p, q, qn) for (p, q, qn) in zip(probs, quantile(e, probs), quantile.(DIST.Normal(), probs))], ", "))
end
mkpath(projectdir("tables", "round2"))
CSV.write(projectdir("tables", "round2", "kb07-residuals.csv"), rows)

println("wrote ", projectdir("tables", "round2", "kb07-residuals.csv"))
