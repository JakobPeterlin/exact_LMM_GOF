# The exact F test (Theorem 4, offset c_F plus rescaled projected draws) and the projected marks with
# the F ordering ("O_F") against the package's working-Gaussian F test on the four omitted-slope
# stress designs of the graph-calibration study (f_g/stress.jl: the same data streams, seeds and
# working models; n = 992), full observed-value grid, B = n_p - 1 = 999, P1 projection, symmetric root.
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 --project=. scripts/exact_F_stress.jl \
#       design=nested_between hypothesis=H0 reps=1000 out=file.csv
#
# hypothesis=H0: correct fixed mean, omitted random slope (a fixed-mean null); hypothesis=fixed: the
# added curvature 0.25 ((x1 + x2 - 1)^2 - 1/6) / sqrt(7/180) of the study.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Random, Statistics, LinearAlgebra, SparseArrays, Printf, Dates
using GOFLMMSimulations: weights_label, weights_rank, SCALES, projection_model, replicate_seed, process_labels, build_scenario, DEFAULT_EFFECTS
using GOFLMM: paper_lmm, redraw!
include(scriptsdir("exact_lib.jl"))          # sparse_Z, xi0_rows, process_statistics, mc_pvalue, minp_rule

kv = Dict(String(split(a, '=')[1]) => String(split(a, '=')[2]) for a in ARGS if occursin('=', a))
design = Symbol(get(kv, "design", "nested_between")); hyp = Symbol(get(kv, "hypothesis", "H0"))
reps = parse(Int, get(kv, "reps", "1000")); n_p = parse(Int, get(kv, "n_p", "1000")); n = 992
out = get(kv, "out", "exactF_stress_$(design)_$(hyp).csv")

# ---- the data streams of f_g/stress.jl (base seed 2026102017, design ids 11-14), verbatim ----------
const BASE = 2026102017
const STRESS_ID = Dict(:nested_between => 11, :crossed_between => 12, :crossed_t5 => 13, :crossed_unbalanced => 14)
seedof(design, n, rep) = ((Int128(BASE) * 100 + STRESS_ID[design]) * 100000 + n) * 1000000 + rep
const FN_MISSING = @formula(y ~ 1 + x1 + x2 + (1 | outer) + (1 | inner))
const FC_MISSING = @formula(y ~ 1 + x1 + x2 + (1 + x1 | subject) + (1 | item))
function stress_data(design, hypothesis, n, rep)
    rng = MersenneTwister(seedof(design, n, rep))
    if design == :nested_between
        outer = repeat(1:31; inner=32); inner = repeat(1:124; inner=8)
        x1 = rand(rng, 31)[outer]; x2 = rand(rng, n)
        y = 1 .+ x1 .+ x2 .+ randn(rng, 31)[outer] .+ 3randn(rng, 31)[outer] .* x2 .+ 0.7randn(rng, 124)[inner] .+ randn(rng, n)
        df = DataFrame(; y, x1, x2, outer=string.(outer), inner=string.(inner)); formula = FN_MISSING
    else
        subject = repeat(1:32; inner=31); item = repeat(1:31, 32)
        if design == :crossed_unbalanced
            subject = rand(rng, 1:32, n); item = rand(rng, 1:31, n)
        end
        x1 = rand(rng, 31)[item]; x2 = rand(rng, n)
        draw(k) = design == :crossed_t5 ? [sqrt(3.0) * randn(rng) / sqrt(sum(abs2, randn(rng, 5))) for _ in 1:k] : randn(rng, k)
        u0 = draw(32); u1 = 0.75draw(32); v0 = draw(31); v1 = 3draw(31); noise = draw(n)
        y = 1 .+ x1 .+ x2 .+ u0[subject] .+ u1[subject] .* x1 .+ v0[item] .+ v1[item] .* x2 .+ noise
        df = DataFrame(; y, x1, x2, subject=string.(subject), item=string.(item)); formula = FC_MISSING
    end
    hypothesis == :fixed && (df.y .+= 0.25 .* ((x1 .+ x2 .- 1) .^ 2 .- 1 / 6) ./ sqrt(7 / 180))
    return df, formula
end
# ------------------------------------------------------------------------------------------------------

fin = [k for k in eachindex(SCALES) if isfinite(SCALES[k])]
wlab = [weights_label(λ, true) for λ in SCALES]
ws = nothing
rows = DataFrame(rep=Int[], method=String[], statistic=String[], weights=String[], p=Float64[], c_sel=Float64[])
info = DataFrame(rep=Int[], r=Int[], d=Float64[], sigma=Float64[], singular=Bool[], cF_outside_span=Float64[], t=Float64[])
t0 = time()
for rep in 1:reps
    df, formula = stress_data(design, hyp, n, rep)
    fm = fit(MixedModel, formula, df; REML=false, progress=false)
    lmm = projection_model(fm; projection=:P1, whitening=:symmetric)
    Random.seed!(seedof(design, n, rep) % Int64(2)^62)                 # the package's draws
    g = ws === nothing ? gof(lmm, n_p, SCALES; relative=true, processes=false) : gof(ws, lmm, SCALES; relative=true)
    global ws = g
    for (k, w) in enumerate(wlab), (s, st) in enumerate(("KS", "CvM"))
        push!(rows, (rep, "F_gaussian", st, w, g.p_vals[s, 1, k], NaN))
    end
    for (s, st) in enumerate(("KS", "CvM"))
        kk = g.k_minp[s, 1]
        push!(rows, (rep, "F_gaussian", st, "minp", g.p_minp[s, 1], kk > 0 ? SCALES[kk] : NaN))
    end
    N = Int(lmm.N); σ = lmm.σ
    X = Matrix(lmm.X); Z = Matrix(sparse_Z(lmm))
    Fs = svd(hcat(X, Z)); keep = Fs.S .> maximum(Fs.S) * 1e-9; U = Fs.U[:, keep]
    r = N - count(keep)
    y = lmm.y
    Ry = y - U * (U' * y)
    d = norm(Ry) / (σ * sqrt(r))
    eF = vec(GOFLMM.whiten(Matrix((y - X * lmm.β)'), lmm)) ./ σ
    cF = eF - Ry ./ σ
    cF_out = norm(cF - U * (U' * cF)) / max(norm(cF), 1e-300)
    Ξ0 = xi0_rows(g)
    RΞ = Ξ0 - (Ξ0 * U) * U'
    S = (d * sqrt(r)) .* RΞ ./ sqrt.(sum(abs2, RΞ; dims=2))
    E_F = S .+ cF'; E_F[1, :] = eF
    E_O = S; E_O[1, :] = Ry ./ σ
    for (meth, E) in (("F_exact", E_F), ("O_F", E_O))
        ks, cvm = process_statistics(E, g.procsF)
        for (k, w) in enumerate(wlab), (s, T) in enumerate((ks[k], cvm[k]))
            push!(rows, (rep, meth, s == 1 ? "KS" : "CvM", w, mc_pvalue(T), NaN))
        end
        for (s, Ts) in enumerate((ks, cvm))
            pm, kb = minp_rule([Ts[k] for k in fin])
            push!(rows, (rep, meth, s == 1 ? "KS" : "CvM", "minp", pm, SCALES[fin[kb]]))
        end
    end
    push!(info, (rep, r, d, σ, issingular(fm), cF_out, time() - t0))
    rep % 100 == 0 && println(design, " ", hyp, ": ", rep, " replicates, ", round(time() - t0; digits=0), " s")
end
CSV.write(out, rows); CSV.write(replace(out, ".csv" => "_info.csv"), info)
summ = combine(groupby(rows, [:method, :statistic, :weights]), :p => (p -> mean(p .<= 0.05)) => :rate, nrow => :reps)
show(sort(filter(r -> r.weights in ("indicator", "minp"), summ), [:statistic, :weights, :method]); allrows=true); println()
println("c_F outside ran(Pi), max relative: ", maximum(info.cF_outside_span), "; mean d = ", round(mean(info.d); digits=4),
    "; r = ", first(info.r), "; singular fits: ", mean(info.singular), "; ", round(time() - t0; digits=0), " s")
