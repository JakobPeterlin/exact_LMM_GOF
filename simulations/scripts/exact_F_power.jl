# The exact F test of Theorem 4 (secondary marks c_F + d sqrt(r) R xi_b / |R xi_b|, the fitted-value
# ordering of F) and the projected process with the fixed-part ordering (c_a = 0, "O_F"), against the
# package's Gaussian F reference, on the paper's own replicates (the paper seed, ML, B = n_p - 1,
# the six scale columns and the minimum-p rule). One scenario per call:
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 --project=. scripts/exact_F_power.jl \
#       design=nested hypothesis=fixed n=1000 reps=1000 out=exactF_nested_fixed_1000.csv
#
# Writes one row per replicate, method, statistic and scale column (p-value, selected c) to `out`, the
# per-replicate r, d, sigma-hat, singularity and the check that c_F lies in ran(Pi) to `*_info.csv`,
# and prints the rejection rates at 5% for indicator weights and the minimum-p rule.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Random, Statistics, LinearAlgebra, SparseArrays, Printf, Dates
using GOFLMMSimulations: replicate_seed, process_labels, weights_label, weights_rank, SCALES, build_scenario, DEFAULT_EFFECTS, projection_model
using GOFLMM: paper_lmm, redraw!
include(scriptsdir("exact_lib.jl"))          # PAPER_SEED, sparse_Z, xi0_rows, process_statistics, mc_pvalue, minp_rule

kv = Dict(String(split(a, '=')[1]) => String(split(a, '=')[2]) for a in ARGS if occursin('=', a))
design = Symbol(get(kv, "design", "nested")); hyp = Symbol(get(kv, "hypothesis", "fixed"))
n = parse(Int, get(kv, "n", "1000")); reps = parse(Int, get(kv, "reps", "1000")); n_p = parse(Int, get(kv, "n_p", "1000"))
out = get(kv, "out", "exactF_$(design)_$(hyp)_$(n).csv")

sc = build_scenario(design, hyp, n, DEFAULT_EFFECTS)
lmd = paper_lmm(sc.levels, n, sc.β, sc.σ; mfit=sc.mfit)
fin = [k for k in eachindex(SCALES) if isfinite(SCALES[k])]
wlab = [weights_label(λ, true) for λ in SCALES]
ws = nothing
rows = DataFrame(rep=Int[], method=String[], statistic=String[], weights=String[], p=Float64[], c_sel=Float64[])
info = DataFrame(rep=Int[], r=Int[], d=Float64[], sigma=Float64[], singular=Bool[], cF_outside_span=Float64[], t=Float64[])
t0 = time()
for rep in 1:reps
    Random.seed!(replicate_seed(PAPER_SEED, design, n, rep))
    redraw!(lmd, sc.levels)                                             # the paper's data set
    fm = GOFLMM.fit(lmd; REML=false, progress=false)
    lmm = projection_model(fm; projection=:P1, whitening=:symmetric)
    g = ws === nothing ? gof(lmm, n_p, SCALES; relative=true, processes=false) : gof(ws, lmm, SCALES; relative=true)
    global ws = g
    for (k, w) in enumerate(wlab), (s, st) in enumerate(("KS", "CvM"))  # the package's Gaussian F test
        push!(rows, (rep, "F_gaussian", st, w, g.p_vals[s, 1, k], NaN))
    end
    for (s, st) in enumerate(("KS", "CvM"))
        kk = g.k_minp[s, 1]
        push!(rows, (rep, "F_gaussian", st, "minp", g.p_minp[s, 1], kk > 0 ? SCALES[kk] : NaN))
    end
    N = Int(lmm.N); σ = lmm.σ
    X = Matrix(lmm.X); Z = Matrix(sparse_Z(lmm))
    Fs = svd(hcat(X, Z)); keep = Fs.S .> maximum(Fs.S) * 1e-9; U = Fs.U[:, keep]   # orthonormal basis of col[X, Z]
    r = N - count(keep)
    y = lmm.y
    Ry = y - U * (U' * y)
    d = norm(Ry) / (σ * sqrt(r))
    eF = vec(GOFLMM.whiten(Matrix((y - X * lmm.β)'), lmm)) ./ σ        # the package's primary F marks
    cF = eF - Ry ./ σ                                                   # the H-measurable offset of Proposition S1
    cF_out = norm(cF - U * (U' * cF)) / max(norm(cF), 1e-300)           # ~0: c_F in ran(Pi)
    Ξ0 = xi0_rows(g)                                                    # the package's draws xi_b, n_p × N
    RΞ = Ξ0 - (Ξ0 * U) * U'
    S = (d * sqrt(r)) .* RΞ ./ sqrt.(sum(abs2, RΞ; dims=2))             # exact draws (11)
    E_F = S .+ cF'; E_F[1, :] = eF                                      # exact F: offset + rescaled draws, observed in row 1
    E_O = S; E_O[1, :] = Ry ./ σ                                        # projected marks with the F ordering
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
    rep % 100 == 0 && println(design, " ", hyp, " n=", n, ": ", rep, " replicates, ", round(time() - t0; digits=0), " s")
end
CSV.write(out, rows); CSV.write(replace(out, ".csv" => "_info.csv"), info)
summ = combine(groupby(rows, [:method, :statistic, :weights]), :p => (p -> mean(p .<= 0.05)) => :rate, nrow => :reps)
show(sort(filter(r -> r.weights in ("indicator", "minp"), summ), [:statistic, :weights, :method]); allrows=true); println()
println("c_F outside ran(Pi), max relative: ", maximum(info.cF_outside_span), "; mean d = ", round(mean(info.d); digits=4),
    "; r = ", first(info.r), "; singular fits: ", mean(info.singular), "; ", round(time() - t0; digits=0), " s")
