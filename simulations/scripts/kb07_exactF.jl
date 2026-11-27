# The kb07 models with the exact test of the fixed-part process (paper 1): for each model of
# src/application.jl fitted by ML, the exact F test (offset c_F, the package's draws projected and rescaled) and,
# for reference, the package's working-Gaussian F test; B = 999, seed 1 as in scripts/kb07_tables.jl.
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 -t 4 --project=. scripts/kb07_exactF.jl
# Writes data/exp_pro/applicationRS/kb07-exactF.csv.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Random, Statistics, LinearAlgebra, SparseArrays, Printf, Dates
using GOFLMMSimulations: APPLICATIONS, EFFECTS_CODING, SCALES, weights_label, load_dataset, projection_model
include(scriptsdir("exact_lib.jl"))
BLAS.set_num_threads(Threads.nthreads())
df = load_dataset(:kb07); contrasts = EFFECTS_CODING[:kb07]
n_p = 1000
fin = [k for k in eachindex(SCALES) if isfinite(SCALES[k])]
wlab = [weights_label(λ, true) for λ in SCALES]
rows = DataFrame(model=String[], method=String[], statistic=String[], weights=String[], p=Float64[])
for (label, f) in APPLICATIONS[:kb07]
    fm = fit(MixedModel, f, df; contrasts, REML=false, progress=false)
    lmm = projection_model(fm; projection=:P1, whitening=:symmetric)
    Random.seed!(1)
    g = gof(lmm, n_p, SCALES; relative=true, processes=false)
    for (kk, w) in enumerate(wlab), (s, st) in enumerate(("KS", "CvM"))
        push!(rows, (label, "F_gaussian", st, w, g.p_vals[s, 1, kk]))
    end
    for (s, st) in enumerate(("KS", "CvM")); push!(rows, (label, "F_gaussian", st, "minp", g.p_minp[s, 1])); end
    N = Int(lmm.N); σ = lmm.σ; X = Matrix(lmm.X); Z = Matrix(sparse_Z(lmm)); y = lmm.y
    F = qr(hcat(X, Z), ColumnNorm()); dR = abs.(diag(F.R)); k = count(dR .> dR[1] * 1e-9); U = Matrix(F.Q)[:, 1:k]; r = N - k
    Ry = y - U * (U' * y); d = norm(Ry) / (σ * sqrt(r))
    eF = vec(GOFLMM.whiten(Matrix((y - X * lmm.β)'), lmm)) ./ σ
    cF = eF - Ry ./ σ
    Ξ0 = xi0_rows(g); RΞ = Ξ0 - (Ξ0 * U) * U'
    S = (d * sqrt(r)) .* RΞ ./ sqrt.(sum(abs2, RΞ; dims=2))
    E_F = S .+ cF'; E_F[1, :] = eF
    ks, cvm = process_statistics(E_F, g.procsF)
    for (kk, w) in enumerate(wlab), (s, T) in enumerate((ks[kk], cvm[kk]))
        push!(rows, (label, "F_exact", s == 1 ? "KS" : "CvM", w, mc_pvalue(T)))
    end
    for (s, Ts) in enumerate((ks, cvm)); pm_, _ = minp_rule([Ts[kk] for kk in fin]); push!(rows, (label, "F_exact", s == 1 ? "KS" : "CvM", "minp", pm_)); end
    sel = filter(x -> x.model == label && x.weights == "minp", rows)
    @printf("%-28s r=%d  %s\n", label, r, join([@sprintf("%s %s %.3f", m.method, m.statistic, m.p) for m in eachrow(sel)], ", "))
end
out = datadir("exp_pro", "applicationRS"); mkpath(out); CSV.write(joinpath(out, "kb07-exactF.csv"), rows); println("done")
