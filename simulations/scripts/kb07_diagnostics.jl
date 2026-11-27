# Diagnostics of the exact conditional representation for the kb07 models (paper, Sections on the
# exact structure and the application), the REML check of the five models, and the "exact
# conditional" calibration of the tests.
#
#   julia +1.12 --project=. scripts/kb07_diagnostics.jl [n_p=1000]
#
# For every model of the kb07 sequence (src/application.jl), fitted by ML:
#   * n, rank(Z), rank[X, Z], r = n − rank[X, Z], d = ‖R y‖/(σ̂ √r), with R the projection onto
#     col[X, Z]^⊥;
#   * the grid variances v̂ of condition (PN) for F, O, O_subj, O_item with indicator weights (KS:
#     max over the fitted grid of n⁻¹ s(t)ᵀ R s(t), CvM: its average over the grid), and for the five
#     relative scales (CSV);
#   * the quantities of the exact conditional representation (Proposition 3 / Theorem S53): for the
#     O-type processes the offset c_O = σ̂⁻¹ P M y (M = I − X (Xᵀ V̂⁻¹ X)⁻¹ Xᵀ V̂⁻¹, P = I − Z Z⁺),
#     a_n = max over processes, scale columns and grid points of n^{-1/2} |s(t)ᵀ c_O|, the extra
#     covariance Δ_O = Σ_O − R with Σ_O = P − P X (Xᵀ V̂⁻¹ X)⁻¹ Xᵀ P, κ_n = max over the grid of
#     n⁻¹ s(t)ᵀ Δ_O s(t), and tr(Δ_O); the same for the F process with the implemented whitener
#     (CSV only);
#   * the distance of the fixed design from the orthogonal-split condition: max |Z_subjᵀ x_k| and
#     max |Z_itemᵀ x_k| over the effects-coded contrast columns x_k;
#   * "exact conditional" p-values: the b-th Gaussian secondary mark vector is replaced by
#     c_a + d √r R ξ_b / ‖R ξ_b‖ with the same ξ_b (the package's draws ξ₀), the same orderings and
#     scales, and the KS/CvM p-values with indicator weights, the five relative scales and the
#     minimum-p rule are recomputed (O, O_subj, O_item, and F with the implemented whitener; the
#     symmetric root V̂^{-1/2} as a CSV extra). The Gaussian p-values are recomputed densely with the
#     same draws first and compared with the package's.
# The five models are also fitted by REML and tested (same draws).
#
# Writes tables/application/kb07-diagnostics.{tex,csv}, kb07-exact.{tex,csv}, kb07-reml.{tex,csv}
# and copies the .tex files to ../paper1/tables/.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Printf, Statistics, LinearAlgebra, Random
using GOFLMMSimulations: SCALES, APPLICATIONS, EFFECTS_CODING, gof_table, weights_label

kv = Dict(Symbol(k) => parse(Int, v) for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='))
n_p = get(kv, :n_p, 1000)
copy_to_paper = get(kv, :copy, 1) == 1                 # copy=0: do not touch the copies in ../paper1/tables
BLAS.set_num_threads(min(8, Sys.CPU_THREADS))
out = projectdir("tables", "application")
mkpath(out)
paper_tables = joinpath(dirname(projectdir()), "tables")

## ---------------------------------------------------------------- dense statistics of the processes

"Orthonormal basis of the column space of `A` (singular values above the usual rank tolerance) and its rank."
function col_basis(A)
    F = svd(A)
    tol = maximum(F.S) * maximum(size(A)) * eps(Float64)
    k = count(>(tol), F.S)
    return F.U[:, 1:k], k
end

"""
The weight matrix (observations × sorted thresholds) of a process with ordering values `y`, sorted
thresholds `v` and absolute scale `λ`: the indicator 1{y_i ≤ v_j} for λ ≥ INDICATOR_SCALE, otherwise
the quintic weight p(λ(y_i − v_j)) on (0, 1), 1 below and 0 above (the package's kernels, ties included).
"""
function weight_matrix(y, v, λ)
    N = length(y)
    S = zeros(N, N)
    if λ >= GOFLMM.INDICATOR_SCALE
        @inbounds for j in 1:N, i in 1:N
            S[i, j] = y[i] <= v[j] ? 1.0 : 0.0
        end
    else
        @inbounds for j in 1:N, i in 1:N
            x = λ * (y[i] - v[j])
            S[i, j] = x <= 0 ? 1.0 : x < 1 ? GOFLMM.p(x) : 0.0
        end
    end
    return S
end

"KS and root-CvM statistics of the processes `N^{-1/2} Sᵀ E` (one column of `E` per mark vector)."
function grid_statistics(S, E)
    W = (S' * E) ./ sqrt(size(S, 1))
    return vec(maximum(abs, W; dims=1)), vec(sqrt.(sum(abs2, W; dims=1)))
end

"The package's Monte Carlo p-value: the share of the n_p statistics (the observed first) at least the observed."
pvalue(T) = count(>=(T[1]), T) / length(T)

"The package's min-p rule over the scales `Ts` (vectors of statistics, the observed first): p-value and selected index."
function minp_rule(Ts)
    n = length(Ts[1])
    M = ones(n)
    best, bestval = 0, Inf
    for (k, T) in enumerate(Ts)
        sv = sort(T)
        for b in 1:n
            p = (n - searchsortedfirst(sv, T[b]) + 1) / n
            M[b] = min(M[b], p)
            b == 1 && p < bestval && (bestval = p; best = k)
        end
    end
    return count(<=(M[1]), M) / n, best
end

## ---------------------------------------------------------------- one model

"""
All dense quantities of a fitted model: the design matrices in the package's observation order,
V̂, the projections, the GLS residual map, the offsets, Δ, the whiteners and the draws of `g`.
"""
function dense_model(g)
    lmm = g.lmm
    N = Int(lmm.N)
    X, y, β, σ = lmm.X, lmm.y, lmm.β, lmm.σ
    Z = GOFLMM.get_Z(lmm.ran_efs, lmm.col_starts)
    q = size(Z, 2)
    Λ = zeros(q, q)
    for (l, re) in enumerate(lmm.ran_efs)
        k, m = Int(re.groups.k), Int(re.groups.n)
        λ = Matrix(re.λ)
        for gi in 1:m
            cols = Int(lmm.col_starts[l]) + (gi - 1) * k .+ (1:k)
            Λ[cols, cols] = λ
        end
    end
    Zλ = Z * Λ
    V = Symmetric(I + Zλ * Zλ')
    Vc = cholesky(V)
    ViX = Vc \ X
    IX = Symmetric(X' * ViX)
    L = IX \ ViX'                                  # GLS coefficient map
    M = I - X * L
    Uz, rz = col_basis(Z)
    Uxz, rxz = col_basis([X Z])
    P = I - Uz * Uz'
    S = Uxz * Uxz'
    R = I - S
    r = N - rxz
    d = norm(R * y) / (σ * sqrt(r))
    A_O = P * M
    ΣO = P - (P * X) * (IX \ (X' * P))
    ΔO = Symmetric(ΣO - R)
    B = GOFLMM.whiten(Matrix{Float64}(I, N, N), lmm)     # the implemented whitener: rows x ↦ x B
    WF = Matrix(B')                                      # column form, WF V̂ WFᵀ = I
    A_F = WF * M
    ΣF = I - (WF * X) * (IX \ (X' * WF'))
    ΔF = Symmetric(ΣF - R)
    ev = eigen(V)
    Wsym = ev.vectors * Diagonal(1 ./ sqrt.(ev.values)) * ev.vectors'
    A_Fs = Wsym * M
    ΣFs = I - (Wsym * X) * (IX \ (X' * Wsym'))
    ΔFs = Symmetric(ΣFs - R)
    Sy = S * y
    # the draws of the package: ξ₀ (n_p × N, in blocks of ws.R rows) and ξ₁ (rows 1:n_p of Ξ1)
    ws = g.ws
    Ξ0 = zeros(N, g.n_p)
    for b in 1:g.n_p
        blk, m = fldmod1(b, ws.R)
        Ξ0[:, b] = @view ws.Ξ0[m, :, blk]
    end
    Ξ1 = Matrix(ws.Ξ1[1:g.n_p, :]')
    U = Ξ0 + Zλ * Ξ1                                     # the pseudo-residuals u_b = ξ₀_b + Zλ ξ₁_b
    checks = (gls=maximum(abs, β - L * y), whiten=maximum(abs, WF * V * WF' - I), AR_O=maximum(abs, A_O * R - R),
        AR_F=maximum(abs, A_F * R - R), eigmin_ΔO=minimum(eigvals(ΔO)), eigmax_ΔO=maximum(eigvals(ΔO)))
    return (; lmm, N, X, y, β, σ, Z, V, IX, L, M, P, S, R, r, d, rz, rxz, Sy, Ξ0, U,
        A=Dict("O" => A_O, "F" => A_F, "F_sym" => A_Fs), Δ=Dict("O" => ΔO, "F" => ΔF, "F_sym" => ΔFs), checks)
end

"""
The ordering values of the processes (F, O, O_l in the package's level order), evaluated row by row in
one fixed coefficient order so that observations with identical design rows get identical values:
BLAS products give mathematically identical rows values differing by one ulp, which splits the
structural ties of the kb07 orderings (eight fitted cell means for F) into 10--13 distinct thresholds;
the revalidated package of the paper evaluates repeated rows consistently (paper1_B/application-audit.md).
"""
function orderings(lmm, labels)
    N, p = size(lmm.X)
    yF = zeros(N)
    for i in 1:N
        s = 0.0
        for k in 1:p
            s += lmm.X[i, k] * lmm.β[k]
        end
        yF[i] = s
    end
    Zbs = map(lmm.ran_efs) do re
        out = zeros(N)
        for i in 1:N
            s = 0.0
            g = re.groups.refs[i]
            for c in axes(re.Z, 1)
                s += re.Z[c, i] * re.b[c, g]
            end
            out[i] = s
        end
        out
    end
    ys = Dict{String,Vector{Float64}}("F" => yF, "O" => yF + sum(Zbs))
    for (l, lab) in enumerate(labels[3:end])
        ys[lab] = yF + Zbs[l]
    end
    return ys
end

"Which mark map a process uses: `O` for every O-type process, otherwise its own name."
mark_key(process) = startswith(process, "O") ? "O" : process

"""
Everything of one model: the Gaussian p-values recomputed densely with the package's draws, the
exact-conditional p-values, and the diagnostics per process and scale.
"""
function analyse_model(label, fm, g, labels; diagnostics::Bool=true)
    dm = dense_model(g)
    (; N, y, σ, r, d, R, Sy, Ξ0, U) = dm
    n_p = g.n_p
    sqrtN = sqrt(N)
    ys = orderings(dm.lmm, labels)
    RΞ = R * Ξ0
    exact_core = RΞ ./ sqrt.(sum(abs2, RΞ; dims=1)) .* (d * sqrt(r))   # d √r R ξ_b / ‖R ξ_b‖
    # marks per mark map: Gaussian secondary A u_b, primary A y / σ̂, exact secondary c_a + core
    marks = Dict{String,NamedTuple}()
    for (key, A) in dm.A
        E = A * U
        E[:, 1] = A * y ./ σ
        c = A * Sy ./ σ
        Eex = c .+ exact_core
        Eex[:, 1] = E[:, 1]
        marks[key] = (; gauss=E, exact=Eex, c)
    end
    plan_check = (eO=maximum(abs, g.plan.eO ./ σ - marks["O"].gauss[:, 1]), eF=maximum(abs, g.plan.eF ./ σ - marks["F"].gauss[:, 1]))

    prows = DataFrame(model=String[], process=String[], whitener=String[], calibration=String[], weights=String[],
        KS=Float64[], CvM=Float64[], c_sel_KS=Float64[], c_sel_CvM=Float64[], degenerate=Bool[])
    drows = DataFrame(model=String[], process=String[], weights=String[], v_KS=Float64[], v_CvM=Float64[],
        a_n=Float64[], kappa_n=Float64[], a_n_F=Float64[], kappa_n_F=Float64[])
    pack = Dict{Tuple{String,String,String},Float64}()      # (process, calibration, weights) => max |p − package p|, Gaussian only
    procs = [(lab, "F") for lab in labels if lab == "F"]
    append!(procs, [(lab, "O") for lab in labels if lab != "F"])
    push!(procs, ("F", "F_sym"))

    for (lab, key) in procs
        yv = ys[lab]
        perm = sortperm(yv)
        v = yv[perm]
        λs = [GOFLMM.absolute_scale(v, c, true) for c in SCALES]
        fin = findall(isfinite, SCALES)
        stats = Dict{String,Vector{Vector{Vector{Float64}}}}()  # calibration => [scale][KS, CvM] vectors
        for cal in ("gauss", "exact")
            stats[cal] = Vector{Vector{Vector{Float64}}}(undef, length(SCALES))
        end
        for (k, λ) in enumerate(λs)
            Sw = weight_matrix(yv, v, λ)
            for cal in ("gauss", "exact")
                ks, cvm = grid_statistics(Sw, getfield(marks[key], Symbol(cal)))
                stats[cal][k] = [ks, cvm]
            end
            if key != "F_sym" && diagnostics
                # diagnostics: grid variances with R, offsets and extra covariance
                RS = R * Sw
                diagR = vec(sum(Sw .* RS; dims=1)) ./ N
                cO = marks["O"].c
                a_O = maximum(abs, Sw' * cO) / sqrtN
                κ_O = maximum(vec(sum(Sw .* (dm.Δ["O"] * Sw); dims=1))) / N
                a_F = maximum(abs, Sw' * marks["F"].c) / sqrtN
                κ_F = maximum(vec(sum(Sw .* (dm.Δ["F"] * Sw); dims=1))) / N
                push!(drows, (label, lab, weights_label(SCALES[k], true), maximum(diagR), mean(diagR), a_O, κ_O, a_F, κ_F))
            end
        end
        isdeg(T) = (m = maximum(T); m < 1e-10 || maximum(T) - minimum(T) <= 1e-9 * m)
        for cal in ("gauss", "exact")
            deg = [isdeg(stats[cal][k][1]) && isdeg(stats[cal][k][2]) for k in eachindex(SCALES)]
            for (k, c) in enumerate(SCALES)
                pks, pcv = pvalue(stats[cal][k][1]), pvalue(stats[cal][k][2])
                push!(prows, (label, lab, key, cal, weights_label(c, true), pks, pcv, NaN, NaN, deg[k]))
            end
            (pm1, k1) = minp_rule([stats[cal][k][1] for k in fin])
            (pm2, k2) = minp_rule([stats[cal][k][2] for k in fin])
            push!(prows, (label, lab, key, cal, "minp", pm1, pm2, SCALES[fin[k1]], SCALES[fin[k2]], all(deg[fin])))
        end
        # agreement of the dense Gaussian p-values with the package's
        if key != "F_sym"
            j = findfirst(==(lab), labels)
            dev = 0.0
            for k in eachindex(SCALES), s in 1:2
                dev = max(dev, abs(pvalue(stats["gauss"][k][s]) - g.p_vals[s, j, k]))
            end
            pack[(lab, "fixed", key)] = dev
            pm = [minp_rule([stats["gauss"][k][s] for k in fin])[1] for s in 1:2]
            pack[(lab, "minp", key)] = maximum(abs.(pm .- g.p_minp[:, j]))
        end
    end

    # the distance of the fixed design from the orthogonal split: intercept indicator matrices of the levels
    contrasts = dm.X[:, 2:end]
    orth = Dict{String,Float64}()
    for (l, re) in enumerate(dm.lmm.ran_efs)
        name = string(fm.reterms[l].trm.sym)
        Zl = zeros(N, Int(re.groups.n))
        for (i, gi) in enumerate(re.groups.refs)
            Zl[i, gi] = 1.0
        end
        orth[name] = maximum(abs, Zl' * contrasts)
    end

    ndistinct = Dict(lab => length(unique(ys[lab])) for lab in labels)
    summary = (; model=label, n=N, rank_Z=dm.rz, rank_XZ=dm.rxz, r, d, tr_ΔO=tr(dm.Δ["O"]), tr_ΔF=tr(dm.Δ["F"]),
        norm_cO=norm(marks["O"].c), norm_cF=norm(marks["F"].c), checks=dm.checks, plan_check, orth, ndistinct,
        singular=issingular(fm), dof=dof(fm), objective=objective(fm))
    return prows, drows, summary, pack
end

## ---------------------------------------------------------------- run

df = load_dataset(:kb07)
contrasts = EFFECTS_CODING[:kb07]
all_p = DataFrame[]
all_d = DataFrame[]
summaries = NamedTuple[]
reml_rows = DataFrame[]
ml_rows = DataFrame[]

reml_p = DataFrame[]
pack_ml = Dict{String,Any}()
pack_reml = Dict{String,Any}()

for (label, f) in APPLICATIONS[:kb07]
    println("\n== ", label)
    t_fit = @elapsed fm = fit(MixedModel, f, df; contrasts, progress=false)
    t_gof = @elapsed (tab, g) = gof_table(fm; n_p)                         # seed 1, as scripts/application.jl
    labels = ["F"; "O"; ["O_" * string(rt.trm.sym) for rt in fm.reterms]]
    tab.model .= label
    tab.objective .= objective(fm)
    tab.singular .= issingular(fm)
    push!(ml_rows, tab)
    @printf("ML fit %.2f s, test %.2f s; loglik %.3f, dof %d, singular %s\n", t_fit, t_gof, loglikelihood(fm), dof(fm), issingular(fm))

    t_an = @elapsed (prows, drows, summary, pack) = analyse_model(label, fm, g, labels)
    prows.fit .= "ML"
    push!(all_p, prows)
    push!(all_d, drows)
    push!(summaries, summary)
    pack_ml[label] = pack
    @printf("dense analysis %.1f s: n = %d, rank Z = %d, rank [X Z] = %d, r = %d, d = %.4f, tr Δ_O = %.4f, ‖c_O‖ = %.4f\n",
        t_an, summary.n, summary.rank_Z, summary.rank_XZ, summary.r, summary.d, summary.tr_ΔO, summary.norm_cO)
    println("distinct ordering values: ", summary.ndistinct)
    println("checks: ", summary.checks, "\n primary marks vs package: ", summary.plan_check)
    println("max |dense Gaussian p − package p| (the package splits tied orderings): ", sort(collect(pack); by=first))
    println("orthogonal split: max |Z_lᵀ x_k| = ", summary.orth)

    # REML: the same draws (seed 1), dense tie-exact p-values
    t_reml = @elapsed fmr = fit(MixedModel, f, df; contrasts, REML=true, progress=false)
    (tabr, gr) = gof_table(fmr; n_p)
    tabr.model .= label
    tabr.objective .= objective(fmr)                 # the REML criterion (loglikelihood is undefined for REML fits)
    tabr.singular .= issingular(fmr)
    push!(reml_rows, tabr)
    (prows_r, _, summary_r, pack_r) = analyse_model(label, fmr, gr, labels; diagnostics=false)
    prows_r.fit .= "REML"
    push!(reml_p, prows_r)
    pack_reml[label] = pack_r
    @printf("REML fit %.2f s, singular %s, d = %.4f\n", t_reml, issingular(fmr), summary_r.d)
end

pvals = reduce(vcat, all_p)                      # dense, tie-exact: ML
pvals_reml = reduce(vcat, reml_p)                 # dense, tie-exact: REML
diags = reduce(vcat, all_d)
ml = reduce(vcat, ml_rows)                        # the package's own p-values (ML)
reml = reduce(vcat, reml_rows)                    # the package's own p-values (REML)

## ---------------------------------------------------------------- CSV outputs

models = first.(APPLICATIONS[:kb07])
procs = ["F", "O", "O_subj", "O_item"]
fmt3(x) = @sprintf("%.3f", abs(x) < 5e-4 ? 0.0 : x)       # no "-0.000" for rounding-level negatives
fmt4(x) = @sprintf("%.4f", abs(x) < 5e-5 ? 0.0 : x)

# diagnostics CSV: one row per model with the indicator-weight grid variances and the maxima over scales
dsum = DataFrame(model=String[], n=Int[], rank_Z=Int[], rank_XZ=Int[], r=Int[], d=Float64[],
    v_KS_F=Float64[], v_CvM_F=Float64[], v_KS_O=Float64[], v_CvM_O=Float64[], v_KS_O_subj=Float64[], v_CvM_O_subj=Float64[],
    v_KS_O_item=Float64[], v_CvM_O_item=Float64[], a_n_indicator=Float64[], a_n_all_scales=Float64[],
    kappa_n_indicator=Float64[], kappa_n_all_scales=Float64[], tr_Delta_O=Float64[], norm_c_O=Float64[],
    a_n_F_indicator=Float64[], kappa_n_F_indicator=Float64[], tr_Delta_F=Float64[],
    max_Zsubj_x=Float64[], max_Zitem_x=Float64[], singular=Bool[], dof=Int[], objective=Float64[])
for s in summaries
    dd = filter(r -> r.model == s.model, diags)
    ind = filter(r -> r.weights == "indicator", dd)
    v(p, col) = (r = filter(x -> x.process == p, ind); nrow(r) == 1 ? r[1, col] : NaN)
    otype = filter(r -> r.process != "F", dd)
    oind = filter(r -> r.weights == "indicator", otype)
    push!(dsum, (s.model, s.n, s.rank_Z, s.rank_XZ, s.r, s.d,
        v("F", :v_KS), v("F", :v_CvM), v("O", :v_KS), v("O", :v_CvM), v("O_subj", :v_KS), v("O_subj", :v_CvM),
        v("O_item", :v_KS), v("O_item", :v_CvM),
        maximum(oind.a_n), maximum(otype.a_n), maximum(oind.kappa_n), maximum(otype.kappa_n), s.tr_ΔO, s.norm_cO,
        maximum(filter(r -> r.process == "F", ind).a_n_F), maximum(filter(r -> r.process == "F", ind).kappa_n_F), s.tr_ΔF,
        s.orth["subj"], s.orth["item"], s.singular, s.dof, s.objective))
end
CSV.write(joinpath(out, "kb07-diagnostics.csv"), dsum)
CSV.write(joinpath(out, "kb07-diagnostics-by-scale.csv"), diags)
CSV.write(joinpath(out, "kb07-exact.csv"), vcat(pvals, pvals_reml))

# REML next to ML: the dense tie-exact Gaussian p-values of both fits (the implemented whitener for F),
# with the package's own values (split ties) as extra columns
dense(pv, suffix) = select(filter(r -> r.calibration == "gauss" && r.whitener != "F_sym", pv), :model, :process, :weights,
    :KS => "KS_$suffix", :CvM => "CvM_$suffix", :c_sel_KS => "c_sel_KS_$suffix", :c_sel_CvM => "c_sel_CvM_$suffix", :degenerate => "degenerate_$suffix")
package(tab, suffix) = select(tab, :model, :process, :weights, :KS => "KS_package_$suffix", :CvM => "CvM_package_$suffix", :singular => "singular_$suffix")
side = outerjoin(dense(pvals, "ML"), dense(pvals_reml, "REML"), package(ml, "ML"), package(reml, "REML"); on=[:model, :process, :weights])
sort!(side, [:model, :process, order(:weights; by=GOFLMMSimulations.weights_rank)])
CSV.write(joinpath(out, "kb07-reml.csv"), side)

## ---------------------------------------------------------------- LaTeX tables

function write_table(name, tex)
    write(joinpath(out, name), tex)
    copied = copy_to_paper && isdir(paper_tables)
    copied && write(joinpath(paper_tables, name), tex)
    println("wrote ", joinpath(out, name), copied ? " (+ copy in paper1/tables)" : "")
end

short(m) = replace(m, "maximal, zero correlations" => "maximal, zero correl.", "subject and item slopes" => "subject and item slopes")
cap(m) = uppercasefirst(short(m))

# the diagnostics table (one row per model; the paper's text width is 372 pt, hence scaled units)
let io = IOBuffer()
    s1 = summaries[1]
    shortm = Dict("intercepts" => "Intercepts", "item slope" => "Item slope", "subject and item slopes" => "Subj.\\ and item slopes",
        "item slopes, all factors" => "Item slopes, all", "maximal, zero correlations" => "Maximal, zero corr.")
    f1(x) = @sprintf("%.1f", abs(x) < 0.05 ? 0.0 : x)
    f2(x) = @sprintf("%.2f", abs(x) < 0.005 ? 0.0 : x)
    println(io, "\\begin{table}[htbp]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{2pt}")
    println(io, "\\caption{Diagnostics of the exact conditional representation for the five \\texttt{kb07} models (ML fits, \$n=$(s1.n)\$): " *
                "the rank of \$\\bm Z\$, \$r=n-\\operatorname{rank}[\\bm X,\\bm Z]\$ (so that \$\\operatorname{rank}[\\bm X,\\bm Z]=n-r\$), the noise ratio " *
                "\$d=\\|\\bm R\\bm y\\|/(\\widehat\\sigma\\sqrt r)\$; the grid variances \$\\widehat v\$ of condition (PN) with indicator " *
                "weights (KS: maximum, CvM: average of \$n^{-1}\\bm s(t)^{\\mathsf T}\\bm R\\bm s(t)\$ over the fitted grid, in units of " *
                "\$10^{-2}\$) for the three projected processes; and the offset bound " *
                "\$a_n=\\max n^{-1/2}|\\bm s(t)^{\\mathsf T}\\bm c_O|\$ and the extra-covariance bound " *
                "\$\\kappa_n=\\max n^{-1}\\bm s(t)^{\\mathsf T}\\bm\\Delta_O\\bm s(t)\$, both maximised over the three \$O\$-type orderings, " *
                "the grid points and the six scale columns (indicator weights and \$c\\in\\{1,2,10,100,1000\\}\$), and " *
                "\$\\operatorname{tr}(\\bm\\Delta_O)\$, in units of \$10^{-3}\$, \$10^{-6}\$ and \$10^{-3}\$.}")
    println(io, "\\label{tab:kb07-diagnostics}")
    println(io, "\\begin{tabular}{@{}lrrr rrr rrr rrr@{}}\n\\toprule")
    println(io, " & & & & \\multicolumn{3}{c}{\$10^{2}\\widehat v\$, KS} & \\multicolumn{3}{c}{\$10^{2}\\widehat v\$, CvM} & & & \\\\")
    println(io, "\\cmidrule(lr){5-7}\\cmidrule(lr){8-10}")
    println(io, "Model & \$\\operatorname{rank}\\bm Z\$ & \$r\$ & \$d\$ & " *
                "\$O\$ & \$O_{\\mathrm{subj}}\$ & \$O_{\\mathrm{item}}\$ & \$O\$ & \$O_{\\mathrm{subj}}\$ & \$O_{\\mathrm{item}}\$ & " *
                "\$10^{3}a_n\$ & \$10^{6}\\kappa_n\$ & \$10^{3}\\operatorname{tr}\\bm\\Delta_O\$ \\\\\n\\midrule")
    for row in eachrow(dsum)
        vs = 100 .* [row.v_KS_O, row.v_KS_O_subj, row.v_KS_O_item, row.v_CvM_O, row.v_CvM_O_subj, row.v_CvM_O_item]
        println(io, shortm[row.model], " & ", row.rank_Z, " & ", row.r, " & ", fmt3(row.d), " & ",
            join(f1.(vs), " & "), " & ", f2(1e3 * row.a_n_all_scales), " & ", f2(1e6 * row.kappa_n_all_scales), " & ", f2(1e3 * row.tr_Delta_O), " \\\\")
    end
    println(io, "\\bottomrule\n\\end{tabular}")
    println(io, "\\par\\smallskip\\begin{minipage}{\\linewidth}\\footnotesize")
    println(io, "\$\\bm R\$ projects onto \$\\operatorname{col}[\\bm X,\\bm Z]^{\\perp}\$, \$\\bm P=\\bm I-\\bm Z\\bm Z^{+}\$, " *
                "\$\\bm c_O=\\widehat\\sigma^{-1}\\bm P\\bm M\\bm y\$ with \$\\bm M\$ the GLS residual map at the fitted covariance, " *
                "\$\\bm\\Delta_O=\\bm\\Sigma_O-\\bm R\$ with \$\\bm\\Sigma_O=\\bm P-\\bm P\\bm X(\\bm X^{\\mathsf T}\\widehat{\\bm V}^{-1}\\bm X)^{-1}\\bm X^{\\mathsf T}\\bm P\$. " *
                "The \$F\$ weights are constant on the eight factor cells and lie in \$\\operatorname{col}(\\bm X)\$, so the grid variance of \$F\$ is " *
                "exactly zero in every model (not shown); " *
                "in the maximal model the level-specific weight vectors lie in \$\\operatorname{col}(\\bm Z)\$ and their grid variances vanish too. " *
                "Fixed design \$\\bm X=[\\bm 1,\\text{contrasts}]\$ with effects coding of the three binary factors: " *
                @sprintf("\$\\max_k|\\bm Z_{\\mathrm{subj}}^{\\mathsf T}\\bm x_k|=%g\$ and \$\\max_k|\\bm Z_{\\mathrm{item}}^{\\mathsf T}\\bm x_k|=%g\$ ", dsum.max_Zsubj_x[1], dsum.max_Zitem_x[1]) *
                "over the seven contrast columns (0 for a complete balanced design; the three missing cells of the \$56\\times32\$ layout give the departure).")
    println(io, "\\end{minipage}\n\\end{table}")
    write_table("kb07-diagnostics.tex", String(take!(io)))
end

# the exact-conditional table
let io = IOBuffer()
    cell(m, p, cal, w) = begin
        r = filter(x -> x.model == m && x.process == p && x.whitener != "F_sym" && x.calibration == cal && x.weights == w, pvals)
        nrow(r) == 1 || return "--"
        r.degenerate[1] ? "\\textemdash" : fmt3(r.KS[1]) * "/" * fmt3(r.CvM[1])
    end
    println(io, "\\begin{table}[htbp]\n\\centering\n\\footnotesize\n\\setlength{\\tabcolsep}{3pt}")
    println(io, "\\caption{Gaussian and exact-conditional \$p\$-values (KS/CvM, \$B=$(n_p - 1)\$, ML fits) for the \\texttt{kb07} models. " *
                "Gaussian: the secondary marks of the paper's construction. Exact: the \$b\$th secondary mark vector is replaced by " *
                "\$\\bm c_a+d\\sqrt r\\,\\bm R\\bm\\xi_b/\\|\\bm R\\bm\\xi_b\\|\$ with the same \$\\bm\\xi_b\$, orderings and scales " *
                "(Proposition~3), under which the primary and secondary statistics are conditionally i.i.d. " *
                "I denotes indicator weights and D the data-driven scale (minimum-\$p\$ rule over \$c\\in\\{1,2,10,100,1000\\}\$). " *
                "\$F\$ uses the implemented whitener.}")
    println(io, "\\label{tab:kb07-exact}")
    println(io, "\\begin{tabular}{@{}llcccc@{}}\n\\toprule")
    println(io, " & & \\multicolumn{2}{c}{Gaussian} & \\multicolumn{2}{c}{Exact conditional} \\\\\n\\cmidrule(lr){3-4}\\cmidrule(lr){5-6}")
    println(io, "Model & Process & I & D & I & D \\\\\n\\midrule")
    for (i, m) in enumerate(models)
        for (j, p) in enumerate(["O", "O_subj", "O_item", "F"])
            pl = p == "F" ? "\$F\$" : p == "O" ? "\$O\$" : "\$O_{\\mathrm{" * p[3:end] * "}}\$"
            println(io, j == 1 ? "\\multirow{4}{*}{" * cap(m) * "}" : "", " & ", pl, " & ",
                cell(m, p, "gauss", "indicator"), " & ", cell(m, p, "gauss", "minp"), " & ",
                cell(m, p, "exact", "indicator"), " & ", cell(m, p, "exact", "minp"), " \\\\")
        end
        i < length(models) && println(io, "\\addlinespace[2pt]")
    end
    println(io, "\\bottomrule\n\\end{tabular}")
    println(io, "\\par\\smallskip\\begin{minipage}{\\linewidth}\\footnotesize")
    println(io, "Dashes denote statistics that are identical for the primary and every secondary process up to rounding: the two " *
                "level-specific processes of the maximal model, whose weight vectors lie in \$\\operatorname{col}(\\bm Z)\$ and are " *
                "annihilated by \$\\bm P\$, and every exact-conditional \$F\$ test, because the \$F\$ weights are constant on the eight " *
                "factor cells and lie in \$\\operatorname{col}(\\bm X)\\subseteq\\operatorname{col}[\\bm X,\\bm Z]\$, so that " *
                "\$\\bm R\\bm s(t)=\\bm 0\$ and only the common offset \$\\bm c_F\$ remains: conditionally on \$\\mathcal H\$ the " *
                "\$F\$ process carries no information in this design, whereas the Gaussian calibration treats the whitened group-effect " *
                "component (\$\\operatorname{tr}\\bm\\Delta_F=\\operatorname{rank}\\bm Z\$) as random.")
    println(io, "\\end{minipage}\n\\end{table}")
    write_table("kb07-exact.tex", String(take!(io)))
end

# the REML table (format of tables/kb07-main.tex)
let io = IOBuffer()
    cell(tab, m, p, w) = begin
        r = filter(x -> x.model == m && x.process == p && x.weights == w && x.calibration == "gauss" && x.whitener != "F_sym", tab)
        nrow(r) == 1 || return "--"
        r.degenerate[1] ? "\\textemdash" : fmt3(r.KS[1]) * "/" * fmt3(r.CvM[1])
    end
    println(io, "\\begin{table}[htbp]\n\\centering\n\\footnotesize\n\\setlength{\\tabcolsep}{3pt}")
    println(io, "\\caption{Goodness-of-fit \$p\$-values for \\texttt{kb07} with REML fits (Kolmogorov--Smirnov/Cram\\'er--von Mises, \$B=$(n_p - 1)\$, " *
                "the same secondary draws as the ML analysis). I denotes indicator weights and D the data-driven scale (minimum-\$p\$ rule).}")
    println(io, "\\label{tab:kb07-reml}")
    println(io, "\\begin{tabular}{@{}llcccc@{}}\n\\toprule")
    println(io, "Model & Weights & \$F\$ & \$O\$ & \$O_{\\mathrm{subj}}\$ & \$O_{\\mathrm{item}}\$ \\\\\n\\midrule")
    for (i, m) in enumerate(models)
        for (j, w) in enumerate(["indicator", "minp"])
            cells = [cell(pvals_reml, m, p, w) for p in procs]
            println(io, j == 1 ? cap(m) : "", " & ", w == "indicator" ? "I" : "D", " & ", join(cells, " & "), " \\\\")
        end
        i < length(models) && println(io, "\\addlinespace[2pt]")
    end
    println(io, "\\bottomrule\n\\end{tabular}")
    println(io, "\\par\\smallskip\\begin{minipage}{\\linewidth}\\footnotesize")
    println(io, "Dashes denote identically zero level-specific processes, as in the ML table.")
    println(io, "\\end{minipage}\n\\end{table}")
    write_table("kb07-reml.tex", String(take!(io)))
end

## ---------------------------------------------------------------- terminal summary

println("\n== diagnostics")
show(select(dsum, :model, :rank_Z, :rank_XZ, :r, :d, :a_n_indicator, :a_n_all_scales, :kappa_n_indicator, :kappa_n_all_scales, :tr_Delta_O, :norm_c_O); allrows=true, allcols=true, truncate=0)
println()
show(select(dsum, :model, :v_KS_F, :v_CvM_F, :v_KS_O, :v_CvM_O, :v_KS_O_subj, :v_CvM_O_subj, :v_KS_O_item, :v_CvM_O_item, :max_Zsubj_x, :max_Zitem_x); allrows=true, allcols=true, truncate=0)
println("\n== Gaussian vs exact conditional (indicator and min-p), ML, dense tie-exact")
show(filter(r -> r.weights in ("indicator", "minp") && r.whitener != "F_sym", pvals); allrows=true, allcols=true, truncate=0)
println("\n== ML vs REML (indicator and min-p), dense tie-exact")
show(select(filter(r -> r.weights in ("indicator", "minp"), side), :model, :process, :weights, :KS_ML, :CvM_ML, :KS_REML, :CvM_REML, :degenerate_ML, :singular_REML); allrows=true, allcols=true, truncate=0)
println()

"Compare the dense ML p-values with a stored application export (columns process, weights, KS, CvM, model)."
function compare_export(file, what)
    isfile(file) || return
    old = CSV.read(file, DataFrame)
    mine = select(filter(r -> r.calibration == "gauss" && r.whitener != "F_sym" && !r.degenerate, pvals), :model, :process, :weights, :KS, :CvM)
    cmp = innerjoin(mine, select(old, :model, :process, :weights, :KS => :KS_old, :CvM => :CvM_old); on=[:model, :process, :weights])
    @printf("\ndense ML p-values vs %s (%s): %d nondegenerate cells, max |ΔKS| = %.4f, max |ΔCvM| = %.4f\n",
        file, what, nrow(cmp), maximum(abs.(cmp.KS .- cmp.KS_old)), maximum(abs.(cmp.CvM .- cmp.CvM_old)))
    changed = filter(r -> abs(r.KS - r.KS_old) > 1e-9 || abs(r.CvM - r.CvM_old) > 1e-9, cmp)
    nrow(changed) > 0 && (show(changed; allrows=true, allcols=true, truncate=0); println())
end
compare_export(datadir("exp_pro", "application", "kb07.csv"), "the stored export of 2026-10-04, before the tie correction")
compare_export(joinpath(dirname(projectdir()), "paper1_B", "numerical", "data", "exp_pro", "application", "kb07.csv"),
    "the revalidated export of the paper (read only)")
pk = select(ml, :model, :process, :weights, :KS => :KS_package, :CvM => :CvM_package)
mine = select(filter(r -> r.calibration == "gauss" && r.whitener != "F_sym" && !r.degenerate, pvals), :model, :process, :weights, :KS, :CvM)
cmp = innerjoin(mine, pk; on=[:model, :process, :weights])
@printf("\ndense ML p-values vs this vendored package (split floating-point ties): %d nondegenerate cells, %d differ, max |ΔKS| = %.4f, max |ΔCvM| = %.4f\n",
    nrow(cmp), count((abs.(cmp.KS .- cmp.KS_package) .> 1e-9) .| (abs.(cmp.CvM .- cmp.CvM_package) .> 1e-9)),
    maximum(abs.(cmp.KS .- cmp.KS_package)), maximum(abs.(cmp.CvM .- cmp.CvM_package)))
