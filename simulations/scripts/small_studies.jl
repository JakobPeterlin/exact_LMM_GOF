# The two small studies of the paper's application section: Prater's gasoline yields (MASS::petrol,
# read through RDatasets.jl) and Box's rat growth data (data/external/box1950-rats.csv).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 --project=. scripts/small_studies.jl [n_p=100000] [loo_n_p=10000] [copy=1] [run=1]
#
# run=0 rewrites the tables from the stored summaries without recomputing.
#
# For every model and fit (ML, REML), with R the projection off [X, Z], r = n − rank[X, Z],
# d = ‖Ry‖/(σ̂√r) and one set of n_p − 1 Gaussian vectors ξ_b (the package's, seed SEED):
#   rotations     O, O_∅ and F_E (marks c_F + z_b), and the joint minimum-p test over F_E and O
#                 and the five finite scales (with one grouping factor O_1 = O);
#   Gaussian draws at the residual scale and at the scale σ̂: O and O_∅, the calibrations of
#                 scripts/small_r_lib.jl (the second is the package's own p-value, checked for O).
# Also the likelihood-ratio and added-term checks quoted in the paper, the leave-one-out analysis of the
# gasoline data and the paths of the figure (scripts/small_studies_figure.jl draws it).
#
# Writes data/exp_pro/small_studies/{models,pvalues,checks,loo,paths}.csv and
# tables/small_studies/small-studies{,-si}.tex, copied to ../tables unless copy=0.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, RDatasets, DataFrames, CSV, Random, Statistics, LinearAlgebra, SparseArrays, Printf
using GOFLMMSimulations: weights_label, SCALES, projection_model
include(scriptsdir("exact_lib.jl"))              # xi0_rows, sparse_Z, process_statistics, mc_pvalue, minp_rule

PROJECTION[] == :P1 || error("run with GOFLMM_PROJECTION=P1 (the projected marks)")
kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
const NP = parse(Int, get(kv, :n_p, "100000"))
const LOO_NP = parse(Int, get(kv, :loo_n_p, "10000"))
const COPY = get(kv, :copy, "1") == "1"
const RUN = get(kv, :run, "1") == "1"
const SEED = 20261127
const SHOWN = 40                                    # secondary paths kept for the figure
const OUT = datadir("exp_pro", "small_studies")
const TAB = joinpath(projectdir(), "tables", "small_studies")
const PAPER = normpath(joinpath(dirname(projectdir()), "tables"))
mkpath(OUT); mkpath(TAB)

const FIN = [k for k in eachindex(SCALES) if isfinite(SCALES[k])]
const WLAB = [[weights_label(λ, true) for λ in SCALES]; "minp"]

## ---------------------------------------------------------------- data

"Prater's data as in Venables and Ripley (2002, Section 10.1): the four covariates centred."
function gasoline()
    d = DataFrame(dataset("MASS", "petrol"))
    df = DataFrame(crude=string.(d.No), SG=Float64.(d.SG), VP=Float64.(d.VP), V10=Float64.(d.V10), EP=Float64.(d.EP), Y=Float64.(d.Y))
    for c in (:SG, :VP, :V10, :EP)
        df[!, c] .-= mean(df[!, c])
    end
    df.EP2 = df.EP .^ 2
    df.sqrtY = sqrt.(df.Y)
    return df
end

"Box's rat weights (27 rats, weeks 0 to 4) with the centred squared week."
function rats()
    df = CSV.read(datadir("external", "box1950-rats.csv"), DataFrame)
    df.rat = "r" .* string.(df.rat)
    df.week = Float64.(df.week); df.weight = Float64.(df.weight)
    df.week2 = (df.week .- 2) .^ 2
    return df
end

## ---------------------------------------------------------------- the calibrations of one fit

"p-values of the scale columns and of the minimum-p rule for the statistics `Ts` (one vector per scale, the observed first) after multiplying row b by `s[b]`."
function scaled_pvalues(Ts, s)
    scaled = [T .* s for T in Ts]
    return [[mc_pvalue(T) for T in scaled]; minp_rule([scaled[k] for k in FIN])[1]], scaled
end

"""
    calibrations(f, df; REML, n_p, seed, paths) -> (; n, r, d, sigma, singular, max_dev, P, paths)

`P` has one row per process (O, O_0, F, joint), calibration (exact, residual, sigma), statistic and
weights.  `paths` (if requested) holds the primary path of O with indicator weights and the first
`SHOWN` rotations.
"""
function calibrations(f, df; REML=false, n_p=NP, seed=SEED, paths=false)
    fm = fit(MixedModel, f, df; REML, progress=false)
    lmm0 = projection_model(fm; projection=:P1, whitening=:symmetric)
    Random.seed!(seed)
    g = gof(lmm0, n_p, SCALES; relative=true, processes=false)
    lmm = g.lmm
    N = Int(lmm.N); σ = lmm.σ; y = lmm.y
    X = Matrix(lmm.X)
    Fq = qr(hcat(X, Matrix(sparse_Z(lmm))), ColumnNorm())
    dR = abs.(diag(Fq.R)); k = count(dR .> dR[1] * 1e-9)
    U = Matrix(Fq.Q)[:, 1:k]; r = N - k
    Ry = y - U * (U' * y)
    E = xi0_rows(g); E .-= (E * U) * U'
    E[1, :] = Ry
    norms = vec(sqrt.(sum(abs2, E; dims=2)))
    d = norms[1] / (σ * sqrt(r))
    sE = 1 ./ norms                                         # rotations
    sRms = ones(n_p); sRms[1] = sqrt(r) / norms[1]          # Gaussian draws, residual scale
    sLik = ones(n_p); sLik[1] = 1 / σ                       # Gaussian draws, scale σ̂
    P = (process=String[], calibration=String[], statistic=String[], weights=String[], p=Float64[])
    add!(proc, cal, st, ps) = for (w, p) in zip(WLAB, ps); push!(P.process, proc); push!(P.calibration, cal); push!(P.statistic, st); push!(P.weights, w); push!(P.p, p); end
    maxdev = 0.0
    exactO = Vector{Vector{Float64}}[]                      # the rotation statistics of O (KS, CvM), by scale
    for (lab, proc) in (("O", g.procsO), ("O_0", g.procsF))
        ks, cv = process_statistics(E, proc)
        for (s, (st, Ts)) in enumerate((("KS", ks), ("CvM", cv))), (cal, sc) in (("exact", sE), ("residual", sRms), ("sigma", sLik))
            ps, scaled = scaled_pvalues(Ts, sc)
            add!(lab, cal, st, ps)
            lab == "O" && cal == "exact" && push!(exactO, scaled)
            if lab == "O" && cal == "sigma"                 # the package's Gaussian p-values of O
                maxdev = max(maxdev, maximum(abs(ps[kk] - g.p_vals[s, 2, kk]) for kk in eachindex(SCALES)), abs(ps[end] - g.p_minp[s, 2]))
            end
        end
    end
    # F_E: the whitened marks with the fitted offset c_F added to every rotation
    S = (norms[1] / σ) .* E ./ norms
    eF = vec(GOFLMM.whiten(Matrix((y - X * lmm.β)'), lmm)) ./ σ
    cF = eF - Ry ./ σ
    EF = S .+ cF'; EF[1, :] = eF
    ksF, cvF = process_statistics(EF, g.procsF)
    for (s, (st, Ts)) in enumerate((("KS", ksF), ("CvM", cvF)))
        add!("F", "exact", st, [[mc_pvalue(T) for T in Ts]; minp_rule([Ts[kk] for kk in FIN])[1]])
        cols = [[Ts[kk] for kk in FIN]; [exactO[s][kk] for kk in FIN]]
        pj = minp_rule(cols)[1]
        add!("joint", "exact", st, [fill(NaN, length(SCALES)); pj])
    end
    pth = nothing
    if paths
        pr = g.procsO
        ends = pr.smoothers[1].S.ends
        W = Matrix((cumsum(S[1:SHOWN+1, pr.perm]; dims=2)[:, ends] ./ sqrt(N))')
        ksW = process_statistics(S[1:SHOWN+1, :], pr)[1][1]          # KS with indicator weights of the same rows
        maximum(abs.(ksW .- vec(maximum(abs, W; dims=1)))) < 1e-10 || error("the paths do not reproduce the KS statistics")
        pth = (; t=pr.y[ends], W)
    end
    return (; n=N, r, d, sigma=σ, singular=issingular(fm), max_dev=maxdev, P=DataFrame(P), paths=pth, fm)
end

## ---------------------------------------------------------------- the models

gas = gasoline(); rat = rats()
GROUPS = ["control", "thiouracil", "thyroxin"]
sub(g) = filter(:treatment => ==(g), rat)

MODELS = NamedTuple[]
model!(study, key, label, f, df; figure=false) = push!(MODELS, (; study, key, label, f, df, figure))
model!("gasoline", "four", "Four covariates", @formula(Y ~ 1 + SG + VP + V10 + EP + (1 | crude)), gas)
model!("gasoline", "final", "ASTM 10\\% point, end point", @formula(Y ~ 1 + V10 + EP + (1 | crude)), gas; figure=true)
model!("gasoline", "slope", "\\quad with end-point slopes", @formula(Y ~ 1 + V10 + EP + (1 + EP | crude)), gas)
model!("gasoline", "quad", "\\quad with quadratic end point", @formula(Y ~ 1 + V10 + EP + EP2 + (1 | crude)), gas)
model!("gasoline", "sqrt", "\\quad square root of the yield", @formula(sqrtY ~ 1 + V10 + EP + (1 | crude)), gas; figure=true)
model!("gasoline", "sqrt-four", "Four covariates, square root", @formula(sqrtY ~ 1 + SG + VP + V10 + EP + (1 | crude)), gas)
for g in GROUPS
    model!("rats", "linear-$g", "Linear, $g", @formula(weight ~ 1 + week + (1 + week | rat)), sub(g); figure=g == "thyroxin")
end
for g in GROUPS
    model!("rats", "quadratic-$g", "Quadratic, $g", @formula(weight ~ 1 + week + week2 + (1 + week | rat)), sub(g); figure=g == "thyroxin")
end
model!("rats", "linear-all", "Linear, all rats", @formula(weight ~ 1 + week * treatment + (1 + week | rat)), rat)
model!("rats", "quadratic-all", "Quadratic, all rats", @formula(weight ~ 1 + (week + week2) * treatment + (1 + week | rat)), rat)

if RUN
models = DataFrame(study=String[], key=String[], label=String[], fit=String[], n=Int[], r=Int[], d=Float64[], sigma=Float64[], singular=Bool[], max_dev=Float64[])
pvalues = DataFrame(); pathrows = DataFrame[]
for m in MODELS, reml in (false, true)
    fitname = reml ? "REML" : "ML"
    c = calibrations(m.f, m.df; REML=reml, paths=m.figure && !reml)
    push!(models, (m.study, m.key, m.label, fitname, c.n, c.r, c.d, c.sigma, c.singular, c.max_dev))
    P = c.P; P.study .= m.study; P.key .= m.key; P.fit .= fitname
    append!(pvalues, P)
    if c.paths !== nothing
        for b in 0:SHOWN
            push!(pathrows, DataFrame(key=m.key, draw=b, threshold=c.paths.t, process=c.paths.W[:, b+1]))
        end
    end
    q(proc, cal) = only(filter(x -> x.process == proc && x.calibration == cal && x.statistic == "CvM" && x.weights == "minp", P)).p
    @printf("%-9s %-22s %-4s n=%3d r=%3d d=%.3f%s | joint %.4f  F_E %.4f | O %.4f %.4f %.4f | O_0 %.4f %.4f %.4f\n", m.study, m.key, fitname, c.n, c.r, c.d,
        c.singular ? " sing" : "", q("joint", "exact"), q("F", "exact"), q("O", "exact"), q("O", "residual"), q("O", "sigma"), q("O_0", "exact"), q("O_0", "residual"), q("O_0", "sigma"))
end
maximum(models.max_dev) < 1e-12 || error("the σ̂-scale p-values of O do not reproduce the package's")
select!(pvalues, :study, :key, :fit, :process, :calibration, :statistic, :weights, :p)
CSV.write(joinpath(OUT, "models.csv"), models)
CSV.write(joinpath(OUT, "pvalues.csv"), pvalues)
CSV.write(joinpath(OUT, "paths.csv"), reduce(vcat, pathrows))

## ---------------------------------------------------------------- likelihood checks

checks = DataFrame(study=String[], check=String[], statistic=Float64[], p=Float64[])
mlfit(f, df) = fit(MixedModel, f, df; REML=false, progress=false)
lrt(m0, m1) = (l = MixedModels.likelihoodratiotest(m0, m1); (2 * (loglikelihood(m1) - loglikelihood(m0)), l.pvalues[end]))
for (key, f0, fs, fq) in (("final", @formula(Y ~ 1 + V10 + EP + (1 | crude)), @formula(Y ~ 1 + V10 + EP + (1 + EP | crude)), @formula(Y ~ 1 + V10 + EP + EP2 + (1 | crude))),
                          ("four", @formula(Y ~ 1 + SG + VP + V10 + EP + (1 | crude)), @formula(Y ~ 1 + SG + VP + V10 + EP + (1 + EP | crude)), @formula(Y ~ 1 + SG + VP + V10 + EP + EP2 + (1 | crude))))
    m0 = mlfit(f0, gas)
    push!(checks, ("gasoline", "$key: LRT, random end-point slope", lrt(m0, mlfit(fs, gas))...))
    mq = mlfit(fq, gas)
    push!(checks, ("gasoline", "$key: LRT, quadratic end-point term", lrt(m0, mq)...))
    ct = coeftable(mq); iq = findfirst(==("EP2"), ct.rownms)
    push!(checks, ("gasoline", "$key: Wald z, quadratic end-point term", ct.cols[ct.teststatcol][iq], ct.cols[ct.pvalcol][iq]))
    g2 = copy(gas); g2.fit2 = (fitted(m0) .- mean(fitted(m0))) .^ 2
    ft = key == "final" ? @formula(Y ~ 1 + V10 + EP + fit2 + (1 | crude)) : @formula(Y ~ 1 + SG + VP + V10 + EP + fit2 + (1 | crude))
    push!(checks, ("gasoline", "$key: LRT, squared fitted value", lrt(m0, mlfit(ft, g2))...))
    push!(checks, ("gasoline", "$key: smallest fitted value", minimum(fitted(m0)), NaN))
end
for g in GROUPS
    m0 = mlfit(@formula(weight ~ 1 + week + (1 + week | rat)), sub(g)); m1 = mlfit(@formula(weight ~ 1 + week + week2 + (1 + week | rat)), sub(g))
    push!(checks, ("rats", "$g: LRT, quadratic term", lrt(m0, m1)...))
end
CSV.write(joinpath(OUT, "checks.csv"), checks)
show(checks; allrows=true, allcols=true, truncate=0); println()

## ---------------------------------------------------------------- leave one observation out (gasoline)

loo = DataFrame(model=String[], left_out=Int[], r=Int[], joint=Float64[], O_exact=Float64[], O_residual=Float64[], O_sigma=Float64[])
for (key, f) in (("final", @formula(Y ~ 1 + V10 + EP + (1 | crude))), ("four", @formula(Y ~ 1 + SG + VP + V10 + EP + (1 | crude)))), i in 1:nrow(gas)
    c = calibrations(f, gas[setdiff(1:nrow(gas), i), :]; n_p=LOO_NP)
    q(proc, cal) = only(filter(x -> x.process == proc && x.calibration == cal && x.statistic == "CvM" && x.weights == "minp", c.P)).p
    push!(loo, (key, i, c.r, q("joint", "exact"), q("O", "exact"), q("O", "residual"), q("O", "sigma")))
end
CSV.write(joinpath(OUT, "loo.csv"), loo)
for key in ("final", "four")
    l = filter(:model => ==(key), loo)
    @printf("leave-one-out, %-5s (B = %d): O rotations %.4f to %.4f, residual scale %.4f to %.4f, σ̂ scale %.4f to %.4f; joint %.4f to %.4f; rotations ≤ 0.05 < residual scale in %d of %d\n",
        key, LOO_NP - 1, extrema(l.O_exact)..., extrema(l.O_residual)..., extrema(l.O_sigma)..., extrema(l.joint)..., count((l.O_exact .<= 0.05) .& (l.O_residual .> 0.05)), nrow(l))
end
else
    models = CSV.read(joinpath(OUT, "models.csv"), DataFrame)
    pvalues = CSV.read(joinpath(OUT, "pvalues.csv"), DataFrame)
    models.label = [only(m.label for m in MODELS if m.key == k) for k in models.key]
    CSV.write(joinpath(OUT, "models.csv"), models)
end

## ---------------------------------------------------------------- tables

fmt(p) = p < 0.0005 ? @sprintf("%.4f", p) : @sprintf("%.3f", p)
pval(key, fitname, proc, cal, st; w="minp") = only(filter(x -> x.key == key && x.fit == fitname && x.process == proc && x.calibration == cal && x.statistic == st && x.weights == w, pvalues)).p
mrow(key, fitname) = only(filter(x -> x.key == key && x.fit == fitname, models))
const B_TEX = replace(string(NP - 1), r"(\d)(?=(\d{3})+$)" => s"\1\\,")

MAIN = ["gasoline" => ["final" => "Yield", "slope" => "Yield, end-point slopes", "sqrt" => "Square root of the yield"],
        "rats" => [["linear-$g" => "Linear, $g" for g in GROUPS]; ["quadratic-$g" => "Quadratic, $g" for g in GROUPS]]]
STUDY_TEX = Dict("gasoline" => "Gasoline yield", "rats" => "Rat growth")

function main_table()
    io = IOBuffer()
    println(io, "% written by simulations/scripts/small_studies.jl")
    println(io, "\\begin{table}[tb]\n\\centering")
    println(io, "\\caption{The two small studies: CvM \$p\$-values with the minimum-\$p\$ rule over the five scales, ML fits and \$B=$(B_TEX)\$ Gaussian vectors, the same for every entry of a row. Joint is the test of Corollary~\\ref{cor:joint-main} over \$F_E\$ and \$O\$. The last two columns calibrate \$O\$ by Gaussian draws, with the marks divided by the residual standard deviation or by \$\\widehat\\sigma\$. The gasoline models have the fixed part of \\citet[Section~10.1]{Venables2002} and a random intercept for each crude; the rat models have a random intercept and slope for each animal and are fitted to each treatment group separately. KS, \$O_\\varnothing\$, REML fits and further models are in Section~\\ref{S-sec:si-small-studies}.}")
    println(io, "\\label{tab:small-studies}\n\\footnotesize\n\\setlength{\\tabcolsep}{4pt}")
    println(io, "\\begin{tabular}{@{}lrrrccccc@{}}\n\\toprule")
    println(io, " & & & & \\multicolumn{3}{c}{Rotations} & \\multicolumn{2}{c}{Gaussian draws, \$O\$} \\\\\n\\cmidrule(lr){5-7}\\cmidrule(l){8-9}")
    println(io, "Model & \$n\$ & \$r\$ & \$d\$ & Joint & \$F_E\$ & \$O\$ & Residual scale & Scale \$\\widehat\\sigma\$ \\\\\n\\midrule")
    for (study, rows) in MAIN
        println(io, "\\multicolumn{9}{@{}l}{\\emph{$(STUDY_TEX[study])}} \\\\")
        for (key, lab) in rows
            m = mrow(key, "ML")
            println(io, "\\quad $lab & $(m.n) & $(m.r) & $(@sprintf("%.3f", m.d)) & ", join([fmt(pval(key, "ML", "joint", "exact", "CvM")), fmt(pval(key, "ML", "F", "exact", "CvM")),
                fmt(pval(key, "ML", "O", "exact", "CvM")), fmt(pval(key, "ML", "O", "residual", "CvM")), fmt(pval(key, "ML", "O", "sigma", "CvM"))], " & "), " \\\\")
        end
    end
    println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
    return String(take!(io))
end

function si_table()
    io = IOBuffer()
    println(io, "% written by simulations/scripts/small_studies.jl")
    println(io, "\\begin{table}[tbp]\n\\centering")
    println(io, "\\caption{The two small studies, all models: KS/CvM \$p\$-values with the minimum-\$p\$ rule over the five scales, \$B=$(B_TEX)\$ Gaussian vectors per fit. E: rotations; \$G_{\\rm r}\$: Gaussian draws with the marks divided by the residual standard deviation; \$G_{\\widehat\\sigma}\$: Gaussian draws with the marks divided by \$\\widehat\\sigma\$ (Section~\\ref{sec:si-small-r}). Joint, over \$F_E\$ and \$O\$, and \$F_E\$ use rotations. The gasoline models have crude intercepts and the rat models a random intercept and slope for each animal. A dagger marks a singular fit.}")
    println(io, "\\label{tab:small-studies-si}\n\\scriptsize\n\\setlength{\\tabcolsep}{2.5pt}")
    println(io, "\\resizebox{\\textwidth}{!}{\\begin{tabular}{@{}llrrcccccccc@{}}\n\\toprule")
    println(io, " & & & & & & \\multicolumn{3}{c}{\$O\$} & \\multicolumn{3}{c}{\$O_\\varnothing\$} \\\\\n\\cmidrule(lr){7-9}\\cmidrule(l){10-12}")
    println(io, "Model & Fit & \$r\$ & \$d\$ & Joint & \$F_E\$ & E & \$G_{\\rm r}\$ & \$G_{\\widehat\\sigma}\$ & E & \$G_{\\rm r}\$ & \$G_{\\widehat\\sigma}\$ \\\\\n\\midrule")
    two(key, fitname, proc, cal) = fmt(pval(key, fitname, proc, cal, "KS")) * "/" * fmt(pval(key, fitname, proc, cal, "CvM"))
    for study in ("gasoline", "rats")
        println(io, "\\multicolumn{12}{@{}l}{\\emph{$(STUDY_TEX[study])}} \\\\")
        for m in MODELS
            m.study == study || continue
            for fitname in ("ML", "REML")
                a = mrow(m.key, fitname)
                println(io, fitname == "ML" ? m.label : "", " & $fitname$(a.singular ? "\$^\\dagger\$" : "") & $(a.r) & $(@sprintf("%.3f", a.d)) & ",
                    join([two(m.key, fitname, "joint", "exact"), two(m.key, fitname, "F", "exact"), two(m.key, fitname, "O", "exact"), two(m.key, fitname, "O", "residual"), two(m.key, fitname, "O", "sigma"),
                          two(m.key, fitname, "O_0", "exact"), two(m.key, fitname, "O_0", "residual"), two(m.key, fitname, "O_0", "sigma")], " & "), " \\\\")
            end
        end
    end
    println(io, "\\bottomrule\n\\end{tabular}}\n\\end{table}")
    return String(take!(io))
end

for (name, tex) in (("small-studies.tex", main_table()), ("small-studies-si.tex", si_table()))
    write(joinpath(TAB, name), tex)
    COPY && write(joinpath(PAPER, name), tex)
    println("wrote ", joinpath(TAB, name), COPY ? " and the paper's copy" : "")
end
