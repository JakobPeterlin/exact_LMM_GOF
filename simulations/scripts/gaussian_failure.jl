# Where the Gaussian construction fails and the exact test does not (restructured paper, Section 6):
# the O test with R marks, Gaussian secondary processes (G) against the exact draws (E), in two
# constructed null cases with ML fits.
#   (a) many fixed effects at small n: n = 100 observations in 20 subjects of 5 with a random
#       intercept, p = 20 fixed columns (intercept and 19 standard normal covariates), so that
#       the ML error variance divides by n and d ≈ (n/(n − p))^{1/2} ≈ 1.12;
#   (b) small residual dimension: n = 150 observations in 50 subjects of 3 with random intercept and
#       slope on x, fixed columns 1 and x, so that rank[X, Z] = 100 and r = 50.
# 2000 replicates per case, B = 999, the six scales and the minimum-p rule; sizes at α = 0.05.
#
#   GOFLMM_PROJECTION=P1 julia +1.12 --project=. scripts/gaussian_failure.jl [reps=2000] [n_p=1000]
#
# Writes data/exp_pro/gaussian_failure/rates.csv and tables/gaussian_failure/gaussian-failure.tex
# (and a copy in ../paper/tables/).
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Random, Statistics, LinearAlgebra, SparseArrays, Printf
using GOFLMMSimulations: SCALES, weights_label
include(scriptsdir("exact_lib.jl"))              # xi0_rows, sparse_Z, process_statistics, mc_pvalue, minp_rule

PROJECTION[] == :P1 || error("run with GOFLMM_PROJECTION=P1")
kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
const REPS = parse(Int, get(kv, :reps, "2000"))
const NP = parse(Int, get(kv, :n_p, "1000"))
const OUT = datadir("exp_pro", "gaussian_failure")
const TAB = projectdir("tables", "gaussian_failure")
mkpath(OUT); mkpath(TAB)
fin = [k for k in eachindex(SCALES) if isfinite(SCALES[k])]
labels_w = [weights_label(λ, true) for λ in SCALES]

const CASES = Dict(
    :manyfixed => (label="many fixed effects", n=100, groups=20, p=20, slope=false),
    :smallr => (label="small residual dimension", n=150, groups=50, p=2, slope=true),
)

"One data set of a case: fixed columns, a subject random intercept (and slope on the first covariate), Gaussian errors; unit variances."
function draw_case(c, rng)
    n, m = c.n, c.groups
    subj = repeat(1:m; inner=n ÷ m)
    X = randn(rng, n, c.p - 1)
    b0 = randn(rng, m)
    y = 1.0 .+ X * ones(c.p - 1) .+ b0[subj] .+ randn(rng, n)
    if c.slope
        b1 = 0.75 .* randn(rng, m)
        y .+= b1[subj] .* X[:, 1]
    end
    df = DataFrame(y=y, subj=string.(subj))
    for j in 1:(c.p - 1)
        df[!, Symbol("x$j")] = X[:, j]
    end
    return df
end

function case_formula(c)
    xs = [Symbol("x$j") for j in 1:(c.p - 1)]
    fixed = isempty(xs) ? :(1) : Expr(:call, :+, 1, xs...)
    re = c.slope ? :((1 + x1 | subj)) : :((1 | subj))
    return eval(:(@formula(y ~ $fixed + $re)))
end

rows = DataFrame(case=String[], rep=Int[], process=String[], statistic=String[], weights=String[], p_G=Float64[], p_E=Float64[], d=Float64[], r=Int[], singular=Bool[])
for (key, c) in CASES
    f = case_formula(c)
    ws = nothing
    t0 = time()
    for rep in 1:REPS
        rng = MersenneTwister(20261016 + 1000 * rep + (key == :manyfixed ? 1 : 2))
        df = draw_case(c, rng)
        fm = fit(MixedModel, f, df; REML=false, progress=false)
        Random.seed!(20261016 + 1000 * rep + (key == :manyfixed ? 3 : 4))   # the secondary draws of this replicate: the default RNG seeded per replicate (a stream distinct from the data's), reproducible across runs and thread counts
        g = ws === nothing ? gof(GOFLMM.LMM_P1(fm), NP, SCALES; relative=true, processes=false) : gof(ws, GOFLMM.LMM_P1(fm), SCALES; relative=true)
        ws = g
        lmm = g.lmm
        N = Int(lmm.N); σ = lmm.σ
        r = N - rank(qr([sparse(lmm.X) sparse_Z(lmm)]))
        Ξ0 = xi0_rows(g)
        RΞ = GOFLMM.project_O(Ξ0, lmm)
        Ry = vec(GOFLMM.project_O(Matrix(lmm.y'), lmm))
        d = norm(Ry) / (σ * sqrt(r))
        E = (d * sqrt(r)) .* RΞ ./ sqrt.(sum(abs2, RΞ; dims=2))
        E[1, :] = Ry ./ σ
        ks, cv = process_statistics(E, g.procsO)                      # the O process (one level: O = O_1)
        for (k, w) in enumerate(labels_w), (s, (T, st)) in enumerate(((ks[k], "KS"), (cv[k], "CvM")))
            push!(rows, (c.label, rep, "O", st, w, g.p_vals[s, 2, k], mc_pvalue(T), d, r, issingular(fm)))
        end
        for (s, (Ts, st)) in enumerate(((ks, "KS"), (cv, "CvM")))
            push!(rows, (c.label, rep, "O", st, "minp", g.p_minp[s, 2], minp_rule([Ts[k] for k in fin])[1], d, r, issingular(fm)))
        end
        rep % 500 == 0 && @printf("%s: %d replicates, %.0f s\n", c.label, rep, time() - t0)
    end
end
CSV.write(joinpath(OUT, "pvalues.csv"), rows)
rates = combine(groupby(rows, [:case, :statistic, :weights]), nrow => :reps,
    :p_G => (p -> mean(p .<= 0.05)) => :size_G, :p_E => (p -> mean(p .<= 0.05)) => :size_E,
    :d => mean => :mean_d, :d => (x -> quantile(x, 0.05)) => :q05_d, :d => (x -> quantile(x, 0.95)) => :q95_d,
    :r => first => :r, :singular => mean => :singular)
CSV.write(joinpath(OUT, "rates.csv"), rates)
show(filter(r -> r.weights in ("indicator", "minp"), rates); allrows=true, allcols=true, truncate=0); println()

# the table: both cases, CvM and KS, indicator weights and the min-p rule
f3(x) = @sprintf("%.3f", x)
io = IOBuffer()
println(io, "\\begin{table}[tb]\n\\centering\n\\footnotesize")
println(io, "\\caption{Two constructed null cases in which the Gaussian construction (G) of the \$O\$ test with \$R\$ marks fails and the exact test (E) does not: sizes at \$\\alpha=0.05\$ over $REPS replicates (ML fits, \$B=$(NP - 1)\$, indicator weights I and the data-driven scale D), with the mean and the 5\\% and 95\\% quantiles of the radial factor \$d=\\|\\bm R\\bm y\\|/(\\widehat\\sigma\\sqrt r)\$ and the share of singular fits. Many fixed effects: \$n=100\$ in 20 subjects of 5 with a random intercept and \$p=20\$; small residual dimension: \$n=150\$ in 50 subjects of 3 with random intercept and slope, \$p=2\$, \$r=50\$. Monte Carlo standard error at the nominal level $(f3(sqrt(0.05 * 0.95 / REPS))).}")
println(io, "\\label{tab:gaussian-failure}\n\\setlength{\\tabcolsep}{3.5pt}")
println(io, "\\begin{tabular}{@{}llcccccccc@{}}\n\\toprule")
println(io, " & & \\multicolumn{2}{c}{KS} & \\multicolumn{2}{c}{CvM} & & & & \\\\")
println(io, "\\cmidrule(lr){3-4}\\cmidrule(lr){5-6}")
println(io, "Case & Weights & G & E & G & E & \$r\$ & \$\\bar d\$ (5\\%, 95\\% quantiles) & sing. \\\\\n\\midrule")
for (i, c) in enumerate((CASES[:manyfixed], CASES[:smallr]))
    for (j, w) in enumerate(("indicator", "minp"))
        cells = String[]
        for st in ("KS", "CvM")
            r = filter(x -> x.case == c.label && x.statistic == st && x.weights == w, rates)[1, :]
            push!(cells, f3(r.size_G)); push!(cells, f3(r.size_E))
        end
        r = filter(x -> x.case == c.label && x.statistic == "CvM" && x.weights == w, rates)[1, :]
        println(io, j == 1 ? uppercasefirst(c.label) : "", " & ", w == "indicator" ? "I" : "D", " & ", join(cells, " & "), " & ",
            j == 1 ? string(r.r) : "", " & ", j == 1 ? @sprintf("%.3f (%.3f, %.3f)", r.mean_d, r.q05_d, r.q95_d) : "", " & ", j == 1 ? @sprintf("%.2f", r.singular) : "", " \\\\")
    end
    i == 1 && println(io, "\\addlinespace[2pt]")
end
println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
tex = String(take!(io))
write(joinpath(TAB, "gaussian-failure.tex"), tex)
paper_tables = joinpath(dirname(projectdir()), "tables")
isdir(paper_tables) && write(joinpath(paper_tables, "gaussian-failure.tex"), tex)
println("wrote ", joinpath(TAB, "gaussian-failure.tex"), isdir(paper_tables) ? " (+ copy in paper/tables)" : "")
