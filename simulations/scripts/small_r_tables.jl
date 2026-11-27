# Tables of the study along the residual dimension (scripts/small_r.jl), from
# data/exp_pro/<root>/{rates,cells}.csv:
#   tables/small_r/small-r-null.tex    supplement: null rejection rates of the three calibrations
#   tables/small_r/small-r-power.tex   supplement: rejection rates under the omitted quadratic term
# with copies in ../tables/ (the paper's folder), and every number of this study that the paper and
# the supplement quote, printed with a label.
#   julia +1.12 --project=. scripts/small_r_tables.jl [root=small_r] [copy=1]
using DrWatson
@quickactivate "GOFLMMSimulations"
using CSV, DataFrames, Printf, Statistics

kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
const ROOT = get(kv, :root, "small_r"); const COPY = get(kv, :copy, "1") == "1"
rates = CSV.read(datadir("exp_pro", ROOT, "rates.csv"), DataFrame)
cells = CSV.read(datadir("exp_pro", ROOT, "cells.csv"), DataFrame)
for c in (:case, :hypothesis, :fit, :process, :statistic, :weights, :calibration); rates[!, c] = string.(rates[!, c]); end
for c in (:case, :hypothesis, :fit); cells[!, c] = string.(cells[!, c]); end
const CASES = ["short" => "Short series", "fixed20" => "\$p=20\$", "fixedprop" => "\$p=n/5\$"]
const REPS_TEX(n) = replace(string(n), r"(\d)(?=(\d{3})+$)" => s"\1\\,")
const KEY = Dict((x.case, x.m, x.hypothesis, x.fit, x.process, x.statistic, x.weights, x.calibration) => x for x in eachrow(rates))
const CELL = Dict((x.case, x.m, x.hypothesis, x.fit) => x for x in eachrow(cells))
ms(case) = sort(unique(cells.m[cells.case .== case]))
row(case, m, hyp, fit, proc, cal; stat="CvM", w="minp") = KEY[(case, m, hyp, fit, proc, stat, w, cal)]
rate(args...; level=:rate05, kw...) = row(args...; kw...)[level]
f3(x) = @sprintf("%.3f", x)
pct(x) = @sprintf("%.1f", 100x)

tabdir = projectdir("tables", "small_r"); mkpath(tabdir)
const PAPER = normpath(joinpath(dirname(projectdir()), "tables"))
function out(name, s)
    write(joinpath(tabdir, name), s)
    COPY && isdir(PAPER) && write(joinpath(PAPER, name), s)
    println("wrote ", name)
end
reps = unique(rates.reps); @assert length(reps) == 1
@assert all(cells.failed .== 0) && all(cells.r_const) && maximum(cells.max_dev) == 0

# ------------------------------------------------------------------ 1. null rejection rates
io = IOBuffer()
println(io, "\\begin{table}[htbp]\n\\centering\n\\footnotesize")
println(io, "\\caption{Null rejection rates at \$\\alpha=0.05\$ along the residual dimension \$r\$ (Section~\\ref{sec:si-small-r}; CvM with the minimum-\$p\$ rule, \$B=999\$, ", REPS_TEX(reps[1]),
    " replicates per row). E: rotations; \$G_{\\rm r}\$: Gaussian draws with the marks divided by the residual standard deviation \$\\|\\bm R\\bm y\\|/\\sqrt r\$; \$G_{\\widehat\\sigma}\$: Gaussian draws with the marks divided by \$\\widehat\\sigma\$ of the ML or of the REML fit. Situations: short series with a random slope, twenty fixed effects (\$p=20\$) and fixed effects in proportion (\$p=n/5\$). E and \$G_{\\rm r}\$ are those of the ML fit. \$\\bar d\$ is the mean radial factor and sing.\\ the share of singular fits, both for ML. The Monte Carlo standard error is 0.002 at 0.05 and at most 0.005.}")
println(io, "\\label{tab:small-r-null}\n\\setlength{\\tabcolsep}{3pt}")
println(io, "\\begin{tabular}{@{}lrrrcc cccc cccc@{}}\n\\toprule")
println(io, " & & & & & & \\multicolumn{4}{c}{\$O_\\varnothing\$} & \\multicolumn{4}{c}{\$O\$} \\\\\n\\cmidrule(lr){7-10}\\cmidrule(lr){11-14}")
println(io, " & & & & & & & & \\multicolumn{2}{c}{\$G_{\\widehat\\sigma}\$} & & & \\multicolumn{2}{c}{\$G_{\\widehat\\sigma}\$} \\\\\n\\cmidrule(lr){9-10}\\cmidrule(lr){13-14}")
println(io, "Situation & \$n\$ & \$p\$ & \$r\$ & \$\\bar d\$ & sing. & E & \$G_{\\rm r}\$ & ML & REML & E & \$G_{\\rm r}\$ & ML & REML \\\\\n\\midrule")
for (ci, (case, label)) in enumerate(CASES)
    ci > 1 && println(io, "\\addlinespace[2pt]")
    for (i, m) in enumerate(ms(case))
        c = CELL[(case, m, "H0", "ML")]
        v = [f3(rate(case, m, "H0", fit, proc, cal)) for proc in ("O_0", "O") for (fit, cal) in (("ML", "E"), ("ML", "Grms"), ("ML", "Glik"), ("REML", "Glik"))]
        println(io, i == 1 ? label : "", " & ", c.n, " & ", c.p, " & ", c.r, " & ", f3(c.mean_d), " & ", @sprintf("%.2f", c.singular), " & ", join(v, " & "), " \\\\")
    end
end
println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
out("small-r-null.tex", String(take!(io)))

# ------------------------------------------------------------------ 2. power
io = IOBuffer()
println(io, "\\begin{table}[htbp]\n\\centering\n\\footnotesize")
println(io, "\\caption{Rejection rates at \$\\alpha=0.05\$ under the omitted quadratic term along the residual dimension \$r\$ (Section~\\ref{sec:si-small-r}; CvM with the minimum-\$p\$ rule, ML fits, \$B=999\$, ", REPS_TEX(reps[1]),
    " replicates per row). E: rotations; \$G_{\\rm r}\$: Gaussian draws with the marks divided by the residual standard deviation; E\$-G_{\\rm r}\$ is their difference on the same replicates, with its paired standard error.}")
println(io, "\\label{tab:small-r-power}\n\\setlength{\\tabcolsep}{4pt}")
println(io, "\\begin{tabular}{@{}lrr ccc ccc@{}}\n\\toprule")
println(io, " & & & \\multicolumn{3}{c}{\$O_\\varnothing\$} & \\multicolumn{3}{c}{\$O\$} \\\\\n\\cmidrule(lr){4-6}\\cmidrule(lr){7-9}")
println(io, "Situation & \$n\$ & \$r\$ & E & \$G_{\\rm r}\$ & E\$-G_{\\rm r}\$ (s.e.) & E & \$G_{\\rm r}\$ & E\$-G_{\\rm r}\$ (s.e.) \\\\\n\\midrule")
for (ci, (case, label)) in enumerate(CASES)
    ci > 1 && println(io, "\\addlinespace[2pt]")
    for (i, m) in enumerate(ms(case))
        c = CELL[(case, m, "quad", "ML")]
        v = String[]
        for proc in ("O_0", "O")
            g = row(case, m, "quad", "ML", proc, "Grms")
            push!(v, f3(rate(case, m, "quad", "ML", proc, "E")), f3(g.rate05), f3(-g.diff05) * " (" * f3(g.se_diff05) * ")")
        end
        println(io, i == 1 ? label : "", " & ", c.n, " & ", c.r, " & ", join(v, " & "), " \\\\")
    end
end
println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
out("small-r-power.tex", String(take!(io)))

# ------------------------------------------------------------------ numbers quoted in the paper
sect(t) = println("\n", "="^8, " ", t)
H0 = filter(x -> x.hypothesis == "H0", rates)
sect("rotations under the null hypothesis")
e = filter(x -> x.calibration == "E", H0)
@printf("all %d rates at 0.05 (both fits, processes, statistics, six weights and min-p): %.4f to %.4f\n", nrow(e), minimum(e.rate05), maximum(e.rate05))
for proc in ("O", "O_0")
    x = filter(y -> y.process == proc && y.statistic == "CvM" && y.weights == "minp" && y.fit == "ML", e)
    @printf("  %-3s CvM min-p ML: %.4f to %.4f, mean %.4f over %d cells\n", proc, minimum(x.rate05), maximum(x.rate05), mean(x.rate05), nrow(x))
end
for w in ("indicator", "c=1", "minp"), (lvl, a) in ((:rate01, 0.01), (:rate05, 0.05), (:rate10, 0.10))
    x = filter(y -> y.process == "O" && y.statistic == "CvM" && y.weights == w && y.fit == "ML", e)
    z = (x[!, lvl] .- a) ./ sqrt(a * (1 - a) / reps[1])
    @printf("  O CvM %-9s ML at %.2f: mean %.4f, chi-square against the level %.1f on %d df, largest |z| %.2f\n", w, a, mean(x[!, lvl]), sum(abs2, z), nrow(x), maximum(abs, z))
end
sect("largest difference between the ML and the REML fit (CvM min-p, 0.05)")
for cal in ("E", "Grms"), proc in ("O", "O_0")
    dmax = maximum(abs(rate(case, m, "H0", "ML", proc, cal) - rate(case, m, "H0", "REML", proc, cal)) for (case, _) in CASES for m in ms(case))
    @printf("  %-4s %-3s: %.4f\n", cal, proc, dmax)
end
for proc in ("O", "O_0")
    dmax = maximum(abs(rate(case, m, "H0", "REML", proc, "Glik") - rate(case, m, "H0", "ML", proc, "Grms")) for case in ("fixed20", "fixedprop") for m in ms(case))
    @printf("  REML sigma-hat scale against the residual scale, fixed-effect situations, %-3s: %.4f\n", proc, dmax)
end
sect("null rates in percent, CvM min-p (E, G_r, G_sigma ML, G_sigma REML), singular ML/REML, mean d ML/REML")
for proc in ("O", "O_0"), (case, label) in CASES
    println(proc, " | ", label)
    for m in ms(case)
        c = CELL[(case, m, "H0", "ML")]; cr = CELL[(case, m, "H0", "REML")]
        g = row(case, m, "H0", "ML", proc, "Grms")
        @printf("  n %4d r %4d: %s %s %s %s | E - G_r %.2f (%.2f) points | singular %.0f%% / %.0f%% | d %.3f / %.3f\n", c.n, c.r,
            pct(rate(case, m, "H0", "ML", proc, "E")), pct(g.rate05), pct(rate(case, m, "H0", "ML", proc, "Glik")), pct(rate(case, m, "H0", "REML", proc, "Glik")),
            -100g.diff05, 100g.se_diff05, 100c.singular, 100cr.singular, c.mean_d, cr.mean_d)
    end
end
sect("other statistics and levels, O, ML: G_r (and E) by r")
for (stat, w, lvl) in (("KS", "minp", :rate05), ("CvM", "indicator", :rate05), ("KS", "indicator", :rate05), ("CvM", "minp", :rate01), ("CvM", "minp", :rate10))
    for (case, _) in CASES
        println("  ", stat, " ", w, " ", lvl, " ", case, ": ", join([@sprintf("r=%d %s (%s)", CELL[(case, m, "H0", "ML")].r, pct(rate(case, m, "H0", "ML", "O", "Grms"; stat, w, level=lvl)), pct(rate(case, m, "H0", "ML", "O", "E"; stat, w, level=lvl))) for m in ms(case)], ", "))
    end
end
sect("power in percent under the quadratic term, CvM min-p, ML: E, G_r, difference (s.e.)")
for proc in ("O", "O_0"), (case, label) in CASES
    println(proc, " | ", label)
    for m in ms(case)
        c = CELL[(case, m, "quad", "ML")]; g = row(case, m, "quad", "ML", proc, "Grms")
        @printf("  n %4d r %4d: %s %s, %.1f (%.1f) points\n", c.n, c.r, pct(rate(case, m, "quad", "ML", proc, "E")), pct(g.rate05), -100g.diff05, 100g.se_diff05)
    end
end
println("\ntables in ", tabdir, COPY && isdir(PAPER) ? " and " * PAPER : "")
