# Tables of paper 1 from the exact1 study (data/exp_pro/<root>/rates.csv):
#   tables/exact1/size-summary.tex      main text: null rates of the exact tests, min/median/max over processes, n and statistics
#   tables/exact1/perm-size.tex         main text: O_E against O_P in the intercept-only designs under three error laws (CvM)
#   tables/exact1/power-n1000-4000.tex  supplement: CvM power of the exact tests at n = 1000, 4000 (nested, crossed)
#   tables/exact1/exact-<design>.tex    supplement: the exact tests per design (all hypotheses, n, CvM and KS; Ind., c=1, min-p)
#   tables/exact1/perm-full.tex         supplement: the intercept-only study, complete (O_E, O_P; CvM and KS)
#   tables/exact1/exact-F-gauss.tex     supplement: the exact F test against the working-Gaussian F (CvM)
# and copies in ../paper1/tables/.   julia +1.12 --project=. scripts/exact1_tables.jl [root=exact1] [copy=1]
using DrWatson
@quickactivate "GOFLMMSimulations"
using CSV, DataFrames, Printf, Statistics
using GOFLMMSimulations: DESIGNS, HYPOTHESES
kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
const ROOT = get(kv, :root, "exact1"); const COPY = get(kv, :copy, "1") == "1"
r = CSV.read(datadir("exp_pro", ROOT, "rates.csv"), DataFrame)
for c in (:design, :law, :hypothesis, :process, :calibration, :statistic, :weights); r[!, c] = string.(r[!, c]); end
# the permutation reference is valid only where condition (D) holds (the earlier check accepted two crossed cells)
const PERM_OK = Set([("single", "slope1"), ("nested", "slopes"), ("finite", "slope1")])
intdesign(d) = endswith(d, "_int")
r = filter(x -> x.calibration != "perm" || intdesign(x.design) || (x.design, x.hypothesis) in PERM_OK, r)
tabdir = get(kv, :outdir, projectdir("tables", "exact1")); mkpath(tabdir)
const PAPER = normpath(joinpath(dirname(projectdir()), "tables"))
function out(name, s)
    write(joinpath(tabdir, name), s)
    COPY && isdir(PAPER) && write(joinpath(PAPER, name), s)
    println("wrote ", name)
end
f3(x) = ismissing(x) || isnan(x) ? "--" : @sprintf("%.3f", x)
f3s(x) = ismissing(x) || isnan(x) ? "--" : replace(@sprintf("%.3f", x), r"^0\." => ".")
cellv(d, l, h, n, p, cal, st, w) = (x = filter(y -> y.design == d && y.law == l && y.hypothesis == h && y.n == n && y.process == p && y.calibration == cal && y.statistic == st && y.weights == w, r); isempty(x) ? NaN : first(x.rate))
reps_of(d, l, h, n) = (x = filter(y -> y.design == d && y.law == l && y.hypothesis == h && y.n == n, r); isempty(x) ? 0 : maximum(x.reps))
DLAB = Dict("single" => "single-level", "nested" => "nested", "crossed" => "crossed", "finite" => "five-centre", "three" => "three-level",
    "single_int" => "one level", "nested_int" => "nested", "finite_int" => "five-centre")
HLAB = Dict("H0" => "\$H_0\$", "fixed" => "\$x_1^2\$", "slope1" => "slope 1", "slope2" => "slope 2", "slopes" => "slopes 1, 2", "fixed_slope1" => "\$x_1^2\$ + slope 1", "omit2" => "level 2", "omit3" => "level 3")
LLAB = Dict("gauss" => "Gaussian", "t3" => "\$t_3/\\sqrt3\$", "exp" => "exponential")
ns = sort(unique(r.n))
# 1. size summary (exact, Gaussian errors, H0)
io = IOBuffer()
println(io, "\\begin{table}[!htbp]")
println(io, "\\caption{Null rejection rates of the exact tests at \$\\alpha=0.05\$: minimum / median / maximum over process, sample-size, statistic and scale-rule cells (KS and CvM pooled; \$F\$, \$O\$ and the factor-specific processes; \$n=", join(ns, ", "), "\$; ", maximum(r.reps), " replicates per cell, Monte Carlo standard error ", @sprintf("%.3f", sqrt(0.05*0.95/maximum(r.reps))), " at 0.05). Full results are in Tables~\\ref{S-tab:exact-single}--\\ref{S-tab:exact-three}.}")
println(io, "\\label{tab:size-summary}")
println(io, "\\centering\\footnotesize\\setlength{\\tabcolsep}{6pt}")
println(io, "\\begin{tabular}{@{}lccc@{}}\\toprule")
println(io, "Design & Indicator & \$c=1\$ & Min-\$p\$ \\\\\\midrule")
for d in string.(DESIGNS)
    # The augmented archive also contains O_0 and joint tests, which are not
    # among the processes described in this main-grid summary's caption.
    sub = filter(x -> x.design == d && x.law == "gauss" && x.hypothesis == "H0" && x.calibration == "exact" &&
                      x.process in ("F", "O", "O_1", "O_2", "O_3"), r)
    isempty(sub) && continue
    print(io, DLAB[d])
    for w in ("indicator", "c=1", "minp")
        v = filter(x -> x.weights == w, sub).rate
        v = d == "single" ? filter(x -> x.weights == w && x.process != "O_1", sub).rate : v   # O_1 = O in the single-level design
        print(io, " & ", f3(minimum(v)), " / ", f3(median(v)), " / ", f3(maximum(v)))
    end
    println(io, " \\\\")
end
println(io, "\\bottomrule\\end{tabular}\\end{table}")
out("size-summary.tex", String(take!(io)))
# 2. perm-size (main): intercept-only designs, CvM, n = largest available
nmax = maximum(ns)
io = IOBuffer()
println(io, "\\begin{table}[!htbp]")
println(io, "\\caption{The permutation calibration against the exact-Gaussian reference in the intercept-only designs (CvM, \$n=$(nmax)\$, ", reps_of("single_int", "gauss", "H0", nmax), " replicates per cell, \$B=999\$): rejection rates at \$\\alpha=0.05\$ of the \$O\$ process with indicator weights (Ind.), the window \$c=1\$ and the minimum-\$p\$ rule, under the correct model and against an omitted random slope of the finest level (standard deviation 0.75). One level: subjects of 10; nested: subjects of 5 in clusters of 50; five-centre: subjects of 10 in five centres. Full results, including the omitted quadratic term and the omitted level, are in Table~\\ref{S-tab:perm-full}.}")
println(io, "\\label{tab:perm-size}")
println(io, "\\centering\\footnotesize\\setlength{\\tabcolsep}{3.5pt}")
println(io, "\\begin{tabular}{@{}llcccccc|cccccc@{}}\\toprule")
println(io, " & & \\multicolumn{6}{c}{size, correct model} & \\multicolumn{6}{c}{power, omitted slope} \\\\")
println(io, " & & \\multicolumn{3}{c}{\$O_E\$} & \\multicolumn{3}{c}{\$O_P\$} & \\multicolumn{3}{c}{\$O_E\$} & \\multicolumn{3}{c}{\$O_P\$} \\\\ \\cmidrule(lr){3-5}\\cmidrule(lr){6-8}\\cmidrule(lr){9-11}\\cmidrule(lr){12-14}")
println(io, "Design & Errors & Ind. & \$c{=}1\$ & Min-\$p\$ & Ind. & \$c{=}1\$ & Min-\$p\$ & Ind. & \$c{=}1\$ & Min-\$p\$ & Ind. & \$c{=}1\$ & Min-\$p\$ \\\\\\midrule")
for d in ("single_int", "nested_int", "finite_int"), (k, l) in enumerate(("gauss", "t3", "exp"))
    print(io, k == 1 ? DLAB[d] : "", " & ", LLAB[l])
    for h in ("H0", "slope1"), cal in ("exact", "perm"), w in ("indicator", "c=1", "minp")
        print(io, " & ", f3s(cellv(d, l, h, nmax, "O", cal, "CvM", w)))
    end
    println(io, " \\\\")
    k == 3 && d != "finite_int" && println(io, "\\addlinespace[2pt]")
end
println(io, "\\bottomrule\\end{tabular}\\end{table}")
out("perm-size.tex", String(take!(io)))
# 3. power table at n = 1000, 4000 (nested and crossed, CvM, exact)
io = IOBuffer()
procs = ["F", "O", "O_1", "O_2"]; hyps = ["fixed", "slope1", "slope2", "slopes", "fixed_slope1", "omit2"]
pn = filter(in(ns), [1000, 4000])
println(io, "\\begin{table}[htbp]\\centering\\footnotesize\\setlength{\\tabcolsep}{3pt}")
println(io, "\\caption{Power of the exact tests at \$n=", join(pn, "\$ and \$"), "\$ (CvM, \$\\alpha=0.05\$, ", maximum(r.reps), " replicates): \$F\$, \$O\$, \$O_1\$ (subjects) and \$O_2\$ (centres or items) with indicator weights (I) and the minimum-\$p\$ rule (M), nested and crossed designs, all their alternatives.}")
println(io, "\\label{tab:power-n1000-4000}")
println(io, "\\begin{tabular}{@{}ll", "cc"^(4 * length(pn)), "@{}}\\toprule")
println(io, " & & ", join(["\\multicolumn{$(2*length(pn))}{c}{\$$(replace(p, "_" => "_"))\$}" for p in procs], " & "), " \\\\")
println(io, " & & ", join(["\\multicolumn{2}{c}{\$n=$n\$}" for _ in procs for n in pn], " & "), " \\\\")
println(io, "Design & alternative & ", join(["I & M" for _ in procs for _ in pn], " & "), " \\\\\\midrule")
for d in ("nested", "crossed"), h in hyps
    h in string.(HYPOTHESES[Symbol(d)]) || continue
    print(io, DLAB[d], " & ", HLAB[h])
    for p in procs, n in pn, w in ("indicator", "minp")
        print(io, " & ", f3s(cellv(d, "gauss", h, n, p, "exact", "CvM", w)))
    end
    println(io, " \\\\")
end
println(io, "\\bottomrule\\end{tabular}\\end{table}")
out("power-n1000-4000.tex", String(take!(io)))
# 4. per-design supplement tables
for d in string.(DESIGNS)
    sub = filter(x -> x.design == d && x.law == "gauss" && x.calibration == "exact", r)
    isempty(sub) && continue
    procs_d = filter(in(unique(sub.process)), ["F", "O", "O_1", "O_2", "O_3"])
    local io = IOBuffer()
    println(io, "\\begin{table}[htbp]\\centering\\scriptsize\\setlength{\\tabcolsep}{2.5pt}")
    println(io, "\\caption{The exact tests in the ", DLAB[d], " design: rejection rates at \$\\alpha=0.05\$ of every process with indicator weights (I), the window \$c=1\$ and the minimum-\$p\$ rule (M), CvM and KS, ", maximum(sub.reps), " replicates per cell.}")
    println(io, "\\label{tab:exact-$d}")
    println(io, "\\resizebox{\\textwidth}{!}{\\begin{tabular}{@{}lr", "ccc"^(2 * length(procs_d)), "@{}}\\toprule")
    println(io, " & & \\multicolumn{$(3*length(procs_d))}{c}{CvM} & \\multicolumn{$(3*length(procs_d))}{c}{KS} \\\\")
    println(io, " & & ", join(["\\multicolumn{3}{c}{\$$p\$}" for _ in 1:2 for p in procs_d], " & "), " \\\\")
    println(io, "Alternative & \$n\$ & ", join(["I & \$c{=}1\$ & M" for _ in 1:2 for _ in procs_d], " & "), " \\\\\\midrule")
    for h in string.(HYPOTHESES[Symbol(d)]), n in ns
        print(io, HLAB[h], " & ", n)
        for st in ("CvM", "KS"), p in procs_d, w in ("indicator", "c=1", "minp")
            print(io, " & ", f3s(cellv(d, "gauss", h, n, p, "exact", st, w)))
        end
        println(io, " \\\\")
    end
    println(io, "\\bottomrule\\end{tabular}}\\end{table}")
    out("exact-$d.tex", String(take!(io)))
end
# 5. perm-full (grid B)
io = IOBuffer()
println(io, "\\scriptsize\\setlength{\\tabcolsep}{2.5pt}")
println(io, "\\begin{longtable}{@{}lllr", "ccc"^4, "@{}}")
println(io, "\\caption{The permutation calibration, complete: the intercept-only designs under Gaussian, \$t_3/\\sqrt3\$ and centred exponential errors, all hypotheses (correct model; omitted \$x_1^2\$; omitted slope of level 1; omitted slope of level 2; omitted level 2) and sample sizes; CvM and KS rejection rates at \$\\alpha=0.05\$ of the \$O\$ process with the exact-Gaussian reference (\$O_E\$) and the permutation reference (\$O_P\$), indicator weights (I), \$c=1\$ and the minimum-\$p\$ rule (M).}")
println(io, "\\label{tab:perm-full}\\\\")
println(io, "\\toprule")
println(io, " & & & & \\multicolumn{6}{c}{CvM} & \\multicolumn{6}{c}{KS} \\\\")
println(io, " & & & & \\multicolumn{3}{c}{\$O_E\$} & \\multicolumn{3}{c}{\$O_P\$} & \\multicolumn{3}{c}{\$O_E\$} & \\multicolumn{3}{c}{\$O_P\$} \\\\")
println(io, "Design & Errors & Case & \$n\$ & ", join(["I & \$c{=}1\$ & M" for _ in 1:4], " & "), " \\\\\\midrule")
println(io, "\\endfirsthead")
println(io, "\\caption[]{(continued)}\\\\\\toprule")
println(io, " & & & & \\multicolumn{6}{c}{CvM} & \\multicolumn{6}{c}{KS} \\\\")
println(io, " & & & & \\multicolumn{3}{c}{\$O_E\$} & \\multicolumn{3}{c}{\$O_P\$} & \\multicolumn{3}{c}{\$O_E\$} & \\multicolumn{3}{c}{\$O_P\$} \\\\")
println(io, "Design & Errors & Case & \$n\$ & ", join(["I & \$c{=}1\$ & M" for _ in 1:4], " & "), " \\\\\\midrule")
println(io, "\\endhead")
println(io, "\\bottomrule\\endfoot")
prev = ("", "", "")
for d in ("single_int", "nested_int", "finite_int"), l in ("gauss", "t3", "exp")
    hs = filter(h -> !isempty(filter(x -> x.design == d && x.hypothesis == h, r)), ["H0", "fixed", "slope1", "slope2", "omit2"])
    for h in hs, n in ns
        global prev
        print(io, prev[1] == d ? "" : DLAB[d], " & ", prev[1:2] == (d, l) ? "" : LLAB[l], " & ", prev == (d, l, h) ? "" : HLAB[h], " & ", n)
        prev = (d, l, h)
        for st in ("CvM", "KS"), cal in ("exact", "perm"), w in ("indicator", "c=1", "minp")
            print(io, " & ", f3s(cellv(d, l, h, n, "O", cal, st, w)))
        end
        println(io, " \\\\")
    end
end
println(io, "\\end{longtable}")
println(io, "\\normalsize")
out("perm-full.tex", String(take!(io)))
# 6. exact F against the working-Gaussian F (and against O_∅ when the run computed it)
io = IOBuffer()
hasO0 = "O_0" in r.process
println(io, "\\begin{table}[htbp]\\centering\\footnotesize\\setlength{\\tabcolsep}{", hasO0 ? "2pt" : "3pt", "}")
println(io, "\\caption{The exact test of the fixed-part process (\$F_E\$, Theorem~\\ref{M-thm:exact-main} with the offset \$\\bm c_F\$) against the \$F\$ test with unrescaled Gaussian draws, computed on the same replicates and random vectors", hasO0 ? ", and against the fixed-prediction process (\$O_\\varnothing\$: ordering \$\\bm X\\widehat{\\bm\\beta}\$, marks \$\\widehat\\sigma^{-1}\\bm R\\bm y\$, the same rotations without the offset)" : "", ": CvM rejection rates at \$\\alpha=0.05\$ with indicator weights (I) and the minimum-\$p\$ rule (M), ", maximum(r.reps), " replicates per cell.}")
println(io, "\\label{tab:exact-F-main}")
ncol = hasO0 ? 6 : 4
println(io, "\\begin{tabular}{@{}llr", ("c"^ncol)^length(ns), "@{}}\\toprule")
println(io, " & & ", join(["\\multicolumn{$ncol}{c}{\$n=$n\$}" for n in ns], " & "), " \\\\")
println(io, " & & ", join([(hasO0 ? "\\multicolumn{2}{c}{\$F\$} & \\multicolumn{2}{c}{\$F_E\$} & \\multicolumn{2}{c}{\$O_\\varnothing\$}" : "\\multicolumn{2}{c}{\$F\$} & \\multicolumn{2}{c}{\$F_E\$}") for _ in ns], " & "), " \\\\")
println(io, "Design & alternative & ", join([join(["I & M" for _ in 1:(ncol ÷ 2)], " & ") for _ in ns], " & "), " \\\\\\midrule")
for d in string.(DESIGNS), h in string.(HYPOTHESES[Symbol(d)])
    h in ("H0", "fixed", "slope1", "slope2") || continue
    print(io, DLAB[d], " & ", HLAB[h])
    for n in ns
        for cal in ("gauss", "exact"), w in ("indicator", "minp")
            print(io, " & ", f3s(cellv(d, "gauss", h, n, "F", cal, "CvM", w)))
        end
        hasO0 && for w in ("indicator", "minp")
            print(io, " & ", f3s(cellv(d, "gauss", h, n, "O_0", "exact", "CvM", w)))
        end
    end
    println(io, " \\\\")
end
println(io, "\\bottomrule\\end{tabular}\\end{table}")
out("exact-F-main.tex", String(take!(io)))
println("tables in ", tabdir, COPY ? " and " * PAPER : "")
