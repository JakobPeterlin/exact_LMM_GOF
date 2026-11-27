# The exact-versus-Gaussian tables of the restructured paper's supplement, from the projection
# comparison (scripts/projection_compare.jl, R marks): the Gaussian secondary processes (G, the
# package's p-values with LMM_P1) and the exact draws (E) of the O-type processes at n = 250, 1000
# (1000 replicates) and 4000 (500 replicates) on the paper's own replicates, ML fits, B = 999.
#
#   julia +1.12 --project=. scripts/pcompare_tables.jl [copy=0]
#
# Reads data/exp_pro/pcompare/pcompare_rates.csv; writes tables/pcompare/exact-main.tex (CvM,
# indicator weights and the min-p rule, all designs and hypotheses) and tables/pcompare/exact-ks.tex
# (KS sizes under H0) and tables/pcompare/projection-compare.tex (the exact test with P and with R
# marks), and copies of the three in ../paper/tables/.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, DataFrames, CSV, Printf, Statistics
using GOFLMMSimulations: DESIGNS, read_summary

const COPY = !("copy=0" in ARGS)
wide = read_summary(datadir("exp_pro", "pcompare", "pcompare_rates.csv"))
wide.design = Symbol.(wide.design); wide.hypothesis = Symbol.(wide.hypothesis)
const HYPS = [:H0, :fixed, :slope1, :slope2]
const HYP_SHORT = Dict(:H0 => "\$H_0\$", :fixed => "\$x_1^2\$", :slope1 => "slope 1", :slope2 => "slope 2")
const DESIGN_SHORT = Dict(:single => "single-level", :nested => "nested", :crossed => "crossed", :finite => "five-centre", :three => "three-level")
const TAB = projectdir("tables", "pcompare")
mkpath(TAB)
f3s(x) = ismissing(x) || isnan(x) ? "--" : replace(@sprintf("%.3f", x), r"^0\." => ".")
f2(x) = @sprintf("%.2f", x)
cellrow(d, h, n, p, s, w) = (r = filter(x -> x.design == d && x.hypothesis == h && x.n == n && x.process == p && x.statistic == s && x.weights == w, wide); nrow(r) == 1 ? r[1, :] : nothing)
reps_of(n) = maximum(wide.reps[wide.n .== n])

function main_table(; ns=[250, 1000, 4000], statistic="CvM")
    procs = ["O", "O_1", "O_2"]; rules = ["indicator", "minp"]
    io = IOBuffer()
    println(io, "\\begin{table}[htbp]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{1.7pt}")
    println(io, "\\caption{Gaussian (G) and exact (E) calibrations of the $statistic tests of the projected processes at \$\\alpha=0.05\$ in the simulation designs at \$n=250\$, \$1000\$ and \$4000\$: rejection rates on the first $(reps_of(250)) replicates of the paper's study ($(reps_of(4000)) at \$n=4000\$; ML fits, \$B=999\$), with indicator weights (\$\\lambda=\\infty\$) and the minimum-\$p\$ rule (minimum-\$p\$ rule over \$\\lambda=c/I\$, \$c\\in\\{1,2,10,100,1000\\}\$). G uses the secondary marks \$\\bm R\\bm\\xi_b\$ of Section~\\ref{M-sec:model} of the paper and E their rescaling \$d\\sqrt r\\,\\bm R\\bm\\xi_b/\\|\\bm R\\bm\\xi_b\\|\$ of Theorem~\\ref{M-thm:exact-main}, with the same draws, orderings, scales and statistics. \$\\bar d\$ is the mean of \$d=\\|\\bm R\\bm y\\|/(\\widehat\\sigma\\sqrt r)\$ and ``sing.'' the share of singular fits over the replicates of the row. Under \$H_0\$ the entries are sizes, under the alternatives (\$x_1^2\$: the quadratic term omitted from the fit; slope 1: the subject slope omitted; slope 2: the slope of level 2) powers. \$O_1\$ indexes level 1 (subjects), \$O_2\$ level 2 (centres, items or centres); the one-level and five-centre designs have no level-2 slope. Monte Carlo standard error at most $(f3s(sqrt(0.25 / reps_of(4000)))) ($(f3s(sqrt(0.05 * 0.95 / reps_of(250)))) at the nominal level with 1000 replicates). The item-level process \$O_3\$ of the three-level design is in Table~\\ref{tab:exact-O3}. Leading zeros are omitted.}")
    println(io, "\\label{tab:exact-simulation}")
    println(io, "\\begin{tabular}{@{}llr rrrrrr rrrrrr rr@{}}\n\\toprule")
    println(io, " & & & \\multicolumn{6}{c}{indicator weights} & \\multicolumn{6}{c}{minimum-\$p\$ rule} & & \\\\")
    println(io, "\\cmidrule(lr){4-9}\\cmidrule(lr){10-15}")
    println(io, " & & & \\multicolumn{2}{c}{\$O\$} & \\multicolumn{2}{c}{\$O_1\$} & \\multicolumn{2}{c}{\$O_2\$} & \\multicolumn{2}{c}{\$O\$} & \\multicolumn{2}{c}{\$O_1\$} & \\multicolumn{2}{c}{\$O_2\$} & & \\\\")
    println(io, "\\cmidrule(lr){4-5}\\cmidrule(lr){6-7}\\cmidrule(lr){8-9}\\cmidrule(lr){10-11}\\cmidrule(lr){12-13}\\cmidrule(lr){14-15}")
    println(io, "design & hypothesis & \$n\$ & ", join(["G & E" for _ in 1:6], " & "), " & \$\\bar d\$ & sing. \\\\\n\\midrule")
    for (i, d) in enumerate(DESIGNS)
        hyps = filter(in(unique(wide.hypothesis[wide.design .== d])), HYPS)
        nrows_d = length(hyps) * length(ns)
        first_d = true
        for (j, h) in enumerate(hyps), (k, n) in enumerate(ns)
            cells = String[]
            for w in rules, p in procs
                r = cellrow(d, h, n, p, statistic, w)
                push!(cells, r === nothing ? "--" : f3s(r.rate_GR)); push!(cells, r === nothing ? "--" : f3s(r.rate_ER))
            end
            r = cellrow(d, h, n, "O", statistic, "indicator")
            println(io, first_d ? "\\multirow{$nrows_d}{*}{$(DESIGN_SHORT[d])}" : "", " & ", k == 1 ? "\\multirow{$(length(ns))}{*}{$(HYP_SHORT[h])}" : "", " & ", n, " & ", join(cells, " & "), " & ",
                r === nothing ? "--" : f2(r.mean_d), " & ", r === nothing ? "--" : f2(r.singular), " \\\\")
            first_d = false
            (k == length(ns) && j < length(hyps)) && println(io, "\\addlinespace[1pt]")
        end
        i < length(DESIGNS) && println(io, "\\midrule")
    end
    println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
    return String(take!(io))
end

function ks_table(; ns=[250, 1000, 4000])
    procs = ["O", "O_1", "O_2"]; rules = ["indicator", "minp"]
    io = IOBuffer()
    println(io, "\\begin{table}[htbp]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{2pt}")
    println(io, "\\caption{Gaussian (G) and exact (E) sizes of the KS tests of the projected processes at \$\\alpha=0.05\$ under \$H_0\$ in the simulation designs at \$n=250\$, \$1000\$ and \$4000\$, computed as in Table~\\ref{tab:exact-simulation} on the same replicates and draws; the item-level process \$O_3\$ of the three-level design is in Table~\\ref{tab:exact-O3}. Leading zeros are omitted.}")
    println(io, "\\label{tab:exact-ks}")
    println(io, "\\begin{tabular}{@{}lr rrrrrr rrrrrr@{}}\n\\toprule")
    println(io, " & & \\multicolumn{6}{c}{indicator weights} & \\multicolumn{6}{c}{minimum-\$p\$ rule} \\\\")
    println(io, "\\cmidrule(lr){3-8}\\cmidrule(lr){9-14}")
    println(io, " & & \\multicolumn{2}{c}{\$O\$} & \\multicolumn{2}{c}{\$O_1\$} & \\multicolumn{2}{c}{\$O_2\$} & \\multicolumn{2}{c}{\$O\$} & \\multicolumn{2}{c}{\$O_1\$} & \\multicolumn{2}{c}{\$O_2\$} \\\\")
    println(io, "\\cmidrule(lr){3-4}\\cmidrule(lr){5-6}\\cmidrule(lr){7-8}\\cmidrule(lr){9-10}\\cmidrule(lr){11-12}\\cmidrule(lr){13-14}")
    println(io, "design & \$n\$ & ", join(["G & E" for _ in 1:6], " & "), " \\\\\n\\midrule")
    for (i, d) in enumerate(DESIGNS)
        for (k, n) in enumerate(ns)
            cells = String[]
            for w in rules, p in procs
                r = cellrow(d, :H0, n, p, "KS", w)
                push!(cells, r === nothing ? "--" : f3s(r.rate_GR)); push!(cells, r === nothing ? "--" : f3s(r.rate_ER))
            end
            println(io, k == 1 ? "\\multirow{$(length(ns))}{*}{$(DESIGN_SHORT[d])}" : "", " & ", n, " & ", join(cells, " & "), " \\\\")
        end
        i < length(DESIGNS) && println(io, "\\midrule")
    end
    println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
    return String(take!(io))
end

function projection_table(; ns=[250, 1000, 4000], statistic="CvM")
    procs = ["O", "O_1", "O_2"]; rules = ["indicator", "minp"]
    io = IOBuffer()
    println(io, "\\begin{table}[htbp]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{1.7pt}")
    println(io, "\\caption{The exact test of the projected processes with the marks \$\\bm P\\bm y\$ of the one-level construction (P: \$\\bm P=\\bm I-\\bm Z\\bm Z^+\$, the offset \$\\bm c_O=\\widehat\\sigma^{-1}\\bm P\\bm M\\bm\\Pi\\bm y\$ of Theorem~\\ref{M-thm:exact-main} added to the observed and to every secondary mark vector) and with the marks \$\\bm R\\bm y\$ of the paper (R): $statistic rejection rates at \$\\alpha=0.05\$ on the replicates and draws of Table~\\ref{tab:exact-simulation} (ML fits, \$B=999\$), with indicator weights and the minimum-\$p\$ rule. The two coincide, \$\\bm R\\bm y=\\bm P\\bm y\$, in the nested, crossed and three-level designs under \$H_0\$ and under the omitted \$x_1^2\$, where both random slopes are fitted, and differ otherwise. Hypotheses and processes as in Table~\\ref{tab:exact-simulation}; Monte Carlo standard error at most $(@sprintf("%.3f", sqrt(0.25 / reps_of(4000)))); the item-level process \$O_3\$ of the three-level design is in Table~\\ref{tab:exact-O3}. Leading zeros are omitted in the cells.}")
    println(io, "\\label{tab:projection-compare}")
    println(io, "\\begin{tabular}{@{}llr rrrrrr rrrrrr@{}}\n\\toprule")
    println(io, " & & & \\multicolumn{6}{c}{indicator weights} & \\multicolumn{6}{c}{minimum-\$p\$ rule} \\\\")
    println(io, "\\cmidrule(lr){4-9}\\cmidrule(lr){10-15}")
    println(io, " & & & \\multicolumn{2}{c}{\$O\$} & \\multicolumn{2}{c}{\$O_1\$} & \\multicolumn{2}{c}{\$O_2\$} & \\multicolumn{2}{c}{\$O\$} & \\multicolumn{2}{c}{\$O_1\$} & \\multicolumn{2}{c}{\$O_2\$} \\\\")
    println(io, "\\cmidrule(lr){4-5}\\cmidrule(lr){6-7}\\cmidrule(lr){8-9}\\cmidrule(lr){10-11}\\cmidrule(lr){12-13}\\cmidrule(lr){14-15}")
    println(io, "design & hypothesis & \$n\$ & ", join(["P & R" for _ in 1:6], " & "), " \\\\\n\\midrule")
    for (i, d) in enumerate(DESIGNS)
        hyps = filter(in(unique(wide.hypothesis[wide.design .== d])), HYPS)
        nrows_d = length(hyps) * length(ns)
        first_d = true
        for (j, h) in enumerate(hyps), (k, n) in enumerate(ns)
            cells = String[]
            for w in rules, p in procs
                r = cellrow(d, h, n, p, statistic, w)
                push!(cells, r === nothing ? "--" : f3s(r.rate_EP)); push!(cells, r === nothing ? "--" : f3s(r.rate_ER))
            end
            println(io, first_d ? "\\multirow{$nrows_d}{*}{$(DESIGN_SHORT[d])}" : "", " & ", k == 1 ? "\\multirow{$(length(ns))}{*}{$(HYP_SHORT[h])}" : "", " & ", n, " & ", join(cells, " & "), " \\\\")
            first_d = false
            (k == length(ns) && j < length(hyps)) && println(io, "\\addlinespace[1pt]")
        end
        i < length(DESIGNS) && println(io, "\\midrule")
    end
    println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
    return String(take!(io))
end

function o3_table(; ns=[250, 1000, 4000])
    rules = ["indicator", "minp"]
    io = IOBuffer()
    println(io, "\\begin{table}[htbp]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{2.2pt}")
    println(io, "\\caption{The item-level process \$O_3\$ of the three-level design, which Tables~\\ref{tab:exact-simulation}, \\ref{tab:exact-ks} and~\\ref{tab:projection-compare} omit for width (the cells of Table~\\ref{M-tab:size-summary} of the paper not shown there): Gaussian (G) and exact (E) rejection rates of the KS and CvM tests at \$\\alpha=0.05\$, and the exact CvM test with the marks \$\\bm P\\bm y\$ (P) and \$\\bm R\\bm y\$ (R), on the replicates and draws of Table~\\ref{tab:exact-simulation}, with indicator weights (I) and the minimum-\$p\$ rule (D). Hypotheses as in Table~\\ref{tab:exact-simulation}. Leading zeros are omitted.}")
    println(io, "\\label{tab:exact-O3}")
    println(io, "\\begin{tabular}{@{}lr rrrr rrrr rrrr@{}}\n\\toprule")
    println(io, " & & \\multicolumn{4}{c}{KS} & \\multicolumn{4}{c}{CvM} & \\multicolumn{4}{c}{CvM, exact, P and R marks} \\\\")
    println(io, "\\cmidrule(lr){3-6}\\cmidrule(lr){7-10}\\cmidrule(lr){11-14}")
    println(io, " & & \\multicolumn{2}{c}{I} & \\multicolumn{2}{c}{D} & \\multicolumn{2}{c}{I} & \\multicolumn{2}{c}{D} & \\multicolumn{2}{c}{I} & \\multicolumn{2}{c}{D} \\\\")
    println(io, "\\cmidrule(lr){3-4}\\cmidrule(lr){5-6}\\cmidrule(lr){7-8}\\cmidrule(lr){9-10}\\cmidrule(lr){11-12}\\cmidrule(lr){13-14}")
    println(io, "hypothesis & \$n\$ & G & E & G & E & G & E & G & E & P & R & P & R \\\\\n\\midrule")
    hyps = filter(in(unique(wide.hypothesis[wide.design .== :three])), HYPS)
    for (j, h) in enumerate(hyps), (k, n) in enumerate(ns)
        cells = String[]
        for s in ("KS", "CvM"), w in rules
            r = cellrow(:three, h, n, "O_3", s, w)
            push!(cells, r === nothing ? "--" : f3s(r.rate_GR)); push!(cells, r === nothing ? "--" : f3s(r.rate_ER))
        end
        for w in rules
            r = cellrow(:three, h, n, "O_3", "CvM", w)
            push!(cells, r === nothing ? "--" : f3s(r.rate_EP)); push!(cells, r === nothing ? "--" : f3s(r.rate_ER))
        end
        println(io, k == 1 ? "\\multirow{$(length(ns))}{*}{$(HYP_SHORT[h])}" : "", " & ", n, " & ", join(cells, " & "), " \\\\")
        (k == length(ns) && j < length(hyps)) && println(io, "\\addlinespace[1pt]")
    end
    println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
    return String(take!(io))
end

# the summary quoted in the paper after Proposition 7: size and power of E with P and with R marks
let e = filter(r -> r.statistic == "CvM" && r.weights in ("indicator", "minp") && !ismissing(r.rate_EP) && !ismissing(r.rate_ER), wide)
    h0 = filter(r -> r.hypothesis == :H0, e); alt = filter(r -> r.hypothesis != :H0, e)
    @printf("NUM P vs R (exact, CvM, I and D): H0 max |E_R - E_P| = %.3f; alternatives E_R - E_P in [%.3f, %.3f], mean %.3f, cells %d\n",
        maximum(abs.(h0.rate_ER .- h0.rate_EP)), minimum(alt.rate_ER .- alt.rate_EP), maximum(alt.rate_ER .- alt.rate_EP), mean(alt.rate_ER .- alt.rate_EP), nrow(alt))
end

for (name, tex) in (("exact-main.tex", main_table()), ("exact-ks.tex", ks_table()), ("projection-compare.tex", projection_table()), ("exact-O3.tex", o3_table()))
    write(joinpath(TAB, name), tex)
    paper_tables = joinpath(dirname(projectdir()), "tables")
    copied = COPY && isdir(paper_tables)
    copied && write(joinpath(paper_tables, name), tex)
    println("wrote ", joinpath(TAB, name), copied ? " (+ copy in paper/tables)" : "")
end
# the summary numbers quoted in the supplement
sub = filter(r -> r.statistic == "CvM", wide)
byn(f) = join(["$(n): $(@sprintf("%.3f", f(filter(r -> r.n == n, sub))))" for n in sort(unique(sub.n))], ", ")
@printf("CvM, all scale columns: %d cells; agreement of the 5%% decisions (E vs G): mean %.3f, min %.3f; mean |p_E - p_G| by n: %s; d: mean by n %s, min of the 5%% quantiles %.3f; largest |rate_E - rate_G| by n: %s\n",
    nrow(sub), mean(sub.agree_E_RP), minimum(sub.agree_E_RP), byn(x -> mean(x.mean_abs_dp_E_RP)), byn(x -> mean(x.mean_d)), minimum(sub.q05_d),
    byn(x -> maximum(abs.(x.rate_ER .- x.rate_GR))))
