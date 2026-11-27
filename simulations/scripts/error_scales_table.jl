# The observation-error sensitivity table of the supplement (Table S-author-extra-error-scales):
# null rejection rates of the projected processes at n = 16000 under Gaussian, t3 and exponential
# errors, by weight (indicator, c = 1, 100, 1000 and the minimum-p rule) and statistic, from the
# summary of the robust study (data/exp_pro/extraA/robust_rates.csv; nested and crossed designs,
# in which the projected marks R y coincide with the marks of the one-level construction under the
# null hypothesis, so the summary of the earlier run is the one of the paper's processes).
#
#   julia +1.12 --project=. scripts/error_scales_table.jl [copy=0]
#
# Writes tables/extraA/author-extra-error-scales.tex (and a copy in ../paper/tables/).
using DrWatson
@quickactivate "GOFLMMSimulations"
using CSV, DataFrames, Printf

const COPY = !("copy=0" in ARGS)
df = CSV.read(datadir("exp_pro", "extraA", "robust_rates.csv"), DataFrame; ntasks=1)
sub = filter(r -> r.n == 16000 && r.process in ("O", "O_1", "O_2") && r.hypothesis == "H0", df)
const WEIGHTS = ["indicator", "c=1", "c=100", "c=1000", "minp"]
const WLAB = Dict("indicator" => "Ind.", "c=1" => "\$c=1\$", "c=100" => "\$c=100\$", "c=1000" => "\$c=1000\$", "minp" => "Min-\$p\$")
const DIST = [("gauss", "Gaussian"), ("t3", "\$t_3/\\sqrt3\$"), ("exp", "Exponential")]
const PROC = Dict("O" => "\$O\$", "O_1" => "\$O_1\$", "O_2" => "\$O_2\$")
const DESIGNS = [("nested", "Nested"), ("crossed", "Crossed")]
reps = unique(sub.reps); @assert length(reps) == 1 "one replicate count expected, got $reps"

rate(d, dist, proc, w, stat) = begin
    r = filter(x -> x.design == d && x.dist == dist && x.process == proc && x.weights == w && x.statistic == stat, sub)
    nrow(r) == 1 || error("expected one cell for $d $dist $proc $w $stat, found $(nrow(r))")
    @sprintf("%.3f", r.rate[1])
end

io = IOBuffer()
println(io, "\\begin{table}[!tp]\n\\centering\n\\footnotesize\n\\setlength{\\tabcolsep}{3pt}")
println(io, "\\caption{Observation-error sensitivity of the projected processes at \$n=16000\$, by weight and statistic: null rejection rates at \$\\alpha=0.05\$ with indicator weights (Ind.), at the relative scales \$c=1\$, \$100\$ and \$1000\$ and with the minimum-\$p\$ rule over the five scales.}")
println(io, "\\label{tab:author-extra-error-scales}")
println(io, "\\begin{tabular}{@{}lll", "l"^(2 * length(WEIGHTS)), "@{}}\n\\toprule")
println(io, " & & & \\multicolumn{$(length(WEIGHTS))}{c}{CvM} & \\multicolumn{$(length(WEIGHTS))}{c}{KS} \\\\")
println(io, "\\cmidrule(lr){4-$(3 + length(WEIGHTS))}\\cmidrule(lr){$(4 + length(WEIGHTS))-$(3 + 2 * length(WEIGHTS))}")
println(io, "Design & Errors & Process & ", join([WLAB[w] for w in WEIGHTS], " & "), " & ", join([WLAB[w] for w in WEIGHTS], " & "), " \\\\\n\\midrule")
for (d, dlab) in DESIGNS, (dist, distlab) in DIST, proc in ("O", "O_1", "O_2")
    cells = vcat([rate(d, dist, proc, w, "CvM") for w in WEIGHTS], [rate(d, dist, proc, w, "KS") for w in WEIGHTS])
    println(io, dlab, " & ", distlab, " & ", PROC[proc], " & ", join(cells, " & "), " \\\\")
end
println(io, "\\bottomrule\n\\end{tabular}")
println(io, "\\par\\smallskip\n\\begin{minipage}{0.97\\textwidth}\\footnotesize Each entry uses $(reps[1]) datasets, \$B=999\$ and nominal level 0.05; \$\\lambda=c/I\$ and Min-\$p\$ selects among the five finite scales \$c\\in\\{1,2,10,100,1000\\}\$. Exponential errors are centred, and random effects are Gaussian. The scales \$c=2\$ and \$10\$, all smaller sample sizes and complete marginal Wilson intervals are retained in the cell-level rate files of the simulation repository. Comparisons share datasets and secondary draws.\\end{minipage}")
println(io, "\\end{table}")
tex = String(take!(io))
mkpath(projectdir("tables", "extraA"))
write(projectdir("tables", "extraA", "author-extra-error-scales.tex"), tex)
paper_tables = joinpath(dirname(projectdir()), "tables")
copied = COPY && isdir(paper_tables)
copied && write(joinpath(paper_tables, "author-extra-error-scales.tex"), tex)
println("wrote ", projectdir("tables", "extraA", "author-extra-error-scales.tex"), copied ? " (+ copy in paper/tables)" : "")
print(tex)
