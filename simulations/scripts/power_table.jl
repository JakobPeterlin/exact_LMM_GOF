# Power table of the paper's study at n = 1000 and 4000 (no new simulation): CvM rejection rates of
# F, O, O_1, O_2 with indicator weights and with the minimum-p rule, nested and crossed designs, all
# their alternatives.
#
#   julia +1.12 --project=. scripts/power_table.jl [rejection_rates.csv]
#
# Default source: data/exp_pro/paper/rejection_rates.csv (the export of the paper run; the
# revalidated export of the paper differs from it in 16 of 14,080 cells by at most 0.0002, none in
# this table). Writes tables/paper/power-n1000-4000.tex and a copy in ../paper/tables/.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, DataFrames, CSV, Printf
using GOFLMMSimulations: HYPOTHESIS_LATEX, latex_process

src = length(ARGS) >= 1 ? ARGS[1] : datadir("exp_pro", "paper" * projection_suffix(), "rejection_rates.csv")
rates = CSV.read(src, DataFrame)
designs = [:nested, :crossed]
hyps = [:fixed, :slope1, :slope2, :slopes, :fixed_slope1, :omit2]
ns = [1000, 4000]
procs = ["F", "O", "O_1", "O_2"]
rules = ["indicator", "minp"]
sub = filter(r -> r.statistic == "CvM" && r.weights in rules && Symbol(r.design) in designs && Symbol(r.hypothesis) in hyps && r.n in ns, rates)
reps = maximum(sub.reps)
all(==(0), sub.failed) || @warn "failed replicates in the selection"

fmt(x) = @sprintf("%.3f", x)
io = IOBuffer()
println(io, "\\begin{table}[htbp]\n\\centering\n\\footnotesize\n\\setlength{\\tabcolsep}{2.5pt}")
println(io, "\\caption{CvM rejection rates at \$\\alpha=0.05\$ of the \$F\$, \$O\$, \$O_1\$ and \$O_2\$ tests with indicator weights " *
            "(\$\\lambda=\\infty\$) and with the minimum-\$p\$ rule (over \$\\lambda=c/I\$, \$c\\in\\{1,2,10,100,1000\\}\$) " *
            "at \$n=1000\$ and \$n=4000\$ for all alternatives of the nested and crossed designs; ML fits, \$B=999\$, $reps replicates " *
            "per cell (Monte Carlo standard error at most " * fmt(sqrt(0.25 / reps)) * "). \$O_1\$ indexes subjects, \$O_2\$ centres (nested) " *
            "or items (crossed); there is no \$O_2\$ process when level 2 is omitted from the fit.}")
println(io, "\\label{tab:power-n1000-4000}")
println(io, "\\begin{tabular}{@{}llr rrrr rrrr@{}}\n\\toprule")
println(io, " & & & \\multicolumn{4}{c}{indicator weights} & \\multicolumn{4}{c}{minimum-\$p\$ rule} \\\\\n\\cmidrule(lr){4-7}\\cmidrule(lr){8-11}")
println(io, "design & hypothesis & \$n\$ & ", join(latex_process.(procs), " & "), " & ", join(latex_process.(procs), " & "), " \\\\\n\\midrule")

for (i, d) in enumerate(designs)
    first_d = true
    for (j, h) in enumerate(hyps), (k, n) in enumerate(ns)
        cells = String[]
        for w in rules, p in procs
            r = filter(x -> Symbol(x.design) == d && Symbol(x.hypothesis) == h && x.n == n && x.weights == w && x.process == p, sub)
            push!(cells, nrow(r) == 1 ? fmt(r.rate[1]) : "--")
        end
        dl = first_d ? "\\multirow{$(length(hyps) * length(ns))}{*}{$d}" : ""
        hl = k == 1 ? "\\multirow{$(length(ns))}{*}{$(HYPOTHESIS_LATEX[h])}" : ""
        println(io, dl, " & ", hl, " & ", n, " & ", join(cells, " & "), " \\\\")
        first_d = false
        (k == length(ns) && j < length(hyps)) && println(io, "\\addlinespace[2pt]")
    end
    i < length(designs) && println(io, "\\midrule")
end

println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
tex = String(take!(io))
mkpath(projectdir("tables", "paper" * projection_suffix()))
write(projectdir("tables", "paper" * projection_suffix(), "power-n1000-4000.tex"), tex)
paper_tables = joinpath(dirname(projectdir()), "tables")
isdir(paper_tables) && write(joinpath(paper_tables, "power-n1000-4000.tex"), tex)
print(tex)
println("wrote ", projectdir("tables", "paper" * projection_suffix(), "power-n1000-4000.tex"), isdir(paper_tables) ? " (+ copy in paper/tables)" : "")
