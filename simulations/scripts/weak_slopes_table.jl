# The weak-slope table of the supplement from the stress study (scripts/extraA.jl stress only=weak):
# minimum-p CvM rejection rates of F_C, O, O_1, O_2 at n = 4000 when the omitted subject slope has
# standard deviation s1 ∈ {0, 0.1, 0.25, 0.5, 0.75}, nested and crossed designs.
#
#   GOFLMM_PROJECTION=P1 julia +1.12 --project=. scripts/weak_slopes_table.jl [copy=0]
#
# Reads data/exp_pro/extraA<suffix>/stress_rates.csv, writes tables/extraA<suffix>/author-extra-weak-slopes.tex
# and a copy in ../paper/tables/.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, DataFrames, CSV, Printf
using GOFLMMSimulations: projection_suffix

const COPY = !("copy=0" in ARGS)
src = datadir("exp_pro", "extraA" * projection_suffix(), "stress_rates.csv")
df = CSV.read(src, DataFrame)
sub = filter(r -> occursin("weak", r.cell) && r.weights == "minp" && r.statistic == "CvM", df)
nrow(sub) > 0 || error("no weak-slope cells in $src")
reps = maximum(sub.reps)
procs = ["F", "O", "O_1", "O_2"]
f3(x) = @sprintf("%.3f", x)
io = IOBuffer()
println(io, "\\begin{table}[!tp]\n\\centering\n\\small")
println(io, "\\caption{An omitted subject slope at \$n=4000\$: minimum-\$p\$ CvM rejection proportions by generating slope standard deviation.}")
println(io, "\\label{tab:author-extra-weak-slopes}")
println(io, "\\begin{tabular}{llllll}\n\\toprule")
println(io, "Design & Slope s.d. & \$F\$ & \$O\$ & \$O_1\$ & \$O_2\$ \\\\\n\\midrule")
for design in ("nested", "crossed"), s1 in (0.0, 0.1, 0.25, 0.5, 0.75)
    cells = String[]
    for p in procs
        r = filter(x -> string(x.design) == design && x.s1 == s1 && x.process == p, sub)
        push!(cells, nrow(r) == 1 ? f3(r.rate[1]) : "--")
    end
    println(io, uppercasefirst(design), " & ", @sprintf("%g", s1), " & ", join(cells, " & "), " \\\\")
end
println(io, "\\bottomrule\n\\end{tabular}\n\\par\\smallskip")
println(io, "\\begin{minipage}{0.97\\textwidth}\\footnotesize Each row uses $reps datasets and \$B=999\$. Zero slope standard deviation is the boundary-null control. The fitted subject contribution is intercept-only; the other random part is correctly specified. Monte Carlo standard error at most $(f3(sqrt(0.25 / reps))) ($(f3(sqrt(0.05 * 0.95 / reps))) at the nominal level).\\end{minipage}")
println(io, "\\end{table}")
tex = String(take!(io))
out = projectdir("tables", "extraA" * projection_suffix())
mkpath(out)
write(joinpath(out, "author-extra-weak-slopes.tex"), tex)
paper_tables = joinpath(dirname(projectdir()), "tables")
copied = COPY && isdir(paper_tables)
copied && write(joinpath(paper_tables, "author-extra-weak-slopes.tex"), tex)
println("wrote ", joinpath(out, "author-extra-weak-slopes.tex"), copied ? " (+ copy in paper/tables)" : "")
print(tex)
