# The weak-slope table of paper 1 from the exact tests: minimum-p CvM rejection rates at n = 4000 of F_E, O, O_1, O_2
# when the omitted subject slope has generating standard deviation 0, 0.1, 0.25, 0.5 (grid W, root exact1w) and 0.75
# (the slope1 cell of grid A, root exact1 or exact1j), nested and crossed designs.
#   julia +1.12 --project=. scripts/exact1_weak_table.jl [wroot=exact1w] [aroot=exact1] [copy=1]
using DrWatson
@quickactivate "GOFLMMSimulations"
using CSV, DataFrames, Printf
kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
const COPY = get(kv, :copy, "1") == "1"
rw = CSV.read(datadir("exp_pro", get(kv, :wroot, "exact1w"), "rates.csv"), DataFrame)
ra = CSV.read(datadir("exp_pro", get(kv, :aroot, "exact1"), "rates.csv"), DataFrame)
for r in (rw, ra), c in (:design, :law, :hypothesis, :process, :calibration, :statistic, :weights); r[!, c] = string.(r[!, c]); end
cell(r, d, h, p) = (x = filter(y -> y.design == d && y.hypothesis == h && y.n == 4000 && y.process == p && y.calibration == "exact" && y.statistic == "CvM" && y.weights == "minp", r); isempty(x) ? NaN : first(x.rate))
reps = maximum(rw.reps)
f3(x) = isnan(x) ? "--" : @sprintf("%.3f", x)
io = IOBuffer()
println(io, "\\begin{table}[!tp]\n\\centering\n\\small")
println(io, "\\caption{An omitted subject slope at \$n=4000\$: minimum-\$p\$ CvM rejection rates of the exact tests by the generating standard deviation of the slope (the fitted model has a random intercept only at the subject level; the other random part is correctly specified). Zero standard deviation is the boundary-null control, 0.75 the slope-1 scenario of the main study; ", reps, " replicates per row, \$B=999\$, Monte Carlo standard error at most ", f3(sqrt(0.25 / reps)), ".}")
println(io, "\\label{tab:author-extra-weak-slopes}")
println(io, "\\begin{tabular}{llcccc}\n\\toprule")
println(io, "Design & Slope s.d. & \$F_E\$ & \$O\$ & \$O_1\$ & \$O_2\$ \\\\\n\\midrule")
for d in ("nested", "crossed"), (h, s1, r) in (("slope1_w0", 0.0, rw), ("slope1_w10", 0.1, rw), ("slope1_w25", 0.25, rw), ("slope1_w50", 0.5, rw), ("slope1", 0.75, ra))
    println(io, s1 == 0.0 ? uppercasefirst(d) : "", " & ", @sprintf("%g", s1), " & ", join([f3(cell(r, d, h, p)) for p in ("F", "O", "O_1", "O_2")], " & "), " \\\\")
end
println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
tex = String(take!(io))
tabdir = projectdir("tables", "exact1"); mkpath(tabdir); write(joinpath(tabdir, "author-extra-weak-slopes.tex"), tex)
paper = normpath(joinpath(dirname(projectdir()), "tables"))
COPY && isdir(paper) && write(joinpath(paper, "author-extra-weak-slopes.tex"), tex)
print(tex)
