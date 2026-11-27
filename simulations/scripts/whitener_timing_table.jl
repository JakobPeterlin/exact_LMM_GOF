# The timing table of the two fixed-part whiteners for the supplement, from the measurements of
# scripts/whitener_timing.jl (data/exp_pro/whitener/whitener_timing.csv).
#
#   julia +1.12 --project=. scripts/whitener_timing_table.jl [copy=0]
#
# Writes tables/whitener/whitener-timing.tex (and a copy in ../paper/tables/).
using DrWatson
@quickactivate "GOFLMMSimulations"
using CSV, DataFrames, Printf

const COPY = !("copy=0" in ARGS)
df = CSV.read(datadir("exp_pro", "whitener", "whitener_timing.csv"), DataFrame)
const DNAME = Dict("single" => "single-level", "nested" => "nested", "crossed" => "crossed", "finite" => "five-centre", "three" => "three-level")
const ORDER = ["single", "nested", "crossed", "finite", "three"]
f2(x) = @sprintf("%.2f", x)
f3(x) = @sprintf("%.3f", x)
fmt_t(x) = x < 0.01 ? f3(x) : f2(x)

io = IOBuffer()
println(io, "\\begin{table}[htbp]\n\\centering\n\\footnotesize\n\\setlength{\\tabcolsep}{3pt}")
println(io, "\\caption{Cost of the two whiteners of the fixed-part process on one replicate of every design of the study (one BLAS thread, as in the workers of the study; the minimum of two runs after a warm-up, one run at \$n\\ge16\\,000\$): \$q\$ is the number of random-effect columns, ``component'' the number of columns in the largest connected component of the grouping graph, which is the dimension of the eigenproblem of the symmetric root; ``fit'' the ML fit with \\texttt{MixedModels.jl}; ``build'' the construction of the package model with the symmetric root of \$F\$ (S) and with the structured factor of the one-level implementation (C, \$F_{\\rm C}\$), and ``test'' the complete test with \$B=999\$, the six scales and all processes, which is the same computation after the construction. Seconds.}")
println(io, "\\label{tab:whitener-timing}")
println(io, "\\begin{tabular}{@{}lrrrr rr rr@{}}\n\\toprule")
println(io, " & & & & & \\multicolumn{2}{c}{build} & \\multicolumn{2}{c}{test (\$B=999\$)} \\\\")
println(io, "\\cmidrule(lr){6-7}\\cmidrule(lr){8-9}")
println(io, "design & \$n\$ & \$q\$ & component & fit & C & S & C & S \\\\\n\\midrule")
for d in ORDER
    sub = sort(filter(r -> r.design == d, df), :n)
    for (k, r) in enumerate(eachrow(sub))
        println(io, k == 1 ? "\\multirow{$(nrow(sub))}{*}{$(DNAME[d])}" : "", " & ", r.n, " & ", r.q, " & ", r.component, " & ", fmt_t(r.t_fit), " & ",
            fmt_t(r.t_build_C), " & ", fmt_t(r.t_build_S), " & ", f2(r.t_gof_C), " & ", f2(r.t_gof_S), " \\\\")
    end
    d == last(ORDER) || println(io, "\\addlinespace[2pt]")
end
println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
tex = String(take!(io))
mkpath(projectdir("tables", "whitener"))
write(projectdir("tables", "whitener", "whitener-timing.tex"), tex)
paper_tables = joinpath(dirname(projectdir()), "tables")
copied = COPY && isdir(paper_tables)
copied && write(joinpath(paper_tables, "whitener-timing.tex"), tex)
println("wrote ", projectdir("tables", "whitener", "whitener-timing.tex"), copied ? " (+ copy in paper/tables)" : "")
print(tex)
