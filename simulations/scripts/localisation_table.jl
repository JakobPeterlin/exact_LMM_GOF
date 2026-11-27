# Localisation rates of the joint F / O / O_l decisions in the main study (no new simulation): a
# table from data/exp_pro/extraA/localisation.csv, the output of the `localise` study of
# scripts/extraA.jl (function `localisation` in scripts/extraA_lib.jl, CvM statistic, α = 0.05).
#
#   julia +1.12 --project=. scripts/localisation_table.jl
#
# Writes tables/round2/localisation.{tex,csv} and a copy of the table in ../paper/tables/.
using DrWatson
@quickactivate "GOFLMMSimulations"
using DataFrames, CSV, Printf
using GOFLMMSimulations: projection_suffix

src = datadir("exp_pro", "extraA" * projection_suffix(), "localisation.csv")
df = CSV.read(src, DataFrame)
designs = ["nested", "crossed"]
hyps = ["H0", "fixed", "slope1", "slope2", "slopes", "omit2"]
ns = [1000, 4000, 16000]
ws = ["indicator", "minp"]
sub = filter(r -> r.design in designs && r.hypothesis in hyps && r.n in ns && r.weights in ws, df)
sub.seq_O_only = sub.seq_random .- sub.seq_level_correct .- sub.seq_level_wrong
tabdir = projectdir("tables", "round2" * projection_suffix())
mkpath(tabdir)
CSV.write(joinpath(tabdir, "localisation.csv"), select(sub, :design, :hypothesis, :n, :weights, :reps, :F, :O, :O1, :O2,
    :anyOl, :correct_only, :wrong_only, :several, :seq_fixed, :seq_level_correct, :seq_level_wrong, :seq_O_only, :seq_none))

hl = Dict("H0" => "\$H_0\$", "fixed" => "\$x_1^2\$", "slope1" => "slope 1", "slope2" => "slope 2", "slopes" => "slopes 1, 2", "omit2" => "level 2")
f3s(x) = replace(@sprintf("%.3f", x), r"^0\." => ".")
reps = maximum(sub.reps)
row(d, h, n, w) = (r = filter(x -> x.design == d && x.hypothesis == h && x.n == n && x.weights == w, sub); nrow(r) == 1 ? r[1, :] : nothing)

io = IOBuffer()
println(io, "\\begin{table}[htbp]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{1.6pt}")
println(io, "\\caption{Localisation in the nested and crossed designs of the main study (CvM statistic, \$\\alpha=0.05\$, $reps replicates " *
            "per cell, ML fits, \$B=999\$), with indicator weights (I) and the minimum-\$p\$ rule (D); the hypotheses are " *
            "\$H_0\$, the omitted fixed term \$x_1^2\$, the omitted random slopes of factor 1, of factor 2 and of both factors, and the omitted factor 2. Joint " *
            "decisions of the factor-specific tests: ``any'' is the share of replicates in which at least one \$O_l\$ rejects; " *
            "``corr.'' the share in which a correct factor rejects and no wrong factor does; ``wrong'' the share in which a wrong " *
            "factor rejects and no correct factor does; ``both'' the share in which both factors reject. The correct factor is the " *
            "factor whose random slope is omitted from the fit: factor 1 (subjects) under ``slope 1'', factor 2 (centres or items) " *
            "under ``slope 2'', both under ``slopes 1, 2'' (where every factor is correct, so ``wrong'' is 0); under \$H_0\$, under the " *
            "omitted fixed term \$x_1^2\$ and under the omitted factor 2 (where only \$O_1\$ exists) no factor is correct and every " *
            "factor-specific rejection counts as wrong. Sequential reading: \$F\$ rejects (whatever the \$O\$ tests do); otherwise " *
            "\$O\$ rejects and a correct \$O_l\$ rejects (``\$O\$,c''); otherwise \$O\$ rejects and a wrong \$O_l\$ rejects " *
            "(``\$O\$,w''); neither \$F\$ nor \$O\$ rejects (``none''); the remainder, \$O\$ rejecting without any \$O_l\$, is " *
            "omitted. Leading zeros are omitted.}")
println(io, "\\label{tab:localisation}")
println(io, "\\begin{tabular}{@{}lr rrrr rrrr rrrr rrrr@{}}\n\\toprule")
println(io, " & & \\multicolumn{8}{c}{factor-specific rejections} & \\multicolumn{8}{c}{sequential reading} \\\\")
println(io, "\\cmidrule(lr){3-10}\\cmidrule(lr){11-18}")
println(io, " & & \\multicolumn{4}{c}{I} & \\multicolumn{4}{c}{D} & \\multicolumn{4}{c}{I} & \\multicolumn{4}{c}{D} \\\\")
println(io, "\\cmidrule(lr){3-6}\\cmidrule(lr){7-10}\\cmidrule(lr){11-14}\\cmidrule(lr){15-18}")
println(io, "hypothesis & \$n\$ & any & corr. & wrong & both & any & corr. & wrong & both & " *
            "\$F\$ & \$O\$,c & \$O\$,w & none & \$F\$ & \$O\$,c & \$O\$,w & none \\\\\n\\midrule")
for (i, d) in enumerate(designs)
    println(io, "\\multicolumn{18}{@{}l}{\\textit{$d design}} \\\\[1pt]")
    for (j, h) in enumerate(hyps), (k, n) in enumerate(ns)
        cells = String[]
        for w in ws
            r = row(d, h, n, w)
            append!(cells, r === nothing ? fill("--", 4) : f3s.([r.anyOl, r.correct_only, r.wrong_only, r.several]))
        end
        for w in ws
            r = row(d, h, n, w)
            append!(cells, r === nothing ? fill("--", 4) : f3s.([r.seq_fixed, r.seq_level_correct, r.seq_level_wrong, r.seq_none]))
        end
        hl_ = k == 1 ? "\\multirow{$(length(ns))}{*}{$(hl[h])}" : ""
        println(io, hl_, " & ", n, " & ", join(cells, " & "), " \\\\")
        (k == length(ns) && j < length(hyps)) && println(io, "\\addlinespace[1.5pt]")
    end
    i < length(designs) && println(io, "\\midrule")
end
println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
tex = String(take!(io))
write(joinpath(tabdir, "localisation.tex"), tex)
paper_tables = joinpath(dirname(projectdir()), "tables")
isdir(paper_tables) && write(joinpath(paper_tables, "localisation.tex"), tex)
show(select(sub, :design, :hypothesis, :n, :weights, :anyOl, :correct_only, :wrong_only, :several, :seq_fixed, :seq_level_correct, :seq_level_wrong, :seq_O_only, :seq_none); allrows=true, allcols=true)
println("\nwrote ", joinpath(tabdir, "localisation.tex"), isdir(paper_tables) ? " (+ copy in paper/tables)" : "")
