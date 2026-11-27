# Table S-localisation and the family-wise / joint-test table of paper 1 from the per-replicate p-values of the
# exact1 study (data/sims/<root>/**/*.jld2): the joint behaviour of the factor-specific exact tests with a
# sequential reading (nested and crossed designs), and for every design the family-wise rates and, when the run
# computed them (root=exact1j), the joint minimum-p tests over the processes.
#   julia +1.12 --project=. scripts/exact1_localisation.jl [root=exact1] [copy=1]
using DrWatson
@quickactivate "GOFLMMSimulations"
using DataFrames, Printf, Statistics
kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
haskey(kv, :root) && (ENV["EXACT1_ROOT"] = kv[:root])
const COPY = get(kv, :copy, "1") == "1"
include(joinpath(@__DIR__, "exact1_lib.jl"))
pv, rp = collect_exact1()
nrow(pv) == 0 && error("no raw results under ", exact1_root())
for c in (:design, :law, :hypothesis, :process, :calibration, :statistic, :weights); pv[!, c] = string.(pv[!, c]); end
const α = 0.05
tabdir = projectdir("tables", "exact1"); mkpath(tabdir)
const PAPER = normpath(joinpath(dirname(projectdir()), "tables"))
function out(name, s); write(joinpath(tabdir, name), s); COPY && isdir(PAPER) && write(joinpath(PAPER, name), s); println("wrote ", name); end
f3(x) = isnan(x) ? "--" : replace(@sprintf("%.3f", x), r"^0\." => ".")
HLAB = Dict("H0" => "\$H_0\$", "fixed" => "\$x_1^2\$", "slope1" => "slope 1", "slope2" => "slope 2", "slopes" => "slopes 1, 2",
    "fixed_slope1" => "\$x_1^2\$, slope 1", "omit2" => "level 2", "omit3" => "level 3")
DLAB = Dict("single" => "single-level", "nested" => "nested", "crossed" => "crossed", "finite" => "five-centre", "three" => "three-level")
# decisions per replicate (exact calibration, CvM, Gaussian errors, the main designs): one row per
# (design, hypothesis, n, weights, rep), one column per process
d0 = filter(x -> x.law == "gauss" && x.calibration == "exact" && x.statistic == "CvM" && x.weights in ("indicator", "minp") && !endswith(x.design, "_int"), pv)
dec = unstack(select(d0, :design, :hypothesis, :n, :rep, :weights, :process, :p), :process, :p)
has(sub, c) = c in names(sub) && !all(ismissing, sub[!, c])
rej(sub, c) = has(sub, c) ? coalesce.(sub[!, c] .<= α, false) : falses(nrow(sub))
correct(h) = h == "slope1" ? ["O_1"] : h == "slope2" ? ["O_2"] : h == "slopes" ? ["O_1", "O_2"] : h == "fixed_slope1" ? ["O_1"] : String[]
function locrow(sub, h)
    levs = [c for c in ("O_1", "O_2", "O_3") if has(sub, c)]
    corr = filter(in(levs), correct(h)); wrong = setdiff(levs, corr)
    anyl = isempty(levs) ? falses(nrow(sub)) : reduce(.|, [rej(sub, c) for c in levs])
    corrany = isempty(corr) ? falses(nrow(sub)) : reduce(.|, [rej(sub, c) for c in corr])
    wrongany = isempty(wrong) ? falses(nrow(sub)) : reduce(.|, [rej(sub, c) for c in wrong])
    both = length(levs) >= 2 ? reduce(.&, [rej(sub, c) for c in levs[1:2]]) : falses(nrow(sub))
    F = rej(sub, "F"); O = rej(sub, "O")
    (any=mean(anyl), corr=mean(corrany .& .!wrongany), wrong=mean(wrongany .& .!corrany), both=mean(both),
     F=mean(F), Oc=mean(.!F .& O .& corrany), Ow=mean(.!F .& O .& .!corrany .& wrongany), none=mean(.!F .& .!O), reps=nrow(sub))
end
ns = sort(unique(dec.n))
reps = maximum(combine(groupby(dec, [:design, :hypothesis, :n, :weights]), nrow => :k).k)

# 1. localisation (nested and crossed designs)
io = IOBuffer()
println(io, "\\begin{table}[htbp]\\centering\\scriptsize\\setlength{\\tabcolsep}{1.6pt}")
println(io, "\\caption{Localisation in the nested and crossed designs with the exact tests (CvM, \$\\alpha=0.05\$, ", reps, " replicates per cell, ML fits, \$B=999\$), with indicator weights (I) and the minimum-\$p\$ rule (D); the hypotheses are \$H_0\$, the omitted fixed term \$x_1^2\$, the omitted random slopes of factor 1, of factor 2 and of both factors, and the omitted factor 2. Joint decisions of the factor-specific tests: ``any'' is the share of replicates in which at least one \$O_l\$ rejects; ``corr.'' the share in which a correct factor rejects and no wrong factor does; ``wrong'' the share in which a wrong factor rejects and no correct factor does; ``both'' the share in which both factors reject. The correct factor is the one whose random slope is omitted from the fit: factor 1 (subjects) under ``slope 1'', factor 2 (centres or items) under ``slope 2'', both under ``slopes 1, 2'' (where every factor is correct, so ``wrong'' is 0); under \$H_0\$, under the omitted \$x_1^2\$ and under the omitted factor 2 (where only \$O_1\$ exists) no factor is correct and every factor-specific rejection counts as wrong. Sequential reading: \$F_E\$ rejects (whatever the \$O\$ tests do); otherwise \$O\$ rejects and a correct \$O_l\$ rejects (``\$O\$,c''); otherwise \$O\$ rejects and a wrong \$O_l\$ rejects (``\$O\$,w''); neither \$F_E\$ nor \$O\$ rejects (``none''); the remainder, \$O\$ rejecting without any \$O_l\$, is omitted. Leading zeros are omitted.}")
println(io, "\\label{tab:localisation}")
println(io, "\\begin{tabular}{@{}lr rrrr rrrr rrrr rrrr@{}}\\toprule")
println(io, " & & \\multicolumn{8}{c}{factor-specific rejections} & \\multicolumn{8}{c}{sequential reading} \\\\")
println(io, "\\cmidrule(lr){3-10}\\cmidrule(lr){11-18}")
println(io, " & & \\multicolumn{4}{c}{I} & \\multicolumn{4}{c}{D} & \\multicolumn{4}{c}{I} & \\multicolumn{4}{c}{D} \\\\")
println(io, "\\cmidrule(lr){3-6}\\cmidrule(lr){7-10}\\cmidrule(lr){11-14}\\cmidrule(lr){15-18}")
println(io, "hypothesis & \$n\$ & any & corr. & wrong & both & any & corr. & wrong & both & \$F_E\$ & \$O\$,c & \$O\$,w & none & \$F_E\$ & \$O\$,c & \$O\$,w & none \\\\\\midrule")
for (k, d) in enumerate(("nested", "crossed"))
    k > 1 && println(io, "\\midrule")
    println(io, "\\multicolumn{18}{@{}l}{\\textit{", d, " design}} \\\\[1pt]")
    hs = ["H0", "fixed", "slope1", "slope2", "slopes", "omit2"]
    for (hi, h) in enumerate(hs)
        rows = [(n, locrow(filter(x -> x.design == d && x.hypothesis == h && x.n == n && x.weights == "indicator", dec), h),
                    locrow(filter(x -> x.design == d && x.hypothesis == h && x.n == n && x.weights == "minp", dec), h)) for n in ns]
        for (i, (n, I, D)) in enumerate(rows)
            lead = i == 1 ? "\\multirow{$(length(rows))}{*}{$(HLAB[h])}" : ""
            println(io, lead, " & ", n, " & ", join(f3.([I.any, I.corr, I.wrong, I.both, D.any, D.corr, D.wrong, D.both, I.F, I.Oc, I.Ow, I.none, D.F, D.Oc, D.Ow, D.none]), " & "), " \\\\")
        end
        hi < length(hs) && println(io, "\\addlinespace[1.5pt]")
    end
end
println(io, "\\bottomrule\\end{tabular}\\end{table}")
out("localisation.tex", String(take!(io)))

# 2. family-wise rates and the joint minimum-p tests (every design)
hasjoint = any(startswith.(unique(pv.process), "joint"))
function fam(sub)
    levs = [c for c in ("O_1", "O_2", "O_3") if has(sub, c)]
    some = isempty(levs) ? falses(nrow(sub)) : reduce(.|, [rej(sub, c) for c in levs])
    anyp = reduce(.|, [rej(sub, c) for c in ["F", "O", levs...] if has(sub, c)])
    (some=mean(some), any=mean(anyp))
end
jrate(d, h, n, proc, w) = (x = filter(y -> y.design == d && y.hypothesis == h && y.n == n && y.weights == w && y.process == proc, d0); isempty(x) ? NaN : mean(x.p .<= α))
io = IOBuffer()
println(io, "\\begingroup\\scriptsize\\setlength{\\tabcolsep}{2.5pt}\\setlength{\\LTcapwidth}{\\textwidth}")
cap = "Family-wise rejection of the exact tests (CvM, \$\\alpha=0.05\$, " * string(reps) * " replicates per cell): the share of replicates in which some factor-specific test rejects (some \$O_l\$) and in which some test among \$F_E\$, \$O_E\$ and the \$O_l\$ rejects (any), with indicator weights (I) and the minimum-\$p\$ rule (D)" *
      (hasjoint ? ", and the rejection rates of the joint minimum-\$p\$ tests over the projected processes (\$O\$-joint) and over all processes including \$F_E\$ (all-joint), formed from the processes' indicator-weight columns (I) or from the processes and the five finite scales jointly (D) and calibrated by the same draws (Theorem~\\ref{M-thm:exact-main} of the paper)" : "") *
      ". Under \$H_0\$ the entries are sizes, under the alternatives powers; the single-level design has \$O_1=O\$."
println(io, "\\begin{longtable}{@{}llr", "r"^(hasjoint ? 8 : 4), "@{}}")
println(io, "\\caption{", cap, "}\\label{tab:joint}\\\\")
head = hasjoint ?
    " & & & \\multicolumn{2}{c}{some \$O_l\$} & \\multicolumn{2}{c}{any} & \\multicolumn{2}{c}{\$O\$-joint} & \\multicolumn{2}{c}{all-joint} \\\\\n\\cmidrule(lr){4-5}\\cmidrule(lr){6-7}\\cmidrule(lr){8-9}\\cmidrule(lr){10-11}\ndesign & omitted & \$n\$ & I & D & I & D & I & D & I & D \\\\\\midrule" :
    " & & & \\multicolumn{2}{c}{some \$O_l\$} & \\multicolumn{2}{c}{any} \\\\\n\\cmidrule(lr){4-5}\\cmidrule(lr){6-7}\ndesign & omitted & \$n\$ & I & D & I & D \\\\\\midrule"
println(io, "\\toprule\n", head, "\n\\endfirsthead")
println(io, "\\caption[]{(continued)}\\\\\\toprule\n", head, "\n\\endhead")
println(io, "\\bottomrule\\endfoot")
for (k, d) in enumerate(("single", "nested", "crossed", "finite", "three"))
    hs = filter(h -> any((dec.design .== d) .& (dec.hypothesis .== h)), ["H0", "fixed", "slope1", "slope2", "slopes", "fixed_slope1", "omit2", "omit3"])
    k > 1 && println(io, "\\addlinespace[2pt]")
    firstd = true
    for h in hs
        firsth = true
        for n in ns
            subI = filter(x -> x.design == d && x.hypothesis == h && x.n == n && x.weights == "indicator", dec)
            subD = filter(x -> x.design == d && x.hypothesis == h && x.n == n && x.weights == "minp", dec)
            isempty(subI) && continue
            fI = fam(subI); fD = fam(subD)
            cells = [fI.some, fD.some, fI.any, fD.any]
            hasjoint && append!(cells, [jrate(d, h, n, "jointO", "indicator"), jrate(d, h, n, "jointO", "minp"), jrate(d, h, n, "joint", "indicator"), jrate(d, h, n, "joint", "minp")])
            println(io, firstd ? DLAB[d] : "", " & ", firsth ? (h == "H0" ? "nothing (\$H_0\$)" : HLAB[h]) : "", " & ", n, " & ", join(f3.(cells), " & "), " \\\\")
            firstd = false; firsth = false
        end
    end
end
println(io, "\\end{longtable}\\endgroup")
out("joint.tex", String(take!(io)))
println("joint columns: ", hasjoint)
