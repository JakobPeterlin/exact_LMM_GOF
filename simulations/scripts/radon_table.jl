# The radon table of the restructured paper's supplement (R marks, GOFLMM_PROJECTION=P1): the four
# models of src/application.jl fitted by ML, the Gaussian construction for F and the exact test of
# the O-type processes computed from the same draws by rescaling (as in scripts/kb07_tables.jl),
# B = n_p − 1, the six scales, seed 1.
#
#   GOFLMM_PROJECTION=P1 julia +1.12 --project=. scripts/radon_table.jl [n_p=1000] [copy=0]
#
# Writes data/exp_pro/applicationR/radon-exact.csv and tables/applicationR/radon-four-models.tex
# (and a copy in ../paper/tables/).
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Random, Statistics, LinearAlgebra, SparseArrays, Printf
using GOFLMMSimulations: APPLICATIONS, EFFECTS_CODING, SCALES, weights_label, load_dataset
include(scriptsdir("exact_lib.jl"))

PROJECTION[] == :P1 || error("run with GOFLMM_PROJECTION=P1")
kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
const NP = parse(Int, get(kv, :n_p, "1000"))
const COPY = get(kv, :copy, "1") == "1"
const OUT = datadir("exp_pro", "applicationR"); const TAB = projectdir("tables", "applicationR")
mkpath(OUT); mkpath(TAB)
df = load_dataset(:radon)
fin = [k for k in eachindex(SCALES) if isfinite(SCALES[k])]
labels_w = [weights_label(λ, true) for λ in SCALES]

rows = DataFrame(model=String[], process=String[], weights=String[], calibration=String[], KS=Float64[], CvM=Float64[], degenerate=Bool[])
info = Dict{String,Any}()
for (label, f) in APPLICATIONS[:radon]
    t = @elapsed fm = fit(MixedModel, f, df; progress=false)
    Random.seed!(1)
    g = gof(GOFLMM.LMM_P1(fm), NP, SCALES; relative=true, processes=false)
    lmm = g.lmm
    labels = ["F"; "O"; ["O_" * string(rt.trm.sym) for rt in fm.reterms]]
    N = Int(lmm.N); σ = lmm.σ
    r = N - rank(qr([sparse(lmm.X) sparse_Z(lmm)]))
    Ξ0 = xi0_rows(g); RΞ = GOFLMM.project_O(Ξ0, lmm); Ry = vec(GOFLMM.project_O(Matrix(lmm.y'), lmm))
    d = norm(Ry) / (σ * sqrt(r))
    E = (d * sqrt(r)) .* RΞ ./ sqrt.(sum(abs2, RΞ; dims=2)); E[1, :] = Ry ./ σ
    procs = [(1, "F", nothing); (2, "O", g.procsO); [(2 + l, labels[2+l], g.procsO_ls[l]) for l in eachindex(g.procsO_ls)]]
    for (j, lab, proc) in procs
        degenerate = proc === nothing ? false : maximum(abs, g.stats[:, :, j, :]) < 1e-8
        for (k, w) in enumerate(labels_w)
            push!(rows, (label, lab, w, "gauss", g.p_vals[1, j, k], g.p_vals[2, j, k], degenerate))
        end
        push!(rows, (label, lab, "minp", "gauss", g.p_minp[1, j], g.p_minp[2, j], degenerate))
        proc === nothing && continue
        ks, cv = process_statistics(E, proc)
        for (k, w) in enumerate(labels_w)
            push!(rows, (label, lab, w, "exact", mc_pvalue(ks[k]), mc_pvalue(cv[k]), degenerate))
        end
        push!(rows, (label, lab, "minp", "exact", minp_rule([ks[k] for k in fin])[1], minp_rule([cv[k] for k in fin])[1], degenerate))
    end
    info[label] = (; n=N, r, d, singular=issingular(fm), dof=dof(fm), loglik=loglikelihood(fm))
    @printf("%-24s fit %.1f s: n = %d, r = %d, d = %.4f, singular %s, par. %d, loglik %.1f\n", label, t, N, r, d, issingular(fm), dof(fm), loglikelihood(fm))
end
CSV.write(joinpath(OUT, "radon-exact.csv"), rows)

fmt(x) = @sprintf("%.3f", abs(x) < 5e-4 ? 0.0 : x)
function cell(m, p, w, calib)
    r = filter(x -> x.model == m && x.process == p && x.weights == w && x.calibration == calib, rows)
    nrow(r) == 1 || return "--"
    r.degenerate[1] ? "\\textemdash" : fmt(r.KS[1]) * " / " * fmt(r.CvM[1])
end
models = first.(APPLICATIONS[:radon])
io = IOBuffer()
println(io, "\\begin{table}[htbp]\n\\centering\\small\\setlength{\\tabcolsep}{3pt}")
println(io, "\\caption{Goodness-of-fit \$p\$-values (KS / CvM, \$B=$(NP - 1)\$, ML fits) of the data set \\texttt{radon}, \$n=12\\,448\$, with indicator weights (\$\\lambda=\\infty\$) and with the data-driven scale (minimum-\$p\$ rule over \$\\lambda=c/I\$, \$c\\in\\{1,2,10,100,1000\\}\$): the Gaussian construction for \$F\$ and the exact test of Theorem~\\ref{M-thm:exact-main} of the paper for the \$O\$-type processes. The radial factors \$d\$ of the four models are " * join([@sprintf("%.3f", info[m].d) for m in models], ", ") * ".}")
println(io, "\\label{tab:application-radon}")
println(io, "\\begin{tabular}{llcccc}\n\\toprule")
println(io, "model & weights & \$F\$ & \$O\$ & \$O_{\\mathrm{county}}\$ & \$O_{\\mathrm{state}}\$ \\\\\n\\midrule")
for (i, m) in enumerate(models)
    for (j, w) in enumerate(("indicator", "minp"))
        cells = [cell(m, "F", w, "gauss"), cell(m, "O", w, "exact"), cell(m, "O_county", w, "exact"), cell(m, "O_state", w, "exact")]
        println(io, j == 1 ? "\\multirow{2}{*}{$m}" : "", " & ", w == "indicator" ? "\$\\lambda=\\infty\$" : "data-driven", " & ", join(cells, " & "), " \\\\")
    end
    i < length(models) && println(io, "\\midrule")
end
println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
tex = String(take!(io))
write(joinpath(TAB, "radon-four-models.tex"), tex)
paper_tables = joinpath(dirname(projectdir()), "tables")
copied = COPY && isdir(paper_tables); copied && write(joinpath(paper_tables, "radon-four-models.tex"), tex)
println("wrote ", joinpath(TAB, "radon-four-models.tex"), copied ? " (+ copy in paper/tables)" : "")
print(tex)
show(filter(r -> r.weights in ("indicator", "minp") && r.process != "F", rows); allrows=true, allcols=true, truncate=0); println()
