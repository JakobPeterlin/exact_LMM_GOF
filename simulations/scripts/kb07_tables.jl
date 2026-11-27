# The kb07 tables of the restructured paper (R marks, GOFLMM_PROJECTION=P1): for every model of the
# kb07 sequence (src/application.jl), fitted by ML and by REML, the package's test with the Gaussian
# secondary processes (B = n_p − 1, the six scales, seed 1 as in scripts/application.jl) and the exact
# test of the O-type processes computed from the same draws by rescaling (Theorem 8 of the paper:
# the b-th secondary mark vector R ξ_b is replaced by d √r R ξ_b / ‖R ξ_b‖, the observed marks R y / σ̂
# have the same length, r = n − rank[X, Z] by a sparse QR).
#
#   GOFLMM_PROJECTION=P1 julia +1.12 --project=. scripts/kb07_tables.jl [n_p=1000] [copy=0]
#
# Writes data/exp_pro/applicationR/kb07-tables.csv (all p-values) and the tables
#   tables/applicationR/kb07-main.tex      ML: F with the Gaussian construction, O-type exact (the paper's table)
#   tables/applicationR/kb07-gaussian.tex  ML: Gaussian and exact p-values of the O-type processes side by side
#   tables/applicationR/kb07-reml.tex      REML: as the main table
# and copies of the three in ../paper/tables/ (copy=0 leaves them alone).
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Random, Statistics, LinearAlgebra, SparseArrays, Printf, Dates
using GOFLMMSimulations: APPLICATIONS, EFFECTS_CODING, SCALES, weights_label, weights_rank, load_dataset
include(scriptsdir("exact_lib.jl"))              # xi0_rows, sparse_Z, process_statistics, mc_pvalue, minp_rule

PROJECTION[] == :P1 || error("run with GOFLMM_PROJECTION=P1 (the tables use the R marks)")
kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
const NP = parse(Int, get(kv, :n_p, "1000"))
const COPY = get(kv, :copy, "1") == "1"
const OUT = datadir("exp_pro", "application" * projection_suffix())   # the folder of the run (R, RS)
const TAB = projectdir("tables", "application" * projection_suffix())
mkpath(OUT); mkpath(TAB)

df = load_dataset(:kb07)
contrasts = EFFECTS_CODING[:kb07]
fin = [k for k in eachindex(SCALES) if isfinite(SCALES[k])]
labels_w = [weights_label(λ, true) for λ in SCALES]

"The p-values of one fit: the package's Gaussian ones for every process and the exact ones for the O-type processes."
function kb07_pvalues(fm, label, fitname)
    Random.seed!(1)                                             # the draws of scripts/application.jl
    g = gof(projection_model(fm), NP, SCALES; relative=true, processes=false)       # LMM_P1 with the whitener from GOFLMM_WHITENING
    lmm = g.lmm
    labels = ["F"; "O"; ["O_" * string(rt.trm.sym) for rt in fm.reterms]]
    N = Int(lmm.N); σ = lmm.σ
    r = N - rank(qr([sparse(lmm.X) sparse_Z(lmm)]))
    Ξ0 = xi0_rows(g)
    RΞ = GOFLMM.project_O(Ξ0, lmm)
    Ry = vec(GOFLMM.project_O(Matrix(lmm.y'), lmm))
    d = norm(Ry) / (σ * sqrt(r))
    E = (d * sqrt(r)) .* RΞ ./ sqrt.(sum(abs2, RΞ; dims=2))
    E[1, :] = Ry ./ σ
    rows = DataFrame(fit=String[], model=String[], process=String[], weights=String[], calibration=String[],
        KS=Float64[], CvM=Float64[], degenerate=Bool[])
    procs = [(1, "F", nothing); (2, "O", g.procsO); [(2 + l, labels[2+l], g.procsO_ls[l]) for l in eachindex(g.procsO_ls)]]
    for (j, lab, proc) in procs
        degenerate = proc === nothing ? false : maximum(abs, g.stats[:, :, j, :]) < 1e-8   # identically zero paths up to rounding
        for (k, w) in enumerate(labels_w)
            push!(rows, (fitname, label, lab, w, "gauss", g.p_vals[1, j, k], g.p_vals[2, j, k], degenerate))
        end
        push!(rows, (fitname, label, lab, "minp", "gauss", g.p_minp[1, j], g.p_minp[2, j], degenerate))
        proc === nothing && continue
        ks, cv = process_statistics(E, proc)
        for (k, w) in enumerate(labels_w)
            push!(rows, (fitname, label, lab, w, "exact", mc_pvalue(ks[k]), mc_pvalue(cv[k]), degenerate))
        end
        push!(rows, (fitname, label, lab, "minp", "exact", minp_rule([ks[k] for k in fin])[1], minp_rule([cv[k] for k in fin])[1], degenerate))
    end
    return rows, (; n=N, r, d, rank_XZ=N - r, singular=issingular(fm), dof=dof(fm))
end

all_rows = DataFrame[]
info = Dict{Tuple{String,String},Any}()
for (label, f) in APPLICATIONS[:kb07], reml in (false, true)
    fitname = reml ? "REML" : "ML"
    t = @elapsed fm = fit(MixedModel, f, df; contrasts, REML=reml, progress=false)
    rows, s = kb07_pvalues(fm, label, fitname)
    push!(all_rows, rows)
    info[(label, fitname)] = s
    @printf("%-28s %-4s fit %.1f s: n = %d, r = %d, d = %.4f, singular %s, par. %d\n", label, fitname, t, s.n, s.r, s.d, s.singular, s.dof)
end
pv = reduce(vcat, all_rows)
CSV.write(joinpath(OUT, "kb07-tables.csv"), pv)
CSV.write(joinpath(OUT, "kb07-fits.csv"), DataFrame([(model=k[1], fit=k[2], v...) for (k, v) in info]))

## ---------------------------------------------------------------- tables

models = first.(APPLICATIONS[:kb07])
procs = ["F", "O", "O_subj", "O_item"]
fmt3(x) = @sprintf("%.3f", abs(x) < 5e-4 ? 0.0 : x)
short(m) = replace(m, "item slopes, all factors" => "item slopes (three main effects)", "subject and item slopes" => "subject and item slopes (precedent)", "item slope" => "item slope (precedent)")
cap(m) = uppercasefirst(short(m))
function cell(fitname, m, p, w, calib)
    r = filter(x -> x.fit == fitname && x.model == m && x.process == p && x.weights == w && x.calibration == calib, pv)
    nrow(r) == 1 || return "--"
    r.degenerate[1] ? "\\textemdash" : fmt3(r.KS[1]) * "/" * fmt3(r.CvM[1])
end
function write_table(name, tex)
    write(joinpath(TAB, name), tex)
    paper_tables = joinpath(dirname(projectdir()), "tables")
    copied = COPY && isdir(paper_tables)
    copied && write(joinpath(paper_tables, name), tex)
    println("wrote ", joinpath(TAB, name), copied ? " (+ copy in paper/tables)" : "")
end

# the paper's table (ML) and the REML table: F Gaussian, O-type exact
for (fitname, file, caption, lab) in (
        ("ML", "kb07-main.tex", "Goodness-of-fit \$p\$-values for \\texttt{kb07} (Kolmogorov--Smirnov/Cram\\'er--von Mises, \$B=$(NP - 1)\$, ML fits): Gaussian draws for \$F\$ and the exact test of Theorem~\\ref{thm:exact-main} for the projected processes, computed from the same draws. I denotes indicator weights and D the minimum-\$p\$ rule; par.\\ is the number of fitted parameters; the Monte Carlo standard error of a \$p\$-value is at most 0.016. The primary \$p\$-value of a model is the CvM entry of its D row (Section~\\ref{sec:procedure}).", "tab:kb07-main"),
        ("REML", "kb07-reml.tex", "Goodness-of-fit \$p\$-values for \\texttt{kb07} with REML fits (Kolmogorov--Smirnov/Cram\\'er--von Mises, \$B=$(NP - 1)\$, the same secondary draws as the ML analysis): Gaussian draws for \$F\$ and the exact test for the projected processes. I denotes indicator weights and D the minimum-\$p\$ rule.", "tab:kb07-reml"))
    io = IOBuffer()
    println(io, "\\begin{table}[tb]\n\\centering")
    println(io, "\\caption{", caption, "}")
    println(io, "\\label{", lab, "}\n\\footnotesize\n\\setlength{\\tabcolsep}{3pt}")
    println(io, "\\begin{tabular}{@{}llrcccc@{}}\n\\toprule")
    println(io, "Model & Weights & par. & \$F^{\\dagger}\$ & \$O\$ & \$O_{\\mathrm{subj}}\$ & \$O_{\\mathrm{item}}\$ \\\\\n\\midrule")
    for (i, m) in enumerate(models)
        for (j, w) in enumerate(["indicator", "minp"])
            cells = ["\\textcolor{gray}{" * cell(fitname, m, "F", w, "gauss") * "}"; [cell(fitname, m, p, w, "exact") for p in procs[2:end]]]
            println(io, j == 1 ? cap(m) : "", " & ", w == "indicator" ? "I" : "D", " & ", j == 1 ? string(info[(m, fitname)].dof) : "", " & ", join(cells, " & "), " \\\\")
        end
        i < length(models) && println(io, "\\addlinespace[2pt]")
    end
    println(io, "\\bottomrule\n\\end{tabular}")
    println(io, "\\par\\smallskip\\begin{minipage}{\\linewidth}\\footnotesize")
    println(io, "\$^{\\dagger}\$With the saturated fixed part there is no fixed-part departure for \$F\$ to detect: its weight vectors lie in \$\\operatorname{col}(\\bm X)\$, so that given the fitted information the \$F\$ path is a deterministic offset and these \$p\$-values, printed in grey, carry no information. Dashes denote identically zero factor-specific processes: the maximal random factorial spans all grouping-level by factor-cell indicators.")
    println(io, "\\end{minipage}\n\\end{table}")
    write_table(file, String(take!(io)))
end

# the supplement's comparison: Gaussian (G) and exact (E) p-values of the O-type processes, ML fits
let io = IOBuffer()
    println(io, "\\begin{table}[htbp]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{2.5pt}")
    println(io, "\\caption{Gaussian (G) and exact (E) \$p\$-values of the projected processes for the \\texttt{kb07} models (KS/CvM, \$B=$(NP - 1)\$, ML fits, the same draws): G uses the secondary marks \$\\bm R\\bm\\xi_b\$, E their rescaling \$d\\sqrt r\\,\\bm R\\bm\\xi_b/\\|\\bm R\\bm\\xi_b\\|\$ of Theorem~\\ref{M-thm:exact-main} of the paper. I denotes indicator weights and D the minimum-\$p\$ rule; \$d\$ is the radial factor of the model.}")
    println(io, "\\label{tab:kb07-gaussian}")
    println(io, "\\begin{tabular}{@{}llc", "cc"^3, "@{}}\n\\toprule")
    println(io, " & & & \\multicolumn{2}{c}{\$O\$} & \\multicolumn{2}{c}{\$O_{\\mathrm{subj}}\$} & \\multicolumn{2}{c}{\$O_{\\mathrm{item}}\$} \\\\")
    println(io, "\\cmidrule(lr){4-5}\\cmidrule(lr){6-7}\\cmidrule(lr){8-9}")
    println(io, "Model & Weights & \$d\$ & G & E & G & E & G & E \\\\\n\\midrule")
    for (i, m) in enumerate(models)
        for (j, w) in enumerate(["indicator", "minp"])
            cells = String[]
            for p in procs[2:end], calib in ("gauss", "exact")
                push!(cells, cell("ML", m, p, w, calib))
            end
            println(io, j == 1 ? cap(m) : "", " & ", w == "indicator" ? "I" : "D", " & ", j == 1 ? @sprintf("%.3f", info[(m, "ML")].d) : "", " & ", join(cells, " & "), " \\\\")
        end
        i < length(models) && println(io, "\\addlinespace[2pt]")
    end
    println(io, "\\bottomrule\n\\end{tabular}\n\\end{table}")
    write_table("kb07-gaussian.tex", String(take!(io)))
end

println("\n== ML, indicator weights and min-p (G = Gaussian, E = exact)")
show(filter(r -> r.fit == "ML" && r.weights in ("indicator", "minp"), pv); allrows=true, allcols=true, truncate=0)
println()
ml = filter(r -> r.fit == "ML" && r.process != "F" && !r.degenerate, pv)
g = filter(r -> r.calibration == "gauss", ml); e = filter(r -> r.calibration == "exact", ml)
m = innerjoin(select(g, :model, :process, :weights, :KS => :KS_G, :CvM => :CvM_G), select(e, :model, :process, :weights, :KS => :KS_E, :CvM => :CvM_E); on=[:model, :process, :weights])
@printf("ML, all scale columns: %d nondegenerate O-type cells, max |p_E − p_G| = %.4f (KS) %.4f (CvM)\n", nrow(m), maximum(abs.(m.KS_E .- m.KS_G)), maximum(abs.(m.CvM_E .- m.CvM_G)))
