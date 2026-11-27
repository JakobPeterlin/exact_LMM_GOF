# The joint minimum-p test of the kb07 models (Corollary 5 of the paper): one p-value per model over
# its nondegenerate projected processes (O, O_subj, O_item) and the five finite scales, calibrated by
# the same rotations as the single-process entries of tables/kb07-main.tex (scripts/kb07_tables.jl:
# seed 1, B = n_p − 1, the b-th secondary mark vector is d √r R ξ_b / ‖R ξ_b‖).  F_E is left out: with
# the saturated fixed factorial its statistics are the same in every row, so its column cannot change
# a minimum-p value.
#
#   GOFLMM_PROJECTION=P1 julia +1.12 --project=. scripts/kb07_joint.jl [n_p=1000]
#
# Writes data/exp_pro/applicationR/kb07-joint.csv and checks that the single-process minimum-p values
# computed here reproduce data/exp_pro/applicationR/kb07-tables.csv.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Random, Statistics, LinearAlgebra, SparseArrays, Printf
using GOFLMMSimulations: APPLICATIONS, EFFECTS_CODING, SCALES, load_dataset
include(scriptsdir("exact_lib.jl"))              # xi0_rows, sparse_Z, process_statistics, minp_rule

PROJECTION[] == :P1 || error("run with GOFLMM_PROJECTION=P1 (the tables use the R marks)")
kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
const NP = parse(Int, get(kv, :n_p, "1000"))
const OUT = datadir("exp_pro", "application" * projection_suffix())
mkpath(OUT)

df = load_dataset(:kb07)
contrasts = EFFECTS_CODING[:kb07]
fin = [k for k in eachindex(SCALES) if isfinite(SCALES[k])]

"Joint and single-process minimum-p values of one fit, from the draws of scripts/kb07_tables.jl."
function kb07_joint(fm)
    Random.seed!(1)
    g = gof(projection_model(fm), NP, SCALES; relative=true, processes=false)
    lmm = g.lmm
    N = Int(lmm.N); σ = lmm.σ
    r = N - rank(qr([sparse(lmm.X) sparse_Z(lmm)]))
    RΞ = GOFLMM.project_O(xi0_rows(g), lmm)
    Ry = vec(GOFLMM.project_O(Matrix(lmm.y'), lmm))
    d = norm(Ry) / (σ * sqrt(r))
    E = (d * sqrt(r)) .* RΞ ./ sqrt.(sum(abs2, RΞ; dims=2))
    E[1, :] = Ry ./ σ
    procs = [(2, "O", g.procsO); [(2 + l, "O_" * string(fm.reterms[l].trm.sym), g.procsO_ls[l]) for l in eachindex(g.procsO_ls)]]
    ks_cols = Vector{Float64}[]; cvm_cols = Vector{Float64}[]
    single = Dict{String,Tuple{Float64,Float64}}()
    for (j, lab, proc) in procs
        maximum(abs, g.stats[:, :, j, :]) < 1e-8 && continue        # identically zero paths up to rounding
        ks, cv = process_statistics(E, proc)
        single[lab] = (minp_rule([ks[k] for k in fin])[1], minp_rule([cv[k] for k in fin])[1])
        append!(ks_cols, [ks[k] for k in fin]); append!(cvm_cols, [cv[k] for k in fin])
    end
    used = [lab for (_, lab, _) in procs if haskey(single, lab)]
    return (; KS=minp_rule(ks_cols)[1], CvM=minp_rule(cvm_cols)[1], used, single, r, d)
end

stored = CSV.read(joinpath(OUT, "kb07-tables.csv"), DataFrame)
rows = DataFrame(fit=String[], model=String[], processes=String[], columns=Int[], KS=Float64[], CvM=Float64[])
worst = 0.0
for (label, f) in APPLICATIONS[:kb07], reml in (false, true)
    fitname = reml ? "REML" : "ML"
    fm = fit(MixedModel, f, df; contrasts, REML=reml, progress=false)
    j = kb07_joint(fm)
    for (lab, (ks, cv)) in j.single
        s = filter(x -> x.fit == fitname && x.model == label && x.process == lab && x.weights == "minp" && x.calibration == "exact", stored)
        nrow(s) == 1 || error("no stored row for $fitname, $label, $lab")
        global worst = max(worst, abs(s.KS[1] - ks), abs(s.CvM[1] - cv))
    end
    push!(rows, (fitname, label, join(j.used, "+"), length(j.used) * length(fin), j.KS, j.CvM))
    @printf("%-28s %-4s r = %d, d = %.4f, joint over %-17s (%2d columns): KS %.3f, CvM %.3f\n",
        label, fitname, j.r, j.d, join(j.used, "+"), length(j.used) * length(fin), j.KS, j.CvM)
end
@printf("largest difference between the single-process minimum-p values and the stored table: %.1e\n", worst)
worst < 1e-12 || error("the draws do not reproduce data/exp_pro/application*/kb07-tables.csv")
CSV.write(joinpath(OUT, "kb07-joint.csv"), rows)
println("wrote ", joinpath(OUT, "kb07-joint.csv"))
