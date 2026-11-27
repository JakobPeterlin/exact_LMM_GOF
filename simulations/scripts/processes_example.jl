# The illustration of Section 2 of the paper: the four processes (F, O, O_1, O_2) of two simulated
# data sets of the nested design, the first replicate of the main study (its seed) at n = 4000 (argument n=),
# with indicator weights: one data set with a quadratic mean term omitted from the fit, one with
# the cluster slope omitted. Black: the observed process; grey: the pointwise 2.5% and 97.5%
# quantiles of the B = 999 secondary processes, the Gaussian draws for F and the exact draws
# (the same draws rescaled to the observed residual length) for the O-type processes.
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 --project=. scripts/processes_example.jl [n=4000] [copy=0]
#
# Writes plots/paperRS/processes-example.pdf and (copy=1, the default) ../paper1/figures/processes-example.pdf,
# and prints the indicator-weight p-values quoted in the caption.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, Statistics, LinearAlgebra, Random, Printf
using CairoMakie, AlgebraOfGraphics, LaTeXStrings
using GOFLMMSimulations: build_scenario, replicate_seed, process_labels, projection_model, DEFAULT_EFFECTS, projection_suffix
using GOFLMM: paper_lmm, redraw!
include(srcdir("plots.jl"))

kv = Dict(Symbol(k) => parse(Int, v) for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='))
copy_to_paper = get(kv, :copy, 1) == 1

const PAPER_SEED = 20260925                 # src/configs.jl, configuration "paper"
const DESIGN, REP, N_P = :nested, 1, 1000
const N = get(kv, :n, 4000)
const ROWS = ["fixed" => :fixed, "slope2" => :slope2]
const ROW_TITLES = ["fixed" => L"\text{(a) }x_1^2\text{ omitted}", "slope2" => "(b) centre slope omitted"]

"Mark vectors of indicator-weight paths at distinct thresholds: e_(i) = sqrt(N) (W(i) - W(i-1))."
marks_from_paths(W) = sqrt(size(W, 1)) .* diff(vcat(zeros(1, size(W, 2)), W); dims=1)

results = DataFrame(row=String[], process=String[], calibration=String[], KS=Float64[], CvM=Float64[])
frames = DataFrame[]
ratios = Float64[]
for (row, hyp) in ROWS
    sc = build_scenario(DESIGN, hyp, N, DEFAULT_EFFECTS)
    lmd = paper_lmm(sc.levels, N, sc.β, sc.σ; mfit=sc.mfit)
    Random.seed!(replicate_seed(PAPER_SEED, DESIGN, N, REP))
    redraw!(lmd, sc.levels)                                   # the first data set of the main study
    fm = GOFLMM.fit(lmd; REML=false, progress=false)
    lmm = projection_model(fm; projection=:P1, whitening=:symmetric)
    labels = process_labels(fm)
    Random.seed!(1)
    g = gof(lmm, N_P, [Inf]; relative=true, processes=true)
    procs = [g.procsF, g.procsO, g.procsO_ls...]
    length(unique(procs[2].y)) == N || error("tied ordering values: the path-based statistics assume distinct thresholds")
    for (j, (pr, lab)) in enumerate(zip(procs, labels))
        W = Matrix(GOFLMM.paths(pr, 1))                       # N × n_p, rows at the sorted thresholds, column 1 observed
        ks = vec(maximum(abs, W; dims=1)); cvm = vec(sqrt.(mean(abs2, W; dims=1)))
        pg = (count(>=(ks[1]), ks) / N_P, count(>=(cvm[1]), cvm) / N_P)
        abs(pg[1] - g.p_vals[1, j, 1]) < 1e-12 && abs(pg[2] - g.p_vals[2, j, 1]) < 1e-12 ||
            error("path statistics do not reproduce the package's p-values for $lab: $pg vs $(g.p_vals[:, j, 1])")
        push!(results, (row, lab, "Gaussian", pg[1], pg[2]))
        if lab != "F"                                         # exact draws: rescale every secondary path to the observed length
            norms = vec(sqrt.(sum(abs2, marks_from_paths(W); dims=1)))
            ratio = norms[1] ./ norms
            W = W .* ratio'
            append!(ratios, ratio[2:end])
            ks = vec(maximum(abs, W; dims=1)); cvm = vec(sqrt.(mean(abs2, W; dims=1)))
            push!(results, (row, lab, "exact", count(>=(ks[1]), ks) / N_P, count(>=(cvm[1]), cvm) / N_P))
        end
        df = DataFrame(process=lab, rule=row, t=pr.y, W=W[:, 1],
            lo=[quantile(view(W, i, 2:N_P), 0.025) for i in 1:N], hi=[quantile(view(W, i, 2:N_P), 0.975) for i in 1:N], step=true)
        push!(frames, df)
    end
    println(row, ": singular fit = ", issingular(fm), ", σ̂ = ", @sprintf("%.4f", lmm.σ))
end
println("radial rescaling factors of the exact draws: ", @sprintf("%.4f to %.4f", extrema(ratios)...))
show(results; allrows=true); println()

df = reduce(vcat, frames)
labels = unique(df.process)
with_theme(publication_theme()) do
    plt = process_layers(df) * mapping(row=:rule => renamer(ROW_TITLES), col=:process => renamer(process_names(labels)))
    fig = Figure(size=(TEXTWIDTH, (0.12 + 0.34length(ROWS)) * TEXTWIDTH))
    grid = draw!(fig[1, 1], plt; axis=(xticks=WilkinsonTicks(2; k_min=2, k_max=2),), facet=(; linkxaxes=:none, linkyaxes=:none))
    zero_lines!(grid)
    Label(fig[1, 0], L"\hat{W}(t)"; rotation=π / 2, tellheight=false)
    files = save_figure(fig, plotsdir("paper" * projection_suffix()), "processes-example")
    println("wrote ", files[1])
    paper_figs = joinpath(dirname(projectdir()), "figures")
    if copy_to_paper && isdir(paper_figs)
        cp(files[1], joinpath(paper_figs, "processes-example.pdf"); force=true)
        println("copied to ", paper_figs)
    end
end
