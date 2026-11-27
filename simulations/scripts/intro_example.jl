# The illustration of the introduction: the fixed-part process F (indicator weights, the Gaussian draws; or,
# with process=O, the O process with the exact draws) of one simulated data set of the nested design,
# replicate `rep` (default 2) of the main study at n = 4000 (argument n=), fitted (a) with the correct model and (b) with
# its quadratic mean term omitted. Black: the observed process; grey: the pointwise 2.5% and 97.5% quantiles
# of the B = 999 secondary processes.
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 --project=. scripts/intro_example.jl [rep=2] [n=4000] [process=F] [copy=0]
#
# Writes plots/paperRS/intro-example.pdf and (copy=1, the default) ../paper1/figures/intro-example.pdf, and
# prints the p-values quoted in the caption.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, Statistics, LinearAlgebra, Random, Printf
using CairoMakie, AlgebraOfGraphics, LaTeXStrings
using GOFLMMSimulations: build_scenario, replicate_seed, process_labels, projection_model, DEFAULT_EFFECTS, projection_suffix
using GOFLMM: paper_lmm, redraw!
include(srcdir("plots.jl"))

kvs = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='))
kv = Dict(k => parse(Int, v) for (k, v) in kvs if k != :process)
copy_to_paper = get(kv, :copy, 1) == 1
const PROCESS = get(kvs, :process, "F")
const PAPER_SEED = 20260925
const DESIGN, N_P = :nested, 1000
const N = get(kv, :n, 4000)
const REP = get(kv, :rep, 2)
const PANELS = ["H0" => :H0, "fixed" => :fixed]
const PANEL_TITLES = ["H0" => "(a) correctly specified model", "fixed" => L"\text{(b) }x_1^2\text{ omitted from the fit}"]
marks_from_paths(W) = sqrt(size(W, 1)) .* diff(vcat(zeros(1, size(W, 2)), W); dims=1)

frames = DataFrame[]
for (panel, hyp) in PANELS
    sc = build_scenario(DESIGN, hyp, N, DEFAULT_EFFECTS)
    lmd = paper_lmm(sc.levels, N, sc.β, sc.σ; mfit=sc.mfit)
    Random.seed!(replicate_seed(PAPER_SEED, DESIGN, N, REP))
    redraw!(lmd, sc.levels)
    fm = GOFLMM.fit(lmd; REML=false, progress=false)
    lmm = projection_model(fm; projection=:P1, whitening=:symmetric)
    Random.seed!(1)
    g = gof(lmm, N_P, [Inf]; relative=true, processes=true)
    pr = PROCESS == "F" ? g.procsF : g.procsO
    length(unique(pr.y)) == N || error("tied ordering values")
    W = Matrix(GOFLMM.paths(pr, 1))
    if PROCESS != "F"
        norms = vec(sqrt.(sum(abs2, marks_from_paths(W); dims=1))); W = W .* (norms[1] ./ norms)'   # exact draws
    end
    ks = vec(maximum(abs, W; dims=1)); cvm = vec(sqrt.(mean(abs2, W; dims=1)))
    @printf("%-6s %s (indicator weights, %s draws): KS p = %.3f, CvM p = %.3f; sigma-hat %.4f; singular %s\n", panel, PROCESS,
        PROCESS == "F" ? "Gaussian" : "exact", count(>=(ks[1]), ks) / N_P, count(>=(cvm[1]), cvm) / N_P, lmm.σ, issingular(fm))
    push!(frames, DataFrame(process=PROCESS, rule=panel, t=pr.y, W=W[:, 1],
        lo=[quantile(view(W, i, 2:N_P), 0.025) for i in 1:N], hi=[quantile(view(W, i, 2:N_P), 0.975) for i in 1:N], step=true))
end
df = reduce(vcat, frames)
with_theme(publication_theme()) do
    plt = process_layers(df) * mapping(col=:rule => renamer(PANEL_TITLES))
    fig = Figure(size=(TEXTWIDTH, 0.46 * TEXTWIDTH))
    grid = draw!(fig[1, 1], plt; axis=(xticks=WilkinsonTicks(3; k_min=2, k_max=3), xlabel=PROCESS == "F" ? L"t\ \text{(fitted fixed part)}" : L"t\ \text{(fitted value)}"), facet=(; linkxaxes=:none, linkyaxes=:none))
    zero_lines!(grid)
    Label(fig[1, 0], L"\hat{W}(t)"; rotation=π / 2, tellheight=false)
    files = save_figure(fig, plotsdir("paper" * projection_suffix()), "intro-example")
    println("wrote ", files[1])
    paper_figs = joinpath(dirname(projectdir()), "figures")
    if copy_to_paper && isdir(paper_figs)
        cp(files[1], joinpath(paper_figs, "intro-example.pdf"); force=true); println("copied to ", paper_figs)
    end
end
