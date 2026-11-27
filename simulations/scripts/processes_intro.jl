# Reproducible opening illustration: one paired null/alternative data set,
# fixed in advance (replicate 1), with exact secondary paths for O_1.
# Run from paper1/simulations:
#   julia +1.12 --project=. scripts/processes_intro.jl
# Add --render-only to redraw the figure from its saved paths.
# Uses the main study's nested design; the alternative coefficient is 4.
# Writes the vector figure, the displayed paths, and a numerical audit.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV
using Statistics, LinearAlgebra, Random, Printf
using CairoMakie, AlgebraOfGraphics, LaTeXStrings
using GOFLMMSimulations: build_scenario, replicate_seed, process_labels, projection_model, DEFAULT_EFFECTS
using GOFLMM: paper_lmm, redraw!
include(srcdir("plots.jl"))

const INTRO_N = 1000
const INTRO_B = 999
const INTRO_SHOWN = 40
const INTRO_SEED = 20260925
const INTRO_REP = 1
const INTRO_EFFECTS = merge(DEFAULT_EFFECTS, (βq=4.0,))
const INTRO_OUT = normpath(joinpath(projectdir(), "..", "figures"))

frames = DataFrame[]
audit = DataFrame(hypothesis=String[], n=Int[], replicate=Int[], beta_q=Float64[],
    sigma_hat=Float64[], singular=Bool[], radius=Float64[], radius_error=Float64[],
    p_KS=Float64[], p_CvM=Float64[])
panels = []
generated = []
if "--render-only" in ARGS
    saved = CSV.read(joinpath(INTRO_OUT, "processes-intro-paths.csv"), DataFrame)
    audit = CSV.read(joinpath(INTRO_OUT, "processes-intro-audit.csv"), DataFrame)
    for hyp in ("H0", "fixed")
        df = filter(:hypothesis => ==(hyp), saved)
        t = df.threshold[df.draw .== 0]
        W = hcat([df.process[df.draw .== b] for b in 0:INTRO_SHOWN]...)
        push!(panels, (; t, W))
    end
else
for hyp in (:H0, :fixed)
    sc = build_scenario(:nested, hyp, INTRO_N, INTRO_EFFECTS)
    lmd = paper_lmm(sc.levels, INTRO_N, sc.β, sc.σ; mfit=sc.mfit)
    Random.seed!(replicate_seed(INTRO_SEED, :nested, INTRO_N, INTRO_REP))
    redraw!(lmd, sc.levels)
    push!(generated, (; X=copy(lmd.X), y=copy(lmd.y)))
    fm = GOFLMM.fit(lmd; REML=false, progress=false)
    lmm = projection_model(fm; projection=:P1, whitening=:symmetric)
    Random.seed!(1)
    g = gof(lmm, INTRO_B + 1, [Inf]; relative=true, processes=true)
    labels = process_labels(fm)
    procs = [g.procsF, g.procsO, g.procsO_ls...]
    pr = procs[findfirst(==("O_1"), labels)]
    length(unique(pr.y)) == INTRO_N || error("Indicator paths require distinct thresholds here")
    W = Matrix(GOFLMM.paths(pr, 1))
    E = sqrt(INTRO_N) .* diff(vcat(zeros(1, INTRO_B + 1), W); dims=1)
    radii = vec(sqrt.(sum(abs2, E; dims=1)))
    scale = radii[1] ./ radii
    W .*= scale'
    E .*= scale'
    radius_error = maximum(abs.(vec(sqrt.(sum(abs2, E; dims=1))) .- radii[1]))
    @assert radius_error < 1e-10
    # Confirm the observed marks against a direct fitted residual projection.
    e0 = vec(GOFLMM.project_O(reshape(lmm.y, 1, :), lmm)) ./ lmm.σ
    @assert maximum(abs.(E[:, 1] .- e0[pr.perm])) < 1e-9
    ks = vec(maximum(abs, W; dims=1))
    cvm = vec(sqrt.(mean(abs2, W; dims=1)))
    push!(audit, (string(hyp), INTRO_N, INTRO_REP, sc.β[end], lmm.σ,
        issingular(fm), radii[1], radius_error,
        count(>=(ks[1]), ks) / (INTRO_B + 1),
        count(>=(cvm[1]), cvm) / (INTRO_B + 1)))
    push!(panels, (; t=copy(pr.y), W=W[:, 1:INTRO_SHOWN+1]))
    for b in 0:INTRO_SHOWN
        push!(frames, DataFrame(hypothesis=string(hyp), draw=b,
            threshold=pr.y, process=W[:, b+1]))
    end
end
# The two panels share covariates, random effects and errors; only x_1^2 is added.
@assert generated[1].X == generated[2].X
@assert maximum(abs.(generated[2].y - generated[1].y -
    INTRO_EFFECTS.βq .* generated[1].X[:, end])) < 1e-10

mkpath(INTRO_OUT)
CSV.write(joinpath(INTRO_OUT, "processes-intro-paths.csv"), reduce(vcat, frames))
CSV.write(joinpath(INTRO_OUT, "processes-intro-audit.csv"), audit)
end
with_theme(publication_theme()) do
    fig = Figure(size=(TEXTWIDTH, 190))
    axes = []
    for (j, panel) in enumerate(panels)
        title = j == 1 ? L"H_0:\ \mathrm{correct\ model}" : L"H_A:\ x_1^2\ \mathrm{omitted}"
        ax = Axis(fig[1, j]; title, xlabel=L"\mathrm{Prediction\ threshold}\ t",
            ylabel=j == 1 ? L"\hat{W}_n^{O_1}(t)" : "",
            xticks=WilkinsonTicks(4), yticks=WilkinsonTicks(5))
        push!(axes, ax)
        hlines!(ax, [0.0]; color=(:black, 0.35), linewidth=0.55, linestyle=:dash)
        for b in 2:INTRO_SHOWN+1
            stairs!(ax, panel.t, panel.W[:, b]; step=:post,
                color=(:grey55, 0.30), linewidth=0.45)
        end
        stairs!(ax, panel.t, panel.W[:, 1]; step=:post, color="#173f68", linewidth=1.3)
    end
    linkaxes!(axes...)
    hideydecorations!(axes[2]; grid=false)
    Legend(fig[2, 1:2],
        [LineElement(color="#173f68", linewidth=1.5), LineElement(color=:grey60, linewidth=0.7)],
        ["Primary process", "40 exact secondary processes"]; orientation=:horizontal,
        tellwidth=false)
    colgap!(fig.layout, 12)
    rowgap!(fig.layout, 5)
    save(joinpath(INTRO_OUT, "processes-intro.pdf"), fig; pt_per_unit=1)
end
show(audit; allrows=true, allcols=true); println()
println("Wrote ", joinpath(INTRO_OUT, "processes-intro.pdf"))
