# Main-text application figure: exact projected paths for the kb07 intercept model.
# Run: julia +1.12 --project=. scripts/kb07_exact_processes.jl [--render-only]
# ML fit, seed 1, B=999, indicator weights; the first 40 secondary paths are shown.
# Draws are shared across all three orderings. Tied thresholds are accumulated
# as complete blocks, and the displayed paths are checked against the statistics.
using DrWatson
@quickactivate "GOFLMMSimulations"
using DataFrames, CSV, Statistics, LinearAlgebra, Random, SparseArrays, Printf
using GOFLMMSimulations, GOFLMM, MixedModels
using CairoMakie, AlgebraOfGraphics, LaTeXStrings
include(srcdir("plots.jl"))

const KB_OUT = normpath(joinpath(projectdir(), "..", "figures"))
const KB_B = 999
const KB_SHOWN = 40
const KB_LABELS = ["O", "O_subj", "O_item"]
panels = []

if "--render-only" in ARGS
    saved = CSV.read(joinpath(KB_OUT, "kb07-exact-processes-paths.csv"), DataFrame)
    audit = CSV.read(joinpath(KB_OUT, "kb07-exact-processes-audit.csv"), DataFrame)
    for lab in KB_LABELS
        panel_data = filter(:label => ==(lab), saved)
        push!(panels, (; t=panel_data.threshold[panel_data.draw .== 0],
            W=hcat([panel_data.process[panel_data.draw .== b] for b in 0:KB_SHOWN]...)))
    end
else
    using GOFLMMSimulations, GOFLMM, MixedModels
    using GOFLMMSimulations: APPLICATIONS, EFFECTS_CODING, SCALES, load_dataset, projection_model
    include(scriptsdir("exact_lib.jl"))
    df = load_dataset(:kb07)
    fm = fit(MixedModel, Dict(APPLICATIONS[:kb07])["intercepts"], df;
        contrasts=EFFECTS_CODING[:kb07], REML=false, progress=false)
    lmm = projection_model(fm; projection=:P1, whitening=:symmetric)
    Random.seed!(1)
    g = gof(lmm, KB_B + 1, SCALES; relative=true, processes=true)
    N = Int(lmm.N)
    X = Matrix(lmm.X)
    Z = Matrix(sparse_Z(lmm))
    Fq = qr(hcat(X, Z), ColumnNorm())
    diagR = abs.(diag(Fq.R))
    k = count(diagR .> diagR[1] * 1e-9)
    U = Matrix(Fq.Q)[:, 1:k]
    z0 = (lmm.y - U * (U' * lmm.y)) ./ lmm.σ
    radius = norm(z0)
    Ξ = xi0_rows(g)
    E = Ξ - (Ξ * U) * U'
    E .*= radius ./ sqrt.(sum(abs2, E; dims=2))
    E[1, :] = z0
    radius_error = maximum(abs.(vec(sqrt.(sum(abs2, E; dims=2))) .- radius))
    projection_error = maximum(abs.(E * U))
    @assert radius_error < 1e-10
    @assert projection_error < 1e-9
    # MixedModels may reorder the grouping terms; identify them by name.
    groups = [string(rt.trm.sym) for rt in fm.reterms]
    procs = [g.procsO, g.procsO_ls[findfirst(==("subj"), groups)],
        g.procsO_ls[findfirst(==("item"), groups)]]
    frames = DataFrame[]
    audit = DataFrame(label=String[], n=Int[], r=Int[], thresholds=Int[],
        radius=Float64[], radius_error=Float64[], projection_error=Float64[],
        p_KS=Float64[], p_CvM=Float64[])
    for (lab, pr) in zip(KB_LABELS, procs)
        ends = pr.smoothers[1].S.ends
        W = Matrix((cumsum(E[:, pr.perm]; dims=2)[:, ends] ./ sqrt(N))')
        t = pr.y[ends]
        @assert issorted(t) && all(diff(t) .> 0)
        primary = Matrix(GOFLMM.paths(pr, 1))[ends, 1]
        @assert maximum(abs.(W[:, 1] .- primary)) < 1e-9
        ks, cvm = process_statistics(E, pr)
        counts = diff(vcat(0, ends))
        @assert maximum(abs.(ks[1] .- vec(maximum(abs, W; dims=1)))) < 1e-10
        # The shared helper returns the Euclidean path norm; divide by sqrt(N)
        # for the paper's root-mean-square CvM. This common factor leaves ranks unchanged.
        @assert maximum(abs.(cvm[1] ./ sqrt(N) .- vec(sqrt.(sum(abs2.(W) .* counts; dims=1) ./ N)))) < 1e-10
        push!(audit, (lab, N, N-k, length(ends), radius, radius_error,
            projection_error, mc_pvalue(ks[1]), mc_pvalue(cvm[1])))
        push!(panels, (; t, W=W[:, 1:KB_SHOWN+1]))
        for b in 0:KB_SHOWN
            push!(frames, DataFrame(label=lab, draw=b, threshold=t, process=W[:, b+1]))
        end
    end
    CSV.write(joinpath(KB_OUT, "kb07-exact-processes-paths.csv"), reduce(vcat, frames))
    CSV.write(joinpath(KB_OUT, "kb07-exact-processes-audit.csv"), audit)
end

with_theme(publication_theme()) do
    fig = Figure(size=(TEXTWIDTH, 190))
    axes = []
    titles = [L"O", L"O_{\mathrm{subj}}", L"O_{\mathrm{item}}"]
    for (j, panel) in enumerate(panels)
        ax = Axis(fig[1, j]; title=titles[j], xlabel=L"t",
            ylabel=j == 1 ? L"\hat{W}(t)" : "", xticks=WilkinsonTicks(3),
            yticks=WilkinsonTicks(4))
        push!(axes, ax)
        hlines!(ax, [0.0]; color=(:black, 0.35), linewidth=0.5, linestyle=:dash)
        for b in 2:KB_SHOWN+1
            stairs!(ax, panel.t, panel.W[:, b]; step=:post,
                color=(:grey55, 0.3), linewidth=0.45)
        end
        stairs!(ax, panel.t, panel.W[:, 1]; step=:post, color="#173f68", linewidth=1.3)
    end
    linkaxes!(axes...)
    for ax in axes[2:end]; hideydecorations!(ax; grid=false); end
    Legend(fig[2, 1:3],
        [LineElement(color="#173f68", linewidth=1.5), LineElement(color=:grey60, linewidth=0.7)],
        ["Primary process", "40 secondary processes (rotations)"]; orientation=:horizontal,
        tellwidth=false)
    colgap!(fig.layout, 10)
    rowgap!(fig.layout, 5)
    save(joinpath(KB_OUT, "kb07-exact-processes.pdf"), fig; pt_per_unit=1)
end
show(audit; allrows=true, allcols=true); println()
println("Wrote ", joinpath(KB_OUT, "kb07-exact-processes.pdf"))
