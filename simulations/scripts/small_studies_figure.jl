# Figure of the paper's application section: the process O with indicator weights for two models of each
# small study, the primary path and the first 40 rotations.  With at most 35 observations the step
# functions are drawn by their values at the ordering values, joined by lines.  Reads data/exp_pro/small_studies/paths.csv
# (written by scripts/small_studies.jl) and writes ../figures/small-studies-processes.pdf.
#
#   julia +1.12 --project=. scripts/small_studies_figure.jl [out=../figures]
using DrWatson
@quickactivate "GOFLMMSimulations"
using DataFrames, CSV, Printf
using CairoMakie, AlgebraOfGraphics, LaTeXStrings
include(srcdir("plots.jl"))

kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
const FIG_OUT = normpath(get(kv, :out, joinpath(projectdir(), "..", "figures")))
const PRIMARY = "#173f68"                     # as in scripts/kb07_exact_processes.jl

paths = CSV.read(datadir("exp_pro", "small_studies", "paths.csv"), DataFrame)
PANELS = [("final", "Gasoline: yield", "Fitted yield (%)"),
          ("sqrt", "Gasoline: square root of the yield", L"Fitted $\sqrt{\mathrm{yield}}$"),
          ("linear-thyroxin", "Rats, thyroxin: linear growth", "Fitted weight (g)"),
          ("quadratic-thyroxin", "Rats, thyroxin: quadratic growth", "Fitted weight (g)")]

with_theme(publication_theme()) do
    fig = Figure(size=(TEXTWIDTH, 275))
    axes = Axis[]
    for (j, (key, title, xlabel)) in enumerate(PANELS)
        d = filter(:key => ==(key), paths)
        isempty(d) && error("no paths for $key")
        row, col = fldmod1(j, 2)
        ax = Axis(fig[row, col]; title, xlabel, ylabel=col == 1 ? L"\hat{W}(t)" : "", xticks=WilkinsonTicks(4), yticks=WilkinsonTicks(4))
        push!(axes, ax)
        hlines!(ax, [0.0]; color=(:black, 0.35), linewidth=0.5, linestyle=:dash)
        for b in 1:maximum(d.draw)
            s = filter(:draw => ==(b), d)
            lines!(ax, s.threshold, s.process; color=(:grey55, 0.35), linewidth=0.45)
        end
        s = filter(:draw => ==(0), d)
        scatterlines!(ax, s.threshold, s.process; color=PRIMARY, linewidth=1.3, markersize=3.5)
    end
    linkyaxes!(axes...)
    for ax in axes[[2, 4]]; hideydecorations!(ax; grid=false); end
    Legend(fig[3, 1:2], [LineElement(color=PRIMARY, linewidth=1.5), LineElement(color=:grey60, linewidth=0.7)],
        ["Primary process", "40 secondary processes (rotations)"]; orientation=:horizontal, tellwidth=false)
    colgap!(fig.layout, 10); rowgap!(fig.layout, 6)
    mkpath(FIG_OUT)
    save(joinpath(FIG_OUT, "small-studies-processes.pdf"), fig; pt_per_unit=1)
    get(ENV, "GOFLMM_PNG", "0") == "1" && save(joinpath(FIG_OUT, "small-studies-processes.png"), fig; px_per_unit=3)
end
println("wrote ", joinpath(FIG_OUT, "small-studies-processes.pdf"))
