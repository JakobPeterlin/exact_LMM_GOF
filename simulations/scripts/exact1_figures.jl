# Figures of paper 1 from the exact1 study: the six-panel main figure (CvM, indicator weights and the minimum-p
# rule, the exact tests against n) and the overview figure of the supplement (every design and alternative).
#   julia +1.12 --project=. scripts/exact1_figures.jl [root=exact1] [copy=1]
# Writes plots/exact1/simulation-main-CvM.pdf and simulation-overview-CvM.pdf and copies to ../paper1/figures/.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Statistics, Printf
using CairoMakie, AlgebraOfGraphics, LaTeXStrings
using GOFLMMSimulations: DESIGNS, DESIGN_LABELS, HYPOTHESES, APPLICATIONS, EFFECTS_CODING, SCALES, gof_table
include(srcdir("plots.jl"))
kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
const ROOT = get(kv, :root, "exact1"); const COPY = get(kv, :copy, "1") == "1"
rates = CSV.read(datadir("exp_pro", ROOT, "rejection_rates.csv"), DataFrame)
rates = filter(r -> r.law == "gauss" && Symbol(r.design) in DESIGNS, rates)
rates.design = Symbol.(rates.design); rates.hypothesis = Symbol.(rates.hypothesis)
rates.α .= 0.05
function main_figure(rates; statistic="CvM", rules=["indicator", "minp"])
    panels = [(:nested, :fixed, L"\text{(a) nested, }x_1^2"), (:nested, :slope1, L"\text{(b) nested, subject slope}"),
        (:nested, :slope2, L"\text{(c) nested, centre slope}"), (:crossed, :fixed, L"\text{(d) crossed, }x_1^2"),
        (:nested, :omit2, L"\text{(e) nested, centre factor}"), (:crossed, :omit2, L"\text{(f) crossed, item factor}")]
    df = reduce(vcat, [transform!(filter(r -> r.design == d && r.hypothesis == h && r.statistic == statistic && r.weights in rules, rates),
        [] => (() -> k) => :panel) for (k, (d, h, _)) in enumerate(panels)])
    facet = mapping(layout=:panel => renamer([k => title for (k, (_, _, title)) in enumerate(panels)]))
    fig = Figure(size=(TEXTWIDTH, 0.78TEXTWIDTH))
    ax = merge(paper_rate_axis(; rotate=false), (xticks=([250, 1000, 4000], ["250", "1k", "4k"]), limits=((215, 4700), (-0.03, 1.04)), titlesize=8))
    grid = draw!(fig[1, 1], rules_layers(df, facet), rules_scales(df; Layout=(; palette=wrapped(cols=3))); axis=ax)
    reference_lines!(grid, first(df.α); color=(:black, 0.3), linestyle=:solid, linewidth=0.6)
    legend!(fig[2, :], grid; orientation=:horizontal, titleposition=:left, nbanks=2, tellheight=true, tellwidth=false, labelsize=8, titlesize=8, patchsize=(14, 8), colgap=6)
    return fig
end
function exact1_overview_figure(rates; statistic="CvM", rules=["indicator", "minp"])   # own name: src/plots.jl defines overview_figure(::DataFrame)
    alts = [:fixed => L"x_1^2", :slope1 => "slope 1", :slope2 => "slope 2", :slopes => "slopes 1, 2",
        :fixed_slope1 => L"x_1^2\text{, slope 1}", :omit => "level"]
    df = filter(r -> r.hypothesis != :H0 && r.statistic == statistic && r.weights in rules, rates)
    df = transform(df, :hypothesis => ByRow(h -> h in (:omit2, :omit3) ? :omit : h) => :alternative)
    designs = filter(in(unique(df.design)), DESIGNS)
    short = Dict(:single => "single-level", :nested => "nested", :crossed => "crossed", :finite => "five-centre", :three => "three-level")
    facet = mapping(row=:design => renamer([d => short[d] for d in designs]), col=:alternative => renamer(alts))
    fig = Figure(size=(TEXTWIDTH, 0.95TEXTWIDTH); fontsize=8)
    gl = fig[1, 1] = GridLayout()
    grid = draw!(gl, rules_layers(df, facet), rules_scales(df; Row=(; legend=false), Col=(; legend=false));
        axis=merge(paper_rate_axis(; rotate=false), (xticks=([250, 1000, 4000], ["250", "1k", "4k"]), yticks=[0, 0.5, 1], limits=((215, 4700), (-0.03, 1.04)),
            xticklabelsize=6, yticklabelsize=6)),
        facet=(; linkxaxes=:minimal, linkyaxes=:minimal))
    nr, nc = size(grid)
    present = [d for d in designs if any(==(d), df.design)]
    alt_present = [a for (a, _) in alts if any(==(a), df.alternative)]
    for (j, a) in enumerate(alt_present)
        Label(gl[1, j, Top()], alts[findfirst(x -> first(x) == a, alts)][2]; fontsize=7, padding=(0, 0, 2, 0), tellwidth=false)
    end
    for (i, d) in enumerate(present)
        Label(gl[i, nc, Right()], short[d]; rotation=-π / 2, fontsize=7, padding=(2, 0, 0, 0), tellheight=false)
    end
    reference_lines!(grid, first(df.α); color=(:black, 0.3), linestyle=:solid, linewidth=0.6)
    legend!(fig[2, :], grid; orientation=:horizontal, titleposition=:left, nbanks=2, tellheight=true, tellwidth=false, labelsize=8, titlesize=8, patchsize=(14, 8), colgap=6)
    for ae in grid
        ae.axis isa Axis && isempty(ae.entries) &&
            text!(ae.axis, 0.5, 0.5; text="not studied", space=:relative, align=(:center, :center), color=(:black, 0.45), fontsize=7)
    end
    return fig
end
dir = plotsdir("exact1"); mkpath(dir)
written = String[]
append!(written, save_figure(main_figure(rates), dir, "simulation-main-CvM"))
append!(written, save_figure(exact1_overview_figure(rates), dir, "simulation-overview-CvM"))
if COPY
    figdir = normpath(joinpath(dirname(projectdir()), "figures"))
    for f in written
        endswith(f, ".pdf") && cp(f, joinpath(figdir, basename(f)); force=true)
    end
end
println(written)
