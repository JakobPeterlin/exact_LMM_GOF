# Compact comparisons for the paper, using existing aggregate results only:
#   exact-calibration     the two constructed cases of scripts/gaussian_failure.jl
#   small-r-calibration   the three calibrations along the residual dimension (scripts/small_r.jl)
# Run from paper/:
#   julia +1.12 --project=simulations simulations/scripts/calibration_figures.jl
# Optional arguments: source=/path/to/simulations out=/path/to/figures
# AlgebraOfGraphics 0.13.2 / CairoMakie 0.15.15 (simulations/Manifest.toml).
# Every plotted estimate and Wilson interval is exported alongside the PDFs;
# no replicate datasets, fitted models or new simulation outcomes are saved.
using AlgebraOfGraphics, CairoMakie, CSV, DataFrames, LaTeXStrings, SHA

const ROOT = dirname(dirname(@__DIR__))
const ARGS_MAP = Dict(split(arg, '='; limit=2)[1] => split(arg, '='; limit=2)[2] for arg in ARGS)
const SOURCE = abspath(get(ARGS_MAP, "source", joinpath(ROOT, "simulations")))
const OUT = abspath(get(ARGS_MAP, "out", joinpath(ROOT, "figures")))
const INPUTS = Dict{String,String}()
const BLUE = "#2a78d6"
const GREEN = "#007f5f"
const ORANGE = "#c75b25"

function read_summary(relative)
    path = joinpath(SOURCE, relative)
    INPUTS[relative] = bytes2hex(sha256(read(path)))
    CSV.read(path, DataFrame; ntasks=1)
end

function wilson(k, n)
    @assert n > 0 && 0 <= k <= n
    p, z = k / n, 1.959963984540054
    den = 1 + z^2 / n
    mid = (p + z^2 / (2n)) / den
    half = z / den * sqrt(p * (1-p) / n + z^2 / (4n^2))
    (max(0.0, mid-half), min(1.0, mid+half))
end

function check_count(rate, n)
    k = round(Int, rate*n)
    @assert isapprox(k/n, rate; atol=1e-12) "Rate is not an exact count / replicate total"
    k
end

function intervals!(df)
    ci = wilson.(df.rejections, df.reps)
    df.rate = df.rejections ./ df.reps
    df.low = first.(ci)
    df.high = last.(ci)
    df.percent = 100 .* df.rate
    df.lower = 100 .* df.low
    df.upper = 100 .* df.high
    df
end

function save_result(fig, df, stem)
    save(joinpath(OUT, stem * ".pdf"), fig; pt_per_unit=1)
    CSV.write(joinpath(OUT, stem * ".csv"), df)
    println("Saved ", stem, ": ", nrow(df), " plotted estimates")
end

function styles(methods; colors=[BLUE, GREEN])
    scales(Color=(; palette=colors), Marker=(; palette=[:circle, :diamond, :utriangle][1:length(methods)]))
end

method_labels(methods) = renamer([m => get(Dict("Gaussian O"=>L"Gaussian $O$", "Exact O_E"=>L"Exact $O_E$"), m, m) for m in methods])

function point_layer(df, x, y, methods)
    common = mapping(color=:method => method_labels(methods) => "Calibration")
    points = mapping(x, y, marker=:method => method_labels(methods) => "Calibration") * visual(Scatter, markersize=4.5)
    bars = mapping(x, :lower, :upper) * visual(Rangebars, whiskerwidth=3, linewidth=0.7)
    data(df) * common * (bars + points)
end

function exact_figure()
    rows = NamedTuple[]
    for r in eachrow(read_summary("data/exp_pro/gaussian_failure/rates.csv"))
        r.statistic == "CvM" && r.weights in ("indicator", "minp") || continue
        for (method, field) in [("Gaussian O", :size_G), ("Exact O_E", :size_E)]
            push!(rows, (; scenario=String(r.case), weights=String(r.weights), method,
                         reps=r.reps, rejections=check_count(r[field], r.reps)))
        end
    end
    df = intervals!(DataFrame(rows))
    @assert nrow(df) == 8
    methods = ["Gaussian O", "Exact O_E"]
    df.position = [Float64(r.weights == "indicator" ? 1 : 2) + (r.method == methods[1] ? -0.07 : 0.07) for r in eachrow(df)]
    fig = Figure(size=(372, 180))
    grid = nothing
    for (j, scenario) in enumerate(["many fixed effects", "small residual dimension"])
        sub = filter(:scenario => ==(scenario), df)
        grid = draw!(fig[1,j], point_layer(sub, :position, :percent, methods), styles(methods; colors=[ORANGE,GREEN]);
            axis=(; title=j == 1 ? "Many fixed effects" : "Small residual dimension",
                xlabel="", ylabel=j == 1 ? "Null rejection (%)" : "", xticks=([1,2],["Indicator", "Min-p"]),
                limits=((0.65,2.35),(0,15)), yticks=0:5:15))
        hlines!(grid[1,1].axis, 5; color=(:black,0.6), linestyle=:dash, linewidth=0.7)
    end
    legend!(fig[2,:], grid; orientation=:horizontal, titleposition=:left, tellwidth=false)
    rowgap!(fig.layout, 5)
    save_result(fig, df, "exact-calibration")
end

# Null rejection rates of the three calibrations along the residual dimension r (scripts/small_r.jl):
# O, CvM with the minimum-p rule, ML fits. The vertical axis is linear up to YMAX, so that the
# conservative rates at small r can be read; a rate above YMAX is printed at the top of its panel.
function small_r_figure()
    YMAX = 13.0
    rates = read_summary("data/exp_pro/small_r/rates.csv")
    cells = read_summary("data/exp_pro/small_r/cells.csv")
    rdim = Dict((String(c.case), c.m) => c.r for c in eachrow(cells) if c.hypothesis == "H0" && c.fit == "ML")
    methods = ["E" => "Rotations", "Grms" => "Gaussian draws, residual scale", "Glik" => L"Gaussian draws, $\hat{\sigma}$ scale"]
    rows = NamedTuple[]
    for x in eachrow(rates)
        x.hypothesis == "H0" && x.fit == "ML" && x.process == "O" && x.statistic == "CvM" && x.weights == "minp" || continue
        push!(rows, (; situation=String(x.case), m=x.m, r=rdim[(String(x.case), x.m)], calibration=String(x.calibration),
                     reps=x.reps, rejections=check_count(x.rate05, x.reps)))
    end
    df = sort!(intervals!(DataFrame(rows)), [:situation, :calibration, :r])
    @assert nrow(df) == 60
    df.above_range = df.percent .> YMAX
    panels = ["short" => "Short series", "fixed20" => "Twenty fixed effects", "fixedprop" => L"Fixed effects, $p=n/5$"]
    colors = [GREEN, BLUE, ORANGE]; markers = [:circle, :diamond, :utriangle]
    fig = Figure(size=(372, 178))
    axes = Axis[]
    for (j, (situation, title)) in enumerate(panels)
        ax = Axis(fig[1, j]; title, xscale=log10, xlabel=j == 2 ? L"Residual dimension $r$" : "",
            ylabel=j == 1 ? "Null rejection (%)" : "", xticks=([10, 100, 1000], ["10", "100", "1000"]),
            yticks=([0, 2.5, 5, 7.5, 10, 12.5], ["0", "2.5", "5", "7.5", "10", "12.5"]), limits=((4.5, 1600), (0, YMAX)),
            yticklabelsvisible=j == 1)
        hlines!(ax, 5; color=(:black, 0.6), linestyle=:dash, linewidth=0.7)
        for (k, (key, _)) in enumerate(methods)
            sub = filter(x -> x.situation == situation && x.calibration == key, df)
            rangebars!(ax, sub.r, sub.lower, sub.upper; color=colors[k], linewidth=0.6, whiskerwidth=2.5)
            scatterlines!(ax, sub.r, sub.percent; color=colors[k], marker=markers[k], markersize=5, linewidth=0.9)
            off = filter(x -> x.above_range, sub)
            for (i, x) in enumerate(eachrow(off))
                text!(ax, x.r, YMAX - 0.25; text=string(round(Int, x.percent)), color=colors[k], fontsize=7.5,
                    align=(i == 1 && nrow(off) > 1 ? :right : :left, :top), offset=(i == 1 && nrow(off) > 1 ? -1.5 : 1.5, 0))
            end
        end
        push!(axes, ax)
    end
    linkaxes!(axes...)
    entries = [[LineElement(color=colors[k], linewidth=0.9), MarkerElement(color=colors[k], marker=markers[k], markersize=5)] for k in 1:3]
    Legend(fig[2, :], entries, last.(methods); orientation=:horizontal, tellwidth=false, tellheight=true)
    rowgap!(fig.layout, 4); colgap!(fig.layout, 8)
    save_result(fig, df, "small-r-calibration")
end

mkpath(OUT)
with_theme(merge(theme_latexfonts(), Theme(fontsize=8.5,
    Axis=(; titlesize=8, titlefont=:regular, xlabelsize=8.5, ylabelsize=8.5, xticklabelsize=8, yticklabelsize=8,
        topspinevisible=false, rightspinevisible=false, spinewidth=0.5, xtickwidth=0.5, ytickwidth=0.5,
        xgridvisible=false, ygridcolor=(:black,0.08)),
    Legend=(; framevisible=false, labelsize=8.5, titlesize=8.5, patchsize=(13,7))))) do
    exact_figure()
    small_r_figure()
end
open(joinpath(OUT,"calibration-sources.sha256"),"w") do io
    for (file, digest) in sort(collect(INPUTS); by=first)
        println(io, digest, "  ", file)
    end
end
println("Verified count/rate identities, saved Wilson intervals and unique comparison cells.")
