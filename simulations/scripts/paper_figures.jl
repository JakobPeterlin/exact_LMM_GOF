# Every figure of the paper and of its Supplementary Information, drawn with AlgebraOfGraphics
# (src/plots.jl), in one style: processes by colour and marker, rules by line style.
#
#   plots/paper/simulation-main-CvM.pdf              Fig. 1   six scenarios, CvM, indicator weights and min-p
#   plots/paper/simulation-full-CvM.pdf              Fig. S1  every design and alternative, CvM
#   plots/paper/simulation-full-KS.pdf               Fig. S2  the same, KS
#   plots/paper/simulation-adaptive-CvM.pdf          Fig. S3  the standardised maximum, CvM
#   plots/application/kb07_intercepts_processes.pdf  Fig. 2   kb07 random-intercept model, both rules
#   plots/application/kb07_intercepts_qq.pdf         Fig. S4  its standardised projected residuals
#
# The simulation figures read data/exp_pro/paper/rejection_rates.csv (nothing is simulated). The kb07
# figures refit the random-intercept model by ML and rerun its test with the seed and settings of
# scripts/application.jl (B = 999, the six scales, seed 1), so the paths are those behind the paper's
# kb07 table; the data-driven row uses the scales selected by the CvM minimum-p rule.
#
#   julia +1.12 --project=. scripts/paper_figures.jl [copy=0]
#
# With copy=1 (the default) the PDFs are also copied to ../paper/figures/ when that folder exists.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Statistics, Printf
using CairoMakie, AlgebraOfGraphics, LaTeXStrings
using GOFLMMSimulations: DESIGNS, DESIGN_LABELS, HYPOTHESES, APPLICATIONS, EFFECTS_CODING, SCALES, gof_table
include(srcdir("plots.jl"))

kv = Dict(Symbol(k) => parse(Int, v) for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='))
copy_to_paper = get(kv, :copy, 1) == 1
written = String[]

# ---- simulation figures ---------------------------------------------------------------------------
rates = CSV.read(datadir("exp_pro", "paper" * projection_suffix(), "rejection_rates.csv"), DataFrame)
rates.design = Symbol.(rates.design)
rates.hypothesis = Symbol.(rates.hypothesis)

with_theme(publication_theme()) do
    append!(written, save_figure(paper_main_figure(rates), plotsdir("paper"), "simulation-main-CvM"))
    append!(written, save_figure(paper_overview_figure(rates; statistic="CvM"), plotsdir("paper"), "simulation-full-CvM"))
    append!(written, save_figure(paper_overview_figure(rates; statistic="KS"), plotsdir("paper"), "simulation-full-KS"))
    append!(written, save_figure(paper_overview_figure(rates; statistic="CvM", rules=["adaptive"]), plotsdir("paper"), "simulation-adaptive-CvM"))
end

# ---- kb07: the processes of the random-intercept model and its projected residuals ----------------
kb07 = load_dataset(:kb07)
fm = fit(MixedModel, Dict(APPLICATIONS[:kb07])["intercepts"], kb07; contrasts=EFFECTS_CODING[:kb07], progress=false)
tab, g = gof_table(fm; n_p=1000, λs=SCALES, relative=true)
labels = unique(tab.process)
kminp = [max(k, 1) for k in g.k_minp[2, :]]                       # CvM row of the minimum-p selection
cs = join([@sprintf("%g", SCALES[k]) for k in kminp], ", ")
println("kb07 intercepts: CvM minimum-p selects c = ", cs, " for ", join(labels, ", "))
res = projected_residuals(fm)
e = sort(res.e)
q = quantile.(MixedModels.Distributions.Normal(), ((1:res.n) .- 0.5) ./ res.n)

with_theme(publication_theme()) do
    rules = ["indicator weights" => ones(Int, length(labels)), "minimum-p rule" => kminp]
    append!(written, save_figure(process_rules_figure(g, labels, rules), plotsdir("application" * projection_suffix()), "kb07_intercepts_processes"))
    append!(written, save_figure(qq_figure(q, e), plotsdir("application" * projection_suffix()), "kb07_intercepts_qq"))
end

println("wrote:\n  ", join(written, "\n  "))

# ---- copies for the manuscript -----------------------------------------------------------------------
paper_figs = joinpath(dirname(projectdir()), "figures")
if copy_to_paper && isdir(paper_figs)
    # only the figures the documents read (Fig. 1 of the paper, Fig. 2 and the QQ plot of the kb07 analysis)
    for (src, dst) in [plotsdir("paper", "simulation-main-CvM.pdf") => "simulation-main-CvM.pdf",
        plotsdir("application" * projection_suffix(), "kb07_intercepts_processes.pdf") => "kb07-intercepts-processes.pdf",
        plotsdir("application" * projection_suffix(), "kb07_intercepts_qq.pdf") => "kb07-intercepts-qq.pdf"]
        cp(src, joinpath(paper_figs, dst); force=true)
    end
    println("copied three figures to ", paper_figs)
end
