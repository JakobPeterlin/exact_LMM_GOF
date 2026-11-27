# Every number the restructured paper and its supplement quote from the simulations and the data
# example, printed with a label, plus the size-summary table of the main text (LaTeX).
#
#   julia +1.12 --project=. scripts/paper_numbers.jl [R]     # R (default): the R-mark folders; P: the P-mark folders
#
# Reads data/exp_pro/paper<sfx>/rejection_rates.csv, data/exp_pro/reml<sfx>/rejection_rates.csv,
# data/exp_pro/pcompare/pcompare_rates.csv (R) or data/exp_pro/exact/exact_rates_wide.csv (P),
# data/exp_pro/extraA<sfx>/{localisation,stress_rates}.csv, tables/benchmark<sfx>/benchmark_rates_{gof,named}.csv,
# data/exp_pro/factorial<sfx>/factorial_rates.csv, data/exp_pro/application<sfx>/kb07-{tables,fits}.csv and
# data/exp_pro/gaussian_failure/rates.csv; blocks whose file is missing are skipped. Writes
# tables/paper<sfx>/size-summary.tex (and a copy in ../paper/tables/ unless copy=0 is given).
# The numbers of the study along the residual dimension are printed by scripts/small_r_tables.jl.
using DrWatson
@quickactivate "GOFLMMSimulations"
using CSV, DataFrames, Statistics, Printf

const SFX = let a = filter(x -> !occursin('=', x), ARGS); isempty(a) ? "R" : (a[1] == "P" ? "" : a[1]) end
const COPY = !("copy=0" in ARGS)
const DESIGNS = ["single", "nested", "crossed", "finite", "three"]
const DNAME = Dict("single" => "single-level", "nested" => "nested", "crossed" => "crossed", "finite" => "five-centre", "three" => "three-level")

"Read a CSV as strings (every column), or `nothing` with a note when the file is missing."
function read(path)
    p = projectdir(path)
    isfile(p) || (println("[missing] ", path); return nothing)
    return CSV.read(p, DataFrame; types=String, strict=false, ntasks=1)
end
f(r, k) = parse(Float64, r[k])
num(r, k) = parse(Int, r[k])
f3(x) = @sprintf("%.3f", x)
f2(x) = @sprintf("%.2f", x)
rng(xs) = f3(minimum(xs)) * " / " * f3(median(xs)) * " / " * f3(maximum(xs))
sect(t) = println("\n", "="^8, " ", t)
rowsof(df) = eachrow(df)

# ---------------------------------------------------------------- main study
rates = read("data/exp_pro/paper$SFX/rejection_rates.csv")
if rates !== nothing
    sect("main study (paper$SFX)")
    H0 = [r for r in rowsof(rates) if r.hypothesis == "H0" && r.weights in ("indicator", "minp")]
    for d in DESIGNS, w in ("indicator", "minp")
        xs = [f(r, :rate) for r in H0 if r.design == d && r.weights == w]
        @printf("size %-8s %-9s (%d cells, all processes, both statistics, all n): %s\n", d, w, length(xs), rng(xs))
    end
    allH0 = [f(r, :rate) for r in H0]
    @printf("size, all designs: min %.3f max %.3f; cells %d\n", minimum(allH0), maximum(allH0), length(allH0))
    sing = Dict{Tuple{String,Int},Float64}()
    for r in rowsof(rates)
        k = (r.hypothesis, num(r, :n)); sing[k] = max(get(sing, k, 0.0), f(r, :singular))
    end
    @printf("singular share at n=250: H0 %.2f; omit2 %.2f; omit3 %.2f\n", sing[("H0", 250)], get(sing, ("omit2", 250), 0.0), get(sing, ("omit3", 250), 0.0))
    function rate(d, h, n, p; w="minp", s="CvM")
        m = [f(r, :rate) for r in rowsof(rates) if r.design == d && r.hypothesis == h && num(r, :n) == n && r.process == p && r.weights == w && r.statistic == s]
        return isempty(m) ? NaN : m[1]
    end
    @printf("nested n=16000 minp CvM: slope1 -> O_1 %.3f, O_2 %.3f; slope2 -> O_1 %.3f, O_2 %.3f\n",
        rate("nested", "slope1", 16000, "O_1"), rate("nested", "slope1", 16000, "O_2"), rate("nested", "slope2", 16000, "O_1"), rate("nested", "slope2", 16000, "O_2"))
    ns = sort(unique(num.(rowsof(rates), :n)))
    println("crossed omit2, O minp CvM by n: ", join(["$n: " * f3(rate("crossed", "omit2", n, "O")) for n in ns], ", "))
    @printf("nested omit2, O minp CvM at 16000: %.3f\n", rate("nested", "omit2", 16000, "O"))
    println("F under fixed (minp CvM) by n, nested/crossed: ", join(["$n: " * f2(rate("nested", "fixed", n, "F")) * "/" * f2(rate("crossed", "fixed", n, "F")) for n in ns], ", "))
    alts = [r for r in rowsof(rates) if r.hypothesis != "H0" && num(r, :n) == 16000]
    scales = ("indicator", "minp", "c=1", "c=2", "c=10", "c=100", "c=1000")
    for s in ("CvM", "KS")
        means = [w => mean(f(r, :rate) for r in alts if r.statistic == s && r.weights == w) for w in scales]
        println("mean $s rejection rate over all processes and alternatives at n=16000: ", join(["$w " * f3(v) for (w, v) in means], ", "))
    end
    for (kind, procs) in (("O-type", ("O", "O_1", "O_2", "O_3")), ("F", ("F",)))
        sub = [r for r in alts if r.statistic == "CvM" && r.process in procs]
        means = [w => mean(f(r, :rate) for r in sub if r.weights == w) for w in scales]
        println("  $kind mean CvM at 16000: ", join(["$w " * f3(v) for (w, v) in means], ", "))
    end
    H0l = [f(r, :rate) for r in rowsof(rates) if r.hypothesis == "H0" && r.statistic == "CvM" && r.weights in ("indicator", "minp") && startswith(r.process, "O_")]
    @printf("largest null rate of a level-specific O_l (CvM, I/D): %.3f\n", maximum(H0l))
end

# ---------------------------------------------------------------- REML companion
reml = read("data/exp_pro/reml$SFX/rejection_rates.csv")
if reml !== nothing && rates !== nothing
    sect("REML companion (reml$SFX)")
    for w in ("indicator", "minp")
        xs = [f(r, :rate) for r in rowsof(reml) if r.hypothesis == "H0" && r.weights == w]
        @printf("REML mean null rate %s: %.3f (%d cells)\n", w, mean(xs), length(xs))
    end
    scen = Set((r.design, r.hypothesis) for r in rowsof(reml))
    mean_alt(src, n) = mean(f(r, :rate) for r in rowsof(src) if r.hypothesis != "H0" && num(r, :n) == n && r.statistic == "CvM" && r.weights in ("indicator", "minp") && (r.design, r.hypothesis) in scen)
    @printf("CvM power means at n=16000 over the REML scenarios: REML %.3f, ML %.3f\n", mean_alt(reml, 16000), mean_alt(rates, 16000))
end

# ---------------------------------------------------------------- exact against Gaussian
ex_rows = nothing; ex_cols = (:rate_GR, :rate_ER)
if startswith(SFX, "R")   # R marks: the exact cells of the pcompare run, whatever the whitener of F
    pc = read("data/exp_pro/pcompare/pcompare_rates.csv")
    if pc !== nothing
        sect("exact against Gaussian (pcompare, R marks)")
        cv = [r for r in rowsof(pc) if r.statistic == "CvM"]
        @printf("CvM cells %d; agreement mean %.3f, min %.3f\n", length(cv), mean(f(r, :agree_E_RP) for r in cv), minimum(f(r, :agree_E_RP) for r in cv))
        for n in (250, 1000, 4000)
            sub = [r for r in cv if num(r, :n) == n]
            diffs = [f(r, :rate_ER) - f(r, :rate_GR) for r in sub]
            alt = [f(r, :rate_ER) - f(r, :rate_GR) for r in sub if r.hypothesis != "H0"]
            @printf("  n=%d: reps %d, mean |p_E-p_G| %.3f, mean d %.3f, min q05(d) %.3f, largest |rate_E-rate_G| %.3f, under alternatives max(E-G) %+.3f min(E-G) %+.3f\n",
                n, maximum(num(r, :reps) for r in sub), mean(f(r, :mean_abs_dp_E_RP) for r in sub), mean(f(r, :mean_d) for r in sub), minimum(f(r, :q05_d) for r in sub),
                maximum(abs.(diffs)), maximum(alt), minimum(alt))
        end
        h0 = [r for r in rowsof(pc) if r.hypothesis == "H0" && r.weights in ("indicator", "minp")]
        for (col, lab) in ((:rate_ER, "exact"), (:rate_GR, "Gaussian"))
            xs = [f(r, col) for r in h0]
            lo = h0[argmin(xs)]; hi = h0[argmax(xs)]
            cell(r) = "$(r.design)/$(r.process)/$(r.statistic)/$(r.weights)/n=$(r.n)=" * f3(f(r, col))
            @printf("  null rates %s (both statistics, I/D, O-type, 3 n): min %.3f max %.3f over %d cells; the two extremes: %s, %s\n", lab, minimum(xs), maximum(xs), length(xs), cell(lo), cell(hi))
        end
        global ex_rows = pc
    end
else
    global ex_rows = read("data/exp_pro/exact/exact_rates_wide.csv"); global ex_cols = (:rate_gaussian, :rate_exact)
end

# ---------------------------------------------------------------- the size-summary table of the main text
if rates !== nothing && ex_rows !== nothing
    sect("size-summary table")
    # in the single-level design O_1 = O: counted once
    once(r) = !(r.design == "single" && r.process == "O_1")
    H0 = [r for r in rowsof(rates) if r.hypothesis == "H0" && r.weights in ("indicator", "minp") && once(r)]
    exH0 = [r for r in rowsof(ex_rows) if r.hypothesis == "H0" && r.weights in ("indicator", "minp") && once(r)]
    lines = String[]
    for d in DESIGNS
        cells = [rng([f(r, :rate) for r in H0 if r.design == d && r.weights == w]) for w in ("indicator", "minp")]
        append!(cells, [rng([f(r, ex_cols[2]) for r in exH0 if r.design == d && r.weights == w]) for w in ("indicator", "minp")])
        push!(lines, DNAME[d] * " & " * join(cells, " & ") * " \\\\")
    end
    nG = [count(r -> r.design == d && r.weights == "indicator", H0) for d in DESIGNS]
    nE = [count(r -> r.design == d && r.weights == "indicator", exH0) for d in DESIGNS]
    gsame = [f(r, ex_cols[1]) for r in exH0]; esame = [f(r, ex_cols[2]) for r in exH0]
    reps_ex = sort(unique(num(r, :reps) for r in exH0))
    repstxt = length(reps_ex) > 1 ? "$(maximum(reps_ex)) replicates ($(minimum(reps_ex)) at \$n=4000\$)" : "$(reps_ex[1]) replicates"
    cap = "\\caption{Null rejection rates at \$\\alpha=0.05\$: minimum / median / maximum over cells, a cell being one process at one sample size with one statistic (KS and CvM pooled), with indicator weights and with the minimum-\$p\$ rule. Gaussian secondary processes: all processes and all sample sizes, 5000 replicates per cell. " *
          "Exact test of Theorem~\\ref{thm:exact-main}: the \$O\$-type processes at \$n=250\$, \$1000\$ and \$4000\$, computed from the same draws by rescaling on the first " * repstxt *
          " (Supplementary Information, Tables~\\ref{S-tab:exact-simulation} and~\\ref{S-tab:exact-ks}). Each Gaussian entry summarises " *
          "$(minimum(nG))--$(maximum(nG)) cells and each exact entry $(minimum(nE))--$(maximum(nE)) (in the single-level design \$O_1=O\$ and is counted once)." *
          (SFX == "RS" ? " The \$F\$ cells of the three-level design at \$n\\ge16\\,000\$ use the structured factor of the one-level implementation in place of the symmetric root (Section~\\ref{S-sec:si-simulations})." : "") * "}"
    @printf("NUM Calibration: over the exact-test cells the Gaussian rates range from %.3f to %.3f and the exact ones from %.3f to %.3f; Monte Carlo s.e. %.3f (exact) against 0.003 (Gaussian)\n",
        minimum(gsame), maximum(gsame), minimum(esame), maximum(esame), sqrt(0.05 * 0.95 / minimum(reps_ex)))
    head = ["\\begin{table}[!htbp]", cap, "\\label{tab:size-summary}", "\\centering\\footnotesize\\setlength{\\tabcolsep}{4pt}",
        "\\begin{tabular}{@{}lcccc@{}}\\toprule", " & \\multicolumn{2}{c}{Gaussian secondary processes} & \\multicolumn{2}{c}{Exact test}\\\\",
        "\\cmidrule(lr){2-3}\\cmidrule(lr){4-5}", "Design & Indicator & Minimum-\$p\$ & Indicator & Minimum-\$p\$ \\\\\\midrule"]
    tex = join(vcat(head, lines, ["\\bottomrule\\end{tabular}", "\\end{table}"]), "\n") * "\n"
    out = projectdir("tables", "paper$SFX"); mkpath(out)
    write(joinpath(out, "size-summary.tex"), tex)
    paper_tables = joinpath(dirname(projectdir()), "tables")
    COPY && isdir(paper_tables) && write(joinpath(paper_tables, "size-summary.tex"), tex)
    print(tex)
end

# ---------------------------------------------------------------- localisation
loc = read("data/exp_pro/extraA$SFX/localisation.csv")
if loc !== nothing
    sect("localisation (extraA$SFX)")
    for n in (1000, 4000, 16000), w in ("minp", "indicator")
        sel = [r for r in rowsof(loc) if num(r, :n) == n && r.weights == w && r.hypothesis in ("slope1", "slope2")]
        isempty(sel) && continue
        println("n=$n $w: correct level alone ", join(["$(r.design)/$(r.hypothesis) " * f3(f(r, :correct_only)) for r in sel], ", "), "; wrong level alone max ", f3(maximum(f(r, :wrong_only) for r in sel)))
    end
    for r in rowsof(loc)
        r.hypothesis == "H0" && r.weights in ("indicator", "minp") && println("H0 $(r.design) n=$(r.n) $(r.weights): some O_l rejects ", f3(f(r, :anyOl)))
    end
end

# ---------------------------------------------------------------- stress (weak slopes)
stress = read("data/exp_pro/extraA$SFX/stress_rates.csv")
if stress !== nothing
    sect("weak slopes (extraA$SFX stress)")
    for r in rowsof(stress)
        occursin("weak", r.cell) && r.weights == "minp" && r.statistic == "CvM" && r.process in ("O_1", "O") &&
            println("$(r.design) s1=$(r.s1) $(r.process): ", f3(f(r, :rate)), " ($(r.reps) reps)")
    end
end

# ---------------------------------------------------------------- benchmark
bg = read("tables/benchmark$SFX/benchmark_rates_gof.csv"); bn = read("tables/benchmark$SFX/benchmark_rates_named.csv")
if bg !== nothing && bn !== nothing
    sect("benchmark (benchmark$SFX)")
    for d in ("nested", "crossed"), h in ("H0", "fixed", "slope1", "slope2"), n in (1000, 4000)
        g = [r.process => f(r, :rate) for r in rowsof(bg) if r.design == d && r.hypothesis == h && num(r, :n) == n && r.weights == "minp" && r.statistic == "CvM"]
        t = [r.test => f(r, :rate) for r in rowsof(bn) if r.design == d && r.hypothesis == h && num(r, :n) == n]
        println("$d $h n=$n: ", join(["$k " * f3(v) for (k, v) in g], ", "), " | named: ", join(["$k " * f3(v) for (k, v) in t], ", "))
    end
end

# ---------------------------------------------------------------- factorial
fa = read("data/exp_pro/factorial$SFX/factorial_rates.csv")
if fa !== nothing
    sect("factorial (factorial$SFX)")
    for r in rowsof(fa)
        r.statistic == "CvM" && r.weights in ("indicator", "minp") && r.process in ("F", "O_item") && r.S == "56" &&
            println("56x32 tau=$(r.tau) $(r.fit) $(r.process) $(r.weights): ", f(r, :degenerate) == 1 ? "identically zero" : f3(f(r, :rate)), " (singular ", f2(f(r, :singular)), ")")
    end
end

# ---------------------------------------------------------------- kb07
kb = read("data/exp_pro/application$SFX/kb07-tables.csv")
if kb !== nothing
    sect("kb07 (application$SFX)")
    ml = [r for r in rowsof(kb) if r.fit == "ML" && r.process != "F" && r.degenerate == "false"]
    g = Dict((r.model, r.process, r.weights) => r for r in ml if r.calibration == "gauss")
    dev = maximum(max(abs(f(r, :KS) - f(g[(r.model, r.process, r.weights)], :KS)), abs(f(r, :CvM) - f(g[(r.model, r.process, r.weights)], :CvM))) for r in ml if r.calibration == "exact")
    @printf("ML: max |p_exact - p_Gaussian| over nondegenerate O-type cells and all scale columns: %.3f\n", dev)
    for r in rowsof(kb)
        r.weights in ("indicator", "minp") && r.process in ("O", "O_item", "O_subj") && r.model in ("intercepts", "maximal, zero correlations") && r.fit == "ML" &&
            println("  $(r.model) $(r.process) $(r.weights) $(r.calibration): KS ", f3(f(r, :KS)), " CvM ", f3(f(r, :CvM)))
    end
    fits = read("data/exp_pro/application$SFX/kb07-fits.csv")
    fits !== nothing && println("  d by model (ML): ", join(["$(r.model) " * f3(f(r, :d)) for r in rowsof(fits) if r.fit == "ML"], ", "))
end

# ---------------------------------------------------------------- the constructed failure cases
gf = read("data/exp_pro/gaussian_failure/rates.csv")
if gf !== nothing
    sect("Gaussian failure cases")
    for r in rowsof(gf)
        r.weights in ("indicator", "minp") && @printf("%-26s %-4s %-9s: G %.3f E %.3f; d mean %.3f (q05 %.3f, q95 %.3f); r %s; singular %.2f; reps %s\n",
            r.case, r.statistic, r.weights, f(r, :size_G), f(r, :size_E), f(r, :mean_d), f(r, :q05_d), f(r, :q95_d), r.r, f(r, :singular), r.reps)
    end
end
