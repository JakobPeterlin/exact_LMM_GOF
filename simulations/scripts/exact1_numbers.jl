# Numbers quoted in the text of paper 1 from the exact1 study (data/exp_pro/<root>/rates.csv).
#   julia +1.12 --project=. scripts/exact1_numbers.jl [root=exact1]
using DrWatson
@quickactivate "GOFLMMSimulations"
using CSV, DataFrames, Printf, Statistics
using GOFLMMSimulations: DESIGNS, HYPOTHESES
kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
r = CSV.read(datadir("exp_pro", get(kv, :root, "exact1"), "rates.csv"), DataFrame)
for c in (:design, :law, :hypothesis, :process, :calibration, :statistic, :weights); r[!, c] = string.(r[!, c]); end
rp = CSV.read(datadir("exp_pro", get(kv, :root, "exact1"), "replicates.csv"), DataFrame)
const PERM_OK = Set([("single", "slope1"), ("nested", "slopes"), ("finite", "slope1")])
r = filter(x -> x.calibration != "perm" || endswith(x.design, "_int") || (x.design, x.hypothesis) in PERM_OK, r)
g(d, l, h, n, p, cal, st, w) = (x = filter(y -> y.design == d && y.law == l && y.hypothesis == h && y.n == n && y.process == p && y.calibration == cal && y.statistic == st && y.weights == w, r); isempty(x) ? NaN : first(x.rate))
nmax = maximum(r.n)
println("== null rates of the exact tests (Gaussian errors), all processes, n, statistics")
ex0 = filter(x -> x.law == "gauss" && x.hypothesis == "H0" && x.calibration == "exact" && x.weights in ("indicator", "minp") && !endswith(x.design, "_int"), r)
@printf("  min %.3f  median %.3f  max %.3f over %d cells; reps %d\n", minimum(ex0.rate), median(ex0.rate), maximum(ex0.rate), nrow(ex0), maximum(ex0.reps))
println("== singular fits under H0 at n = 250 (share), per design")
for d in string.(DESIGNS)
    x = filter(y -> string(y.design) == d && string(y.hypothesis) == "H0" && y.n == minimum(r.n) && string(y.law) == "gauss" && y.status == "ok", rp)
    isempty(x) || @printf("  %-8s %.2f\n", d, mean(x.singular))
end
println("== detection at n = $nmax (CvM min-p), nested: omitted subject slope / cluster slope; crossed: omitted item level")
@printf("  nested slope1: O_1 %.3f  O_2 %.3f  O %.3f  F %.3f\n", g("nested","gauss","slope1",nmax,"O_1","exact","CvM","minp"), g("nested","gauss","slope1",nmax,"O_2","exact","CvM","minp"), g("nested","gauss","slope1",nmax,"O","exact","CvM","minp"), g("nested","gauss","slope1",nmax,"F","exact","CvM","minp"))
@printf("  nested slope2: O_1 %.3f  O_2 %.3f  O %.3f  F %.3f\n", g("nested","gauss","slope2",nmax,"O_1","exact","CvM","minp"), g("nested","gauss","slope2",nmax,"O_2","exact","CvM","minp"), g("nested","gauss","slope2",nmax,"O","exact","CvM","minp"), g("nested","gauss","slope2",nmax,"F","exact","CvM","minp"))
@printf("  crossed omit2: O %.3f  O_1 %.3f  F %.3f;  nested omit2: O %.3f F %.3f\n", g("crossed","gauss","omit2",nmax,"O","exact","CvM","minp"), g("crossed","gauss","omit2",nmax,"O_1","exact","CvM","minp"), g("crossed","gauss","omit2",nmax,"F","exact","CvM","minp"), g("nested","gauss","omit2",nmax,"O","exact","CvM","minp"), g("nested","gauss","omit2",nmax,"F","exact","CvM","minp"))
@printf("  fixed (x1^2) at n=%d: nested F %.3f O %.3f; crossed F %.3f O %.3f\n", nmax, g("nested","gauss","fixed",nmax,"F","exact","CvM","minp"), g("nested","gauss","fixed",nmax,"O","exact","CvM","minp"), g("crossed","gauss","fixed",nmax,"F","exact","CvM","minp"), g("crossed","gauss","fixed",nmax,"O","exact","CvM","minp"))
println("== F under the random-part omissions (CvM min-p, n = $nmax): max over slope hypotheses and designs")
fs = filter(x -> x.law == "gauss" && x.hypothesis in ("slope1", "slope2", "slopes") && x.n == nmax && x.process == "F" && x.calibration == "exact" && x.statistic == "CvM" && x.weights == "minp" && !endswith(x.design, "_int"), r)
isempty(fs) || @printf("  %.3f (min %.3f)\n", maximum(fs.rate), minimum(fs.rate))
println("== level processes under H0: max rate of any O_l (CvM min-p) with two / three random levels at n = $nmax")
for d in ("nested", "crossed", "three")
    x = filter(y -> y.design == d && y.law == "gauss" && y.hypothesis == "H0" && y.n == nmax && startswith(y.process, "O_") && y.calibration == "exact" && y.statistic == "CvM" && y.weights == "minp", r)
    isempty(x) || @printf("  %-8s max %.3f\n", d, maximum(x.rate))
end
println("== mean CvM power (alternatives, Gaussian, exact) at n = $nmax: indicator vs min-p, KS too")
for st in ("CvM", "KS"), w in ("indicator", "minp")
    x = filter(y -> y.law == "gauss" && y.hypothesis != "H0" && y.n == nmax && y.calibration == "exact" && y.statistic == st && y.weights == w && !endswith(y.design, "_int"), r)
    isempty(x) || @printf("  %s %-9s %.3f\n", st, w, mean(x.rate))
end
println("== F exact vs Gaussian F (CvM min-p) under fixed at n = $nmax, per design")
for d in string.(DESIGNS)
    @printf("  %-8s F gauss %.3f  F exact %.3f\n", d, g(d,"gauss","fixed",nmax,"F","gauss","CvM","minp"), g(d,"gauss","fixed",nmax,"F","exact","CvM","minp"))
end
println("== permutation study at n = $nmax (CvM): H0 c=1 and min-p, O_E vs O_P; slope1 power")
for d in ("single_int", "nested_int", "finite_int"), l in ("gauss", "t3", "exp")
    @printf("  %-10s %-5s H0: O_E %.3f/%.3f  O_P %.3f/%.3f   slope1: O_E %.3f/%.3f  O_P %.3f/%.3f   fixed: O_E %.3f O_P %.3f\n", d, l,
        g(d,l,"H0",nmax,"O","exact","CvM","c=1"), g(d,l,"H0",nmax,"O","exact","CvM","minp"), g(d,l,"H0",nmax,"O","perm","CvM","c=1"), g(d,l,"H0",nmax,"O","perm","CvM","minp"),
        g(d,l,"slope1",nmax,"O","exact","CvM","c=1"), g(d,l,"slope1",nmax,"O","exact","CvM","minp"), g(d,l,"slope1",nmax,"O","perm","CvM","c=1"), g(d,l,"slope1",nmax,"O","perm","CvM","minp"),
        g(d,l,"fixed",nmax,"O","exact","CvM","minp"), g(d,l,"fixed",nmax,"O","perm","CvM","minp"))
end
println("== O_P in the main grid (intercept-only fits): single/slope1, nested/slopes, finite/slope1 at n = $nmax (CvM min-p): O_E vs O_P")
for (d, h) in PERM_OK
    @printf("  %s/%s: O_E %.3f  O_P %.3f\n", d, h, g(d,"gauss",h,nmax,"O","exact","CvM","minp"), g(d,"gauss",h,nmax,"O","perm","CvM","minp"))
end
