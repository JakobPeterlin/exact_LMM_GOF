## Rotations against Gaussian draws along the residual dimension r: small designs that grow until
## the calibrations agree.  Loaded on every worker by scripts/small_r.jl.
##
## Three situations in which r is small, each with one grouping factor (subjects), unit variances and
## standard normal covariates, as in scripts/gaussian_failure.jl:
##   short      m subjects with 3 observations, random intercept and slope on x1, fixed columns 1, x1;
##              rank[X, Z] = 2m, so r = m.
##   fixed20    m subjects with 5 observations, random intercept, p = 20 fixed columns (an intercept and
##              19 covariates); r = 4m − 19.
##   fixedprop  as fixed20 with p = m fixed columns, one for every five observations at every n;
##              r = 3m + 1.
## Hypotheses: H0 (the fitted model) and `quad`, which adds βq η² to the mean, η the true fixed
## prediction without its intercept divided by √(p − 1) (for `short` this is βq x1²).  The data of the
## two hypotheses of a replicate share every random draw.
##
## Each data set is fitted by ML and by REML.  For each fit, with R the projection off [X, Z],
## σ̂ the likelihood estimate and the n_p − 1 Gaussian vectors ξ_b of the package (the same for both
## fits), three calibrations of the projected processes O and O_∅ are computed from the same
## statistics T(·), which are positively homogeneous in the marks:
##   E     rotations:                       T(Ry)/‖Ry‖        against T(Rξ_b)/‖Rξ_b‖
##   Grms  Gaussian draws, residual scale:  T(Ry) √r/‖Ry‖     against T(Rξ_b)      (the companion paper)
##   Glik  Gaussian draws, likelihood scale: T(Ry)/σ̂          against T(Rξ_b)      (the package's own p-value)
## For O the package's p-values are compared with Glik as a check of the chain (`max_dev`).

const SMALLR_SEED = 20261126
const SMALLR_CASES = (
    short=(id=1, label="short series", per=3, slope=true, p=m -> 2, ms=[6, 12, 25, 50, 100, 200, 400], βq=0.3),
    fixed20=(id=2, label="20 fixed effects", per=5, slope=false, p=m -> 20, ms=[8, 10, 20, 40, 80, 160, 320], βq=0.15),
    fixedprop=(id=3, label="fixed effects in proportion", per=5, slope=false, p=m -> m, ms=[5, 10, 20, 40, 80, 160], βq=0.15),
)
const SMALLR_HYPOTHESES = (:H0, :quad)
const SMALLR_FITS = ("ML", "REML")
const SMALLR_PROCESSES = ("O", "O_0")
const SMALLR_STATISTICS = ("KS", "CvM")
const SMALLR_CALIBRATIONS = ("E", "Grms", "Glik")

Base.@kwdef struct SmallRJob
    case::Symbol
    m::Int
    hypothesis::Symbol
    chunk::Int
    reps::UnitRange{Int}
    n_p::Int = 1000
    βq::Float64 = NaN                              # NaN: the default of the case
end

smallr_root() = datadir("sims", get(ENV, "SMALLR_ROOT", "small_r"))
smallr_file(job::SmallRJob) = joinpath(smallr_root(), string(job.case), string(job.hypothesis), savename((; m=job.m, chunk=job.chunk), "jld2"))
smallr_seed(case, m, rep) = SMALLR_SEED + 10^12 * SMALLR_CASES[case].id + 10^7 * m + 10 * rep   # + 0 data, + 1 secondary draws

"The data of one replicate: the null response and η² (η the standardised fixed prediction), in a DataFrame with x1, …, x_{p−1}."
function smallr_data(case::Symbol, m::Integer, rep::Integer)
    c = SMALLR_CASES[case]
    rng = MersenneTwister(smallr_seed(case, m, rep))
    n = c.per * m; p = c.p(m)
    subj = repeat(1:m; inner=c.per)
    X = randn(rng, n, p - 1)
    b0 = randn(rng, m)
    e = randn(rng, n)
    b1 = c.slope ? 0.75 .* randn(rng, m) : zeros(m)
    lin = vec(sum(X; dims=2))
    y = 1.0 .+ lin .+ b0[subj] .+ b1[subj] .* X[:, 1] .+ e
    df = DataFrame(y=y, subj=string.(subj))
    for j in 1:(p - 1)
        df[!, Symbol("x$j")] = X[:, j]
    end
    return df, (lin ./ sqrt(p - 1)) .^ 2
end

function smallr_formula(case::Symbol, m::Integer)
    c = SMALLR_CASES[case]
    xs = [Symbol("x$j") for j in 1:(c.p(m) - 1)]
    fixed = Expr(:call, :+, 1, xs...)
    re = c.slope ? :((1 + x1 | subj)) : :((1 | subj))
    return eval(:(@formula(y ~ $fixed + $re)))
end

"p-values of the scale columns and of the minimum-p rule for the statistics `Ts` (one vector per scale, the observed first) after multiplying row b by `s[b]`."
function scaled_pvalues!(out, Ts, s, fin)
    scaled = [T .* s for T in Ts]
    for k in eachindex(scaled)
        out[k] = mc_pvalue(scaled[k])
    end
    out[length(scaled) + 1] = minp_rule([scaled[k] for k in fin])[1]
    return out
end

"""
    run_smallr_job(job) -> (P, replicates)

`P[i, fit, process, statistic, weights, calibration]` (Float32) holds the p-values of replicate
`job.reps[i]`; the weights are the scales `SCALES` followed by the minimum-p rule over the finite
ones.  `replicates` has one row per replicate and fit with r, d = ‖Ry‖/(σ̂√r), σ̂, the singular flag,
the largest deviation of Glik from the package's p-values of O, and the status.
"""
function run_smallr_job(job::SmallRJob)
    (; case, m, hypothesis, n_p) = job
    c = SMALLR_CASES[case]
    βq = hypothesis == :H0 ? 0.0 : (isnan(job.βq) ? c.βq : job.βq)
    f = smallr_formula(case, m)
    fin = [k for k in eachindex(SCALES) if isfinite(SCALES[k])]
    nw = length(SCALES) + 1
    P = fill(NaN32, length(job.reps), length(SMALLR_FITS), length(SMALLR_PROCESSES), 2, nw, length(SMALLR_CALIBRATIONS))
    rp = (rep=Int[], fit=String[], r=Int[], d=Float64[], sigma=Float64[], singular=Bool[], max_dev=Float64[], status=String[])
    push_rp!(args...) = foreach(((v, x),) -> push!(v, x), zip(rp, args))
    ws = nothing
    buf = zeros(nw)
    for (i, rep) in enumerate(job.reps)
        df, η2 = smallr_data(case, m, rep)
        βq == 0 || (df.y .+= βq .* η2)
        for (a, fitname) in enumerate(SMALLR_FITS)
            try
                fm = fit(MixedModel, f, df; REML=(fitname == "REML"), progress=false)
                lmm0 = projection_model(fm; projection=:P1, whitening=:symmetric)
                Random.seed!(smallr_seed(case, m, rep) + 1)             # the same secondary draws for both fits
                g = ws === nothing ? gof(lmm0, n_p, SCALES; relative=true, processes=false) : gof(ws, lmm0, SCALES; relative=true)
                ws = g
                lmm = g.lmm
                N = Int(lmm.N); σ = lmm.σ; y = lmm.y
                Fq = qr(hcat(Matrix(lmm.X), Matrix(sparse_Z(lmm))), ColumnNorm())
                dR = abs.(diag(Fq.R)); k = count(dR .> dR[1] * 1e-9)
                U = Matrix(Fq.Q)[:, 1:k]; r = N - k
                Ry = y - U * (U' * y)
                E = xi0_rows(g); E .-= (E * U) * U'
                E[1, :] = Ry
                norms = vec(sqrt.(sum(abs2, E; dims=2)))
                d = norms[1] / (σ * sqrt(r))
                sE = 1 ./ norms
                sRms = ones(n_p); sRms[1] = sqrt(r) / norms[1]
                sLik = ones(n_p); sLik[1] = 1 / σ
                maxdev = 0.0
                for (j, proc) in enumerate((g.procsO, g.procsF))
                    ks, cv = process_statistics(E, proc)
                    for (s, Ts) in enumerate((ks, cv)), (q, sc) in enumerate((sE, sRms, sLik))
                        scaled_pvalues!(buf, Ts, sc, fin)
                        P[i, a, j, s, :, q] .= buf
                        if j == 1 && q == 3                               # the package's Gaussian p-values of O
                            for kk in eachindex(SCALES)
                                maxdev = max(maxdev, abs(buf[kk] - g.p_vals[s, 2, kk]))
                            end
                            maxdev = max(maxdev, abs(buf[nw] - g.p_minp[s, 2]))
                        end
                    end
                end
                push_rp!(rep, fitname, r, d, σ, issingular(fm), maxdev, "ok")
            catch err
                err isa InterruptException && rethrow()
                push_rp!(rep, fitname, 0, NaN, NaN, false, NaN, first(sprint(showerror, err), 300))
            end
        end
    end
    return P, DataFrame(rp)
end

function run_and_save_smallr(job::SmallRJob)
    file = smallr_file(job)
    isfile(file) && return 0.0
    mkpath(dirname(file))
    t = @elapsed (P, replicates) = run_smallr_job(job)
    wsave(file, Dict("P" => P, "replicates" => replicates, "case" => string(job.case), "m" => job.m, "hypothesis" => string(job.hypothesis),
        "reps" => [first(job.reps), last(job.reps)], "n_p" => job.n_p, "betaq" => job.hypothesis == :H0 ? 0.0 : (isnan(job.βq) ? SMALLR_CASES[job.case].βq : job.βq),
        "julia" => string(VERSION), "date" => string(now()), "host" => gethostname()))
    return t
end

function smallr_jobs(; reps=10000, reps_alt=reps, chunk=250, n_p=1000, cases=keys(SMALLR_CASES), hypotheses=SMALLR_HYPOTHESES)
    jobs = SmallRJob[]
    for case in cases, m in SMALLR_CASES[case].ms, hypothesis in hypotheses
        nrep = hypothesis == :H0 ? reps : reps_alt
        for ch in 1:cld(nrep, chunk)
            push!(jobs, SmallRJob(; case, m, hypothesis, chunk=ch, reps=((ch - 1) * chunk + 1):min(ch * chunk, nrep), n_p))
        end
    end
    return jobs
end

"""
    collect_smallr(; αs=(0.01, 0.05, 0.10)) -> (rates, cells)

`rates`: one row per case, m, hypothesis, fit, process, statistic, weights and calibration with the
rejection rates, the number of replicates, and, at α = 0.05, the difference to the rotations on the
same replicates with its paired standard error.  `cells`: one row per case, m, hypothesis and fit
with n, p, r, the mean and the 5% and 95% quantiles of d, the singular share, failures and the
largest deviation of Glik from the package's p-values.
"""
function collect_smallr(; αs=(0.01, 0.05, 0.10))
    root = smallr_root()
    Ps = Dict{Tuple{String,Int,String},Vector{Any}}()
    Rs = Dict{Tuple{String,Int,String},Vector{DataFrame}}()
    for (dir, _, files) in walkdir(root), fl in files
        endswith(fl, ".jld2") || continue
        d = wload(joinpath(dir, fl))
        key = (d["case"], Int(d["m"]), d["hypothesis"])
        push!(get!(Ps, key, Any[]), d["P"]); push!(get!(Rs, key, DataFrame[]), d["replicates"])
    end
    isempty(Ps) && error("no results in $root")
    labels_w = [[weights_label(λ, true) for λ in SCALES]; "minp"]
    rates = NamedTuple[]; cells = NamedTuple[]
    tol = 1e-5   # the p-values are multiples of 1/n_p stored as Float32: 0.05f0 > 0.05, so compare with a tolerance
    for (key, parts) in Ps
        case, m, hyp = key
        c = SMALLR_CASES[Symbol(case)]
        P = cat(parts...; dims=1)
        rp = reduce(vcat, Rs[key])
        for (a, fitname) in enumerate(SMALLR_FITS)
            ok = filter(x -> x.fit == fitname && x.status == "ok", rp)
            nfail = count(x -> x.fit == fitname && x.status != "ok", eachrow(rp))
            push!(cells, (; case, m, hypothesis=hyp, fit=fitname, n=c.per * m, p=c.p(m), r=isempty(ok.r) ? 0 : first(ok.r), r_const=length(unique(ok.r)) <= 1,
                reps=nrow(ok), failed=nfail, mean_d=mean(ok.d), q05_d=quantile(ok.d, 0.05), q95_d=quantile(ok.d, 0.95),
                singular=mean(ok.singular), max_dev=maximum(ok.max_dev)))
            for (j, process) in enumerate(SMALLR_PROCESSES), (s, statistic) in enumerate(SMALLR_STATISTICS), (w, weights) in enumerate(labels_w)
                pe = P[:, a, j, s, w, 1]
                keep = .!isnan.(pe)
                for (q, calibration) in enumerate(SMALLR_CALIBRATIONS)
                    pq = P[keep, a, j, s, w, q]
                    nn = length(pq)
                    rej = pq .<= αs[2] + tol; rejE = pe[keep] .<= αs[2] + tol
                    b = count(rej .& .!rejE); cc = count(.!rej .& rejE)
                    push!(rates, (; case, m, hypothesis=hyp, fit=fitname, process, statistic, weights, calibration, reps=nn,
                        rate01=mean(pq .<= αs[1] + tol), rate05=mean(rej), rate10=mean(pq .<= αs[3] + tol),
                        se05=sqrt(mean(rej) * (1 - mean(rej)) / nn), diff05=(b - cc) / nn, se_diff05=sqrt(b + cc - (b - cc)^2 / nn) / nn))
                end
            end
        end
    end
    rates = sort!(DataFrame(rates), [:case, :hypothesis, :fit, :process, :statistic, :weights, :m, :calibration])
    cells = sort!(DataFrame(cells), [:case, :hypothesis, :fit, :m])
    return rates, cells
end
