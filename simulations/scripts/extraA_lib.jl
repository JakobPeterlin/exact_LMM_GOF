## Additional studies for the Biometrika draft paper1_A (2026-10-08): robustness to non-Gaussian
## errors and random effects, targeted and generic comparators on the paper's own replicates,
## stress designs, a fully refitted parametric bootstrap reference, and the joint-decision
## (localisation) analysis of the certified main study.  Loaded on every worker by
## scripts/extraA.jl.  Nothing here modifies the vendored package or the existing results.

const EXTRA_SEED = 20261008
"Largest shares f of the points in a smoothing window (`scales = :points`); the data-driven rules run over these."
const POINT_SHARES = [0.1, 0.05, 0.02, 0.01]
const PAPER_SEED = 20260925                  # the seed of the paper configuration (configs.jl)
const DIST = MixedModels.Distributions
const SM = MixedModels.StatsModels
const CA = GOFLMM.CategoricalArrays

Base.@kwdef struct ExtraJob
    study::String
    cell::String                             # file stem of the cell
    design::Symbol
    hypothesis::Symbol
    n::Int
    reps::UnitRange{Int}
    chunk::Int
    dist::Symbol = :gauss                    # :gauss, :t3, :exp (errors), :re_t3 (random effects)
    effects::NamedTuple = DEFAULT_EFFECTS
    unequal::Bool = false                    # unequal consecutive subject blocks (level 1)
    xcorr::Float64 = 0.0                     # x2 <- ρ x1 + (1 - ρ) x2 (correlated covariates)
    n_p::Int = 1000
    B::Int = 199                             # bootstrap draws (boot study only)
    multiplier::Symbol = :gaussian           # secondary processes: :gaussian (paper) or :rademacher (wild bootstrap)
    projection::Symbol = PROJECTION[]        # residual projection of the O processes: :P (paper) or :P1 (off [Z, X])
    scales::Symbol = :relative               # smoothing: :relative (the paper's λ = c / I) or :points (windows of at most a share f of the points)
    shares::Vector{Float64} = POINT_SHARES   # the shares f with :points
    seed::Int = EXTRA_SEED
end

job_dict(job::ExtraJob) = Dict(string(k) => (k == :reps ? [first(job.reps), last(job.reps)] : (k == :effects ? Dict(string(a) => b for (a, b) in pairs(job.effects)) : getfield(job, k))) for k in fieldnames(ExtraJob))

## ---------------------------------------------------------------- non-Gaussian draws

"Student t with three degrees of freedom, scaled to unit variance."
function draw_t3!(v::AbstractArray)
    @inbounds for i in eachindex(v)
        c = randn()^2 + randn()^2 + randn()^2
        v[i] = randn() / sqrt(c / 3) / sqrt(3.0)
    end
    return v
end

"Contaminated normal: N(0, 1/2.8) with probability 0.9 and N(0, 9/2.8) with probability 0.1 (unit variance)."
function draw_mix!(v::AbstractArray)
    @inbounds for i in eachindex(v)
        v[i] = randn() * (rand() < 0.9 ? 1.0 : 3.0) / sqrt(2.8)
    end
    return v
end

"Centred standard exponential (skewness 2, unit variance)."
function draw_exp!(v::AbstractArray)
    @inbounds for i in eachindex(v)
        v[i] = -log(rand()) - 1.0
    end
    return v
end

"Assemble y = Xβ + ε + Σ_l Z_l b_l from the draws stored in `lmm` (update_y! without redrawing)."
function assemble_y!(lmm)
    mul!(lmm.y, lmm.X, lmm.β)
    lmm.y .+= lmm.ϵ
    for ran_ef in lmm.ran_efs
        for i = 1:ran_ef.n
            idx = GOFLMM.indexes_i(ran_ef, i)
            mul!(view(lmm.y2, idx), ran_ef.Z[:, idx]', ran_ef.bs[:, i])
            @inbounds for k in idx
                lmm.y[k] += lmm.y2[k]
            end
        end
    end
    return lmm
end

"Reassign level `l` to consecutive blocks of unequal sizes (proportional to 0.2 + Exp(1))."
function refs_unequal!(lmm, l)
    ran_ef = lmm.ran_efs[l]
    m, N = Int(ran_ef.n), Int(lmm.N)
    w = [0.2 - log(rand()) for _ in 1:m]
    cw = cumsum(w) ./ sum(w)
    refs = ran_ef.groups.refs
    for j in 1:N
        refs[j] = clamp(searchsortedfirst(cw, j / N), 1, m)
    end
    GOFLMM.update_groups!(ran_ef.groups, refs, ran_ef.groups.k)
    return lmm
end

"Replace x2 by ρ x1 + (1 − ρ) x2, recompute x1² and the random-effect covariates."
function correlate_x2!(lmm, levels, ρ)
    X = lmm.X
    @views X[:, 3] .= ρ .* X[:, 2] .+ (1 - ρ) .* X[:, 3]
    size(X, 2) >= 4 && (@views X[:, 4] .= X[:, 2] .^ 2)
    for (l, lv) in enumerate(levels)
        copyto!(lmm.ran_efs[l].Z, view(X, :, lv.zcols)')
    end
    return lmm
end

"Draw a data set of the scenario `sc` for `job`: the paper's Gaussian draw, then the modifications."
function draw_data!(lmd, sc, job::ExtraJob)
    redraw!(lmd, sc.levels)
    changed = false
    if job.xcorr > 0
        correlate_x2!(lmd, sc.levels, job.xcorr); changed = true
    end
    if job.unequal
        refs_unequal!(lmd, 1); changed = true
    end
    d = job.dist
    if d in (:t3, :both_t3)
        draw_t3!(lmd.ϵ); lmd.ϵ .*= lmd.σ; changed = true
    elseif d in (:exp, :both_exp)
        draw_exp!(lmd.ϵ); lmd.ϵ .*= lmd.σ; changed = true
    elseif d == :mix
        draw_mix!(lmd.ϵ); lmd.ϵ .*= lmd.σ; changed = true
    end
    if d in (:re_t3, :both_t3)
        for re in lmd.ran_efs
            draw_t3!(re.bs2); mul!(re.bs, re.D, re.bs2)
        end
        changed = true
    elseif d in (:re_exp, :both_exp)
        for re in lmd.ran_efs
            draw_exp!(re.bs2); mul!(re.bs, re.D, re.bs2)
        end
        changed = true
    end
    changed && assemble_y!(lmd)
    return lmd
end

## ---------------------------------------------------------------- scenarios

"Few subjects of unequal size crossed at random with many items: a = round(n^0.4), b = round(n/a)."
function unbalanced_crossed_levels(hypothesis, n, e)
    a = round(Int, n^0.4)
    b = round(Int, n / a)
    kfit1 = hypothesis in (:slope1, :slopes, :fixed_slope1) ? 1 : 2
    kfit2 = hypothesis in (:slope2, :slopes) ? 1 : 2
    D(d, s) = [d 0.0; 0.0 s]
    return [LevelDesign(:subject, a, :blocks, [1, 2], D(e.d1, e.s1); kfit=kfit1),
        LevelDesign(:item, b, :shuffled, [1, 3], D(e.d2, e.s2); kfit=kfit2, omit=hypothesis == :omit2)]
end

function scenario(job::ExtraJob)
    e = job.effects
    if job.design == :xcrossed
        fixed_alt = job.hypothesis in (:fixed, :fixed_slope1)
        return (; design=:xcrossed, hypothesis=job.hypothesis, n=job.n,
            levels=unbalanced_crossed_levels(job.hypothesis, job.n, e),
            β=[e.β; fixed_alt ? e.βq : 0.0], σ=e.σ, mfit=3, names=[:subject, :item])
    end
    return build_scenario(job.design, job.hypothesis, job.n, e)
end

design_id(job::ExtraJob) = DESIGN_ID[job.design == :xcrossed ? :crossed : job.design]
extra_seed(job::ExtraJob, r) = ((Int128(job.seed) * 100 + design_id(job)) * 10^8 + job.n) * 10^6 + r

## ---------------------------------------------------------------- the tests on modified data

"The absolute scale whose windows [v_j, v_j + 1/λ) hold at most a share `f` of the sorted values `v`."
function points_scale(v, f)
    k = floor(Int, f * length(v))
    return 1 / minimum(v[j+k] - v[j] for j in 1:length(v)-k)
end

"""
The tests with λ = ∞ and windows of at most a share f of the points, f ∈ `job.shares`: every process
gets λ_f = 1 / min_j (v_{j+k} − v_j), k = ⌊f N⌋, from its own sorted ordering values v. `ws` is a
previous result whose workspace is reused (or `nothing`).
"""
function gof_points(ws, lmm, job::ExtraJob)
    if ws !== nothing && GOFLMM.same_dimensions(ws, lmm)
        g = ws
        GOFLMM.reset!(g, lmm)
    else
        # placeholder scales (∞ and one finite scale per share), replaced per process below
        g = GOFLMM.prepare_gof(lmm, job.n_p, [Inf; eachindex(job.shares)], job.multiplier, false, false)
    end
    for pr in (g.procsF, g.procsO, g.procsO_ls...)
        pr.smoothers[2:end] = [GOFLMM.Smoother(pr.y, points_scale(pr.y, f)) for f in job.shares]
    end
    return GOFLMM.gof!(g)
end

"One cell of the robust or stress studies: the paper's tests (all scales, both rules) on modified data."
function run_tests_job(job::ExtraJob)
    sc = scenario(job)
    points = job.scales == :points
    λs = points ? [Inf; job.shares] : SCALES          # with :points, the shares f (as recorded)
    label(λ) = points ? (isinf(λ) ? "indicator" : @sprintf("f=%g", λ)) : weights_label(λ, true)
    lmd = paper_lmm(sc.levels, job.n, sc.β, sc.σ; mfit=sc.mfit)
    ws = nothing
    out = (rep=Int[], weights=String[], process=String[], statistic=String[], p=Float64[],
        c_sel=Float64[], singular=Bool[], t_fit=Float64[], t_gof=Float64[], status=String[])
    push_row!(args...) = foreach(((v, x),) -> push!(v, x), zip(out, args))

    for r in job.reps
        Random.seed!(extra_seed(job, r))
        try
            draw_data!(lmd, sc, job)
            t_fit = @elapsed fm = GOFLMM.fit(lmd; REML=false, progress=false)
            lmm = GOFLMMSimulations.projection_model(fm; projection=job.projection)   # the whitener from GOFLMM_WHITENING
            labels = process_labels(fm)
            singular = issingular(fm)
            t_gof = @elapsed g = points ? gof_points(ws, lmm, job) :
                                 ws === nothing ? gof(lmm, job.n_p, λs; relative=true, processes=false, multiplier=job.multiplier) :
                                 gof(ws, lmm, λs; relative=true)
            ws = job.projection == :P ? g : nothing
            for (k, λ) in enumerate(λs), (j, lab) in enumerate(labels), (s, stat) in enumerate(("KS", "CvM"))
                push_row!(r, label(λ), lab, stat, g.p_vals[s, j, k], NaN, singular, t_fit, t_gof, "ok")
            end
            for (j, lab) in enumerate(labels), (s, stat) in enumerate(("KS", "CvM"))
                k = g.k_adapt[s, j]
                push_row!(r, "adaptive", lab, stat, g.p_adapt[s, j], k > 0 ? λs[k] : NaN, singular, t_fit, t_gof, "ok")
                k = g.k_minp[s, j]
                push_row!(r, "minp", lab, stat, g.p_minp[s, j], k > 0 ? λs[k] : NaN, singular, t_fit, t_gof, "ok")
            end
        catch err
            err isa InterruptException && rethrow()
            push_row!(r, "", "", "", NaN, NaN, false, NaN, NaN, first(sprint(showerror, err), 300))
        end
    end
    return DataFrame(out)
end

## ---------------------------------------------------------------- comparators on the paper's replicates

"The data of the paper's replicate `r` as a data frame with explicit columns."
function paper_dataframe(lmd)
    df = DataFrame(y=copy(lmd.y), x1=lmd.X[:, 2], x2=lmd.X[:, 3])
    df.x1sq = df.x1 .^ 2
    for (l, re) in enumerate(lmd.ran_efs)
        df[!, "g$l"] = CA.categorical(copy(re.groups.refs))
    end
    return df
end

"Reduced (fitted) model, full (correct) model and the RESET augmentation of the reduced model."
function comparator_formulas(hypothesis)
    t = SM.term
    y, x1, x2, q, g1, g2 = t("y"), t("x1"), t("x2"), t("x1sq"), t("g1"), t("g2")
    e2, e3 = t("eta2"), t("eta3")
    fixed_red = t(1) + x1 + x2
    fixed_full = t(1) + x1 + x2 + q
    re1(slope) = slope ? ((t(1) + x1) | g1) : (t(1) | g1)
    re2(slope) = slope ? ((t(1) + x2) | g2) : (t(1) | g2)
    if hypothesis == :fixed
        return (red=(y ~ fixed_red + re1(true) + re2(true)), full=(y ~ fixed_full + re1(true) + re2(true)),
            reset=(y ~ fixed_red + e2 + e3 + re1(true) + re2(true)), df=1)
    elseif hypothesis == :slope1
        return (red=(y ~ fixed_red + re1(false) + re2(true)), full=(y ~ fixed_red + re1(true) + re2(true)),
            reset=(y ~ fixed_red + e2 + e3 + re1(false) + re2(true)), df=2)
    elseif hypothesis == :slope2
        return (red=(y ~ fixed_red + re1(true) + re2(false)), full=(y ~ fixed_red + re1(true) + re2(true)),
            reset=(y ~ fixed_red + e2 + e3 + re1(true) + re2(false)), df=2)
    elseif hypothesis == :H0
        return (red=(y ~ fixed_red + re1(true) + re2(true)), full=(y ~ fixed_full + re1(true) + re2(true)),
            reset=(y ~ fixed_red + e2 + e3 + re1(true) + re2(true)), df=1)
    end
    throw(ArgumentError("no comparator for :$hypothesis"))
end

"""
Targeted likelihood-ratio test of the omitted term (the correct model against the fitted one), the
generic RESET lack-of-fit test of the fixed part (squares and cubes of the fixed-part fitted values),
and the paper's tests, all on the paper's replicate `r` (same seed, same data).
"""
function run_comparator_job(job::ExtraJob)
    sc = build_scenario(job.design, job.hypothesis, job.n, job.effects)
    lmd = paper_lmm(sc.levels, job.n, sc.β, sc.σ; mfit=sc.mfit)
    fs = comparator_formulas(job.hypothesis)
    out = (rep=Int[], lrt=Float64[], df=Int[], p_lrt_naive=Float64[], p_lrt_mix=Float64[], reset=Float64[],
        p_reset=Float64[], singular_red=Bool[], singular_full=Bool[],
        p_F_ind=Float64[], p_O_ind=Float64[], p_O1_ind=Float64[], p_O2_ind=Float64[],
        p_F_minp=Float64[], p_O_minp=Float64[], p_O1_minp=Float64[], p_O2_minp=Float64[],
        t_fit=Float64[], t_lrt=Float64[], t_gof=Float64[], status=String[])
    push_row!(args...) = foreach(((v, x),) -> push!(v, x), zip(out, args))
    ws = nothing
    λs = SCALES
    icvm = 2

    for r in job.reps
        Random.seed!(replicate_seed(PAPER_SEED, job.design, job.n, r))
        try
            redraw!(lmd, sc.levels)
            df = paper_dataframe(lmd)
            t_fit = @elapsed mr = fit(MixedModel, fs.red, df; REML=false, progress=false)
            t_lrt = @elapsed begin
                mf = fit(MixedModel, fs.full, df; REML=false, progress=false)
                T = max(2 * (loglikelihood(mf) - loglikelihood(mr)), 0.0)
                η = modelmatrix(mr) * coef(mr)
                η .-= mean(η)
                df.eta2 = η .^ 2
                df.eta3 = η .^ 3
                mres = fit(MixedModel, fs.reset, df; REML=false, progress=false)
                Tr = max(2 * (loglikelihood(mres) - loglikelihood(mr)), 0.0)
            end
            if fs.df == 1
                p_naive = DIST.ccdf(DIST.Chisq(1), T)
                p_mix = p_naive
            else
                p_naive = DIST.ccdf(DIST.Chisq(2), T)
                p_mix = 0.5 * DIST.ccdf(DIST.Chisq(1), T) + 0.5 * DIST.ccdf(DIST.Chisq(2), T)
            end
            p_reset = DIST.ccdf(DIST.Chisq(2), Tr)
            lmm = GOFLMMSimulations.projection_model(mr)   # the paper's marks and whitener (GOFLMM_PROJECTION, GOFLMM_WHITENING)
            labels = process_labels(mr)
            t_gof = @elapsed g = ws === nothing ? gof(lmm, job.n_p, λs; relative=true, processes=false) :
                                 gof(ws, lmm, λs; relative=true)
            ws = g
            pj(lab) = findfirst(==(lab), labels)
            kind = findfirst(isinf, λs)
            pind(lab) = (j = pj(lab); j === nothing ? NaN : g.p_vals[icvm, j, kind])
            pminp(lab) = (j = pj(lab); j === nothing ? NaN : g.p_minp[icvm, j])
            push_row!(r, T, fs.df, p_naive, p_mix, Tr, p_reset, issingular(mr), issingular(mf),
                pind("F"), pind("O"), pind("O_1"), pind("O_2"), pminp("F"), pminp("O"), pminp("O_1"), pminp("O_2"),
                t_fit, t_lrt, t_gof, "ok")
        catch err
            err isa InterruptException && rethrow()
            push_row!(r, NaN, 0, NaN, NaN, NaN, NaN, false, false, NaN, NaN, NaN, NaN, NaN, NaN, NaN, NaN,
                NaN, NaN, NaN, first(sprint(showerror, err), 300))
        end
    end
    return DataFrame(out)
end

## ---------------------------------------------------------------- fully refitted parametric bootstrap

"Per-scale ranks and the minimum-p combination of an array `T` (rows: observed first, then draws)."
function minp_rank(T::AbstractMatrix)
    N, J = size(T)
    p = similar(T)
    for c in 1:J, b in 1:N
        p[b, c] = count(x -> x >= T[b, c], view(T, :, c)) / N
    end
    M = vec(minimum(p; dims=2))
    return count(x -> x <= M[1], M) / N
end

"""
Random-slope detection with Gaussian data: the model without the subject slope is fitted to data
generated with slope standard deviation `effects.s1` (0: the fitted model is correct).  The paper's
statistics are calibrated (i) by the secondary processes and (ii) by a parametric bootstrap that
simulates from the fitted model and refits everything for each of `B` draws, for the indicator
weights, every fixed scale and the minimum-p rule; the targeted likelihood-ratio test of the slope
is calibrated by the chi-square mixture and by the same bootstrap.
"""
function run_boot_job(job::ExtraJob)
    sc = build_scenario(job.design, job.hypothesis, job.n, job.effects)
    lmd = paper_lmm(sc.levels, job.n, sc.β, sc.σ; mfit=sc.mfit)
    fs = comparator_formulas(job.hypothesis)
    λs = SCALES
    out = (rep=Int[], process=String[], statistic=String[], weights=String[], p_secondary=Float64[], p_boot=Float64[],
        singular=Bool[], singular_boot=Float64[], t_rep=Float64[], status=String[])
    push_row!(args...) = foreach(((v, x),) -> push!(v, x), zip(out, args))
    rng = MersenneTwister(0)
    fin = [k for k in eachindex(λs) if isfinite(λs[k])]
    kind = findfirst(isinf, λs)

    for r in job.reps
        Random.seed!(replicate_seed(PAPER_SEED, job.design, job.n, r))
        t_rep = @elapsed try
            redraw!(lmd, sc.levels)
            fm = GOFLMM.fit(lmd; REML=false, progress=false)
            labels = process_labels(fm)
            df = paper_dataframe(lmd)
            mf = fit(MixedModel, fs.full, df; REML=false, progress=false)
            Tlrt = max(2 * (loglikelihood(mf) - loglikelihood(fm)), 0.0)
            p_mix = 0.5 * DIST.ccdf(DIST.Chisq(1), Tlrt) + 0.5 * DIST.ccdf(DIST.Chisq(2), Tlrt)
            g = gof(projection_model(fm), job.n_p, λs; relative=true, processes=false)
            nproc = length(labels)
            Tall = zeros(job.B + 1, 2, nproc, length(λs))
            Tall[1, :, :, :] .= g.stats[:, 1, :, :]
            Tl = zeros(job.B + 1)
            Tl[1] = Tlrt
            y0 = copy(fm.y)
            # parameters of the original fit: every bootstrap draw is simulated from these, not
            # from the previous refit (simulate! defaults to the model's current values)
            β0, σ0, θ0 = copy(fixef(fm)), fm.σ, copy(fm.θ)
            nsing = 0
            Random.seed!(rng, extra_seed(job, r) % Int64)
            for b in 1:job.B
                simulate!(rng, fm; β=β0, σ=σ0, θ=θ0)
                refit!(fm; progress=false)
                nsing += issingular(fm)
                refit!(mf, copy(fm.y); progress=false)
                Tl[b+1] = max(2 * (loglikelihood(mf) - loglikelihood(fm)), 0.0)
                gb = gof(projection_model(fm), 2, λs; relative=true, processes=false)
                Tall[b+1, :, :, :] .= gb.stats[:, 1, :, :]
            end
            refit!(fm, y0; progress=false)
            sing = issingular(fm)
            fsing = nsing / job.B
            for (j, lab) in enumerate(labels), (s, stat) in enumerate(("KS", "CvM"))
                for k in eachindex(λs)
                    pb = count(x -> x >= Tall[1, s, j, k], view(Tall, :, s, j, k)) / (job.B + 1)
                    push_row!(r, lab, stat, weights_label(λs[k], true), g.p_vals[s, j, k], pb, sing, fsing, 0.0, "ok")
                end
                pb = minp_rank(Tall[:, s, j, fin])
                push_row!(r, lab, stat, "minp", g.p_minp[s, j], pb, sing, fsing, 0.0, "ok")
            end
            pbl = count(x -> x >= Tl[1], Tl) / (job.B + 1)
            push_row!(r, "LRT", "LRT", "lrt", p_mix, pbl, sing, fsing, 0.0, "ok")
        catch err
            err isa InterruptException && rethrow()
            push_row!(r, "", "", "", NaN, NaN, false, NaN, 0.0, first(sprint(showerror, err), 300))
        end
        out.t_rep[end] = t_rep
    end
    return DataFrame(out)
end

## ---------------------------------------------------------------- jobs, files, running

extra_root(study) = datadir("sims", get(ENV, "EXTRA_ROOT", "extraA"), study)
job_file(job::ExtraJob) = joinpath(extra_root(job.study), job.cell * "_chunk=$(job.chunk).jld2")

function run_extra_job(job::ExtraJob)
    job.study == "lrt" && return run_comparator_job(job)
    job.study == "boot" && return run_boot_job(job)
    return run_tests_job(job)
end

function run_and_save_extra(job::ExtraJob)
    file = job_file(job)
    isfile(file) && return 0.0
    mkpath(dirname(file))
    t = @elapsed df = run_extra_job(job)
    meta = Dict("julia" => string(VERSION), "threads" => Threads.nthreads(), "date" => string(now()), "host" => gethostname())
    wsave(file, Dict("results" => df, "job" => job_dict(job), "meta" => meta))
    GC.gc()
    return t
end

"Split `reps` replicates into chunks of `chunk`."
chunks(reps, chunk) = [(c, ((c - 1) * chunk + 1):min(c * chunk, reps)) for c in 1:cld(reps, chunk)]

function build_jobs(study::AbstractString; reps=2000, chunk=100, n_p=1000, smoke=false)
    jobs = ExtraJob[]
    add!(cell; kw...) = for (c, rr) in chunks(reps, chunk)
        push!(jobs, ExtraJob(; study, cell, reps=rr, chunk=c, n_p, kw...))
    end
    if study == "robust"
        for design in (:nested, :crossed), hypothesis in (:H0, :fixed, :slope1), n in (smoke ? (250,) : (250, 1000, 4000)),
            dist in (:gauss, :t3, :exp, :mix, :re_t3, :re_exp, :both_t3, :both_exp)
            add!("$(design)_$(hypothesis)_$(dist)_n=$n"; design, hypothesis, n, dist)
        end
        # does the size distortion under non-Gaussian errors grow with n?  (1000 replicates)
        smoke || for design in (:nested, :crossed), dist in (:gauss, :t3, :exp), (c, rr) in chunks(1000, chunk)
            push!(jobs, ExtraJob(; study, cell="$(design)_H0_$(dist)_n=16000", design, hypothesis=:H0, n=16000, reps=rr, chunk=c, n_p, dist))
        end
    elseif study == "lrt"
        for design in (:nested, :crossed), hypothesis in (:H0, :fixed, :slope1, :slope2), n in (smoke ? (250,) : (250, 1000, 4000, 16000))
            add!("$(design)_$(hypothesis)_n=$n"; design, hypothesis, n)
        end
    elseif study == "stress"
        for hypothesis in (:H0, :slope1, :slope2, :omit2), n in (smoke ? (1000,) : (1000, 4000, 16000))
            add!("xcrossed_$(hypothesis)_n=$n"; design=:xcrossed, hypothesis, n, unequal=true)
        end
        for design in (:nested, :crossed), s1 in (0.0, 0.1, 0.25, 0.5, 0.75)
            n = smoke ? 250 : 4000
            add!("$(design)_weak_s1=$(s1)_n=$n"; design, hypothesis=:slope1, n, effects=merge(DEFAULT_EFFECTS, (s1=s1,)))
        end
        for d2 in (0.0, 0.1), n in (smoke ? (250,) : (1000, 4000))
            add!("nested_nearzero_d2=$(d2)_n=$n"; design=:nested, hypothesis=:H0, n, effects=merge(DEFAULT_EFFECTS, (d2=d2,)))
        end
        for hypothesis in (:H0, :slope2)
            n = smoke ? 250 : 4000
            add!("nested_xcorr_$(hypothesis)_n=$n"; design=:nested, hypothesis, n, xcorr=0.5)
        end
    elseif study == "mult"
        # Gaussian against Rademacher (wild-bootstrap) secondary processes under non-Gaussian errors, null only
        for design in (:nested, :crossed), dist in (:gauss, :t3, :exp), n in (smoke ? (250,) : (1000, 4000)), mult in (:gaussian, :rademacher)
            add!("$(design)_H0_$(dist)_$(mult)_n=$n"; design, hypothesis=:H0, n, dist, multiplier=mult)
        end
        smoke || for dist in (:t3, :exp), mult in (:gaussian, :rademacher), (c, rr) in chunks(400, chunk)
            push!(jobs, ExtraJob(; study, cell="nested_H0_$(dist)_$(mult)_n=16000", design=:nested, hypothesis=:H0, n=16000, reps=rr, chunk=c, n_p, dist, multiplier=mult))
        end
    elseif study == "proj"
        # paper's projection P against P1 = I - [Z, X][Z, X]^+ under non-Gaussian errors, nested design, null only
        for dist in (:gauss, :t3, :exp), n in (smoke ? (250,) : (1000, 4000)), proj in (:P, :P1)
            add!("nested_H0_$(dist)_$(proj)_n=$n"; design=:nested, hypothesis=:H0, n, dist, projection=proj)
        end
    elseif study in ("robust_pts", "mult_pts", "robust_pts3", "mult_pts3")
        # the jobs (cells, seeds, data) of robust / mult with windows of at most a share f of the points
        # (_pts3: also windows of a third of the points)
        shares = endswith(study, "3") ? [1 / 3; POINT_SHARES] : POINT_SHARES
        for job in build_jobs(replace(study, r"_pts3?$" => ""); reps, chunk, n_p, smoke)
            push!(jobs, ExtraJob(; (f => getfield(job, f) for f in fieldnames(ExtraJob) if !(f in (:study, :scales, :shares)))...,
                study, scales=:points, shares))
        end
    elseif study == "boot"
        for design in (:nested, :crossed), s1 in (0.0, 0.75), n in (smoke ? (250,) : (250, 1000, 4000))
            nrep = smoke ? reps : (n >= 4000 ? min(reps, 100) : min(reps, 300))
            for (c, rr) in chunks(nrep, smoke ? chunk : 10)
                push!(jobs, ExtraJob(; study, cell="$(design)_slope1_s1=$(s1)_n=$n", design, hypothesis=:slope1, n, reps=rr, chunk=c, n_p,
                    effects=merge(DEFAULT_EFFECTS, (s1=s1,)), B=smoke ? 9 : 199))
            end
        end
    else
        throw(ArgumentError("unknown study $study"))
    end
    return jobs
end

## ---------------------------------------------------------------- collecting

function collect_extra(study)
    root = extra_root(study)
    dfs = DataFrame[]
    for f in readdir(root)
        endswith(f, ".jld2") || continue
        d = wload(joinpath(root, f))
        df = copy(d["results"])
        job = d["job"]
        nr = nrow(df)
        df.design = fill(Symbol(job["design"]), nr)
        df.hypothesis = fill(Symbol(job["hypothesis"]), nr)
        df.n = fill(Int(job["n"]), nr)
        df.dist = fill(Symbol(job["dist"]), nr)
        df.cell = fill(String(job["cell"]), nr)
        df.unequal = fill(Bool(job["unequal"]), nr)
        df.xcorr = fill(Float64(job["xcorr"]), nr)
        df.multiplier = fill(Symbol(get(job, "multiplier", "gaussian")), nr)
        df.projection = fill(Symbol(get(job, "projection", "P")), nr)
        eff = job["effects"]
        df.s1 = fill(Float64(eff["s1"]), nr)
        df.d2 = fill(Float64(eff["d2"]), nr)
        push!(dfs, df)
    end
    isempty(dfs) && error("no results in $root")
    return reduce(vcat, dfs; cols=:union)
end

"Rejection rates of the tests (robust and stress studies) per cell, scale, process and statistic."
function extra_rates(df; α=0.05)
    ok = filter(r -> r.status == "ok" && !isnan(r.p), df)
    rates = combine(groupby(ok, [:cell, :design, :hypothesis, :n, :dist, :unequal, :xcorr, :s1, :d2, :multiplier, :projection, :weights, :process, :statistic]),
        :p => (p -> mean(p .<= α)) => :rate, nrow => :reps, :singular => mean => :singular)
    rates.se = sqrt.(rates.rate .* (1 .- rates.rate) ./ rates.reps)
    return sort!(rates, [:cell, order(:weights; by=weights_rank), :statistic, :process])
end

"Rejection rates of the comparators and of the paper's tests on the same replicates (lrt study)."
function comparator_rates(df; α=0.05)
    ok = filter(r -> r.status == "ok", df)
    cols = [:p_lrt_naive, :p_lrt_mix, :p_reset, :p_F_ind, :p_O_ind, :p_O1_ind, :p_O2_ind, :p_F_minp, :p_O_minp, :p_O1_minp, :p_O2_minp]
    rej(p) = mean(filter(!isnan, p) .<= α)
    out = combine(groupby(ok, [:design, :hypothesis, :n]), nrow => :reps,
        [c => rej => Symbol(replace(string(c), "p_" => "rej_")) for c in cols]...,
        :singular_red => mean => :singular_red, :singular_full => mean => :singular_full,
        :t_fit => mean => :t_fit, :t_lrt => mean => :t_lrt, :t_gof => mean => :t_gof)
    return sort!(out, [:design, :hypothesis, :n])
end

"Rejection rates of the three calibrations and their agreement (boot study)."
function boot_rates(df; α=0.05)
    ok = filter(r -> r.status == "ok", df)
    out = combine(groupby(ok, [:design, :hypothesis, :s1, :n, :process, :statistic, :weights]), nrow => :reps,
        :p_secondary => (p -> mean(p .<= α)) => :rej_secondary,
        :p_boot => (p -> mean(p .<= α)) => :rej_boot,
        [:p_secondary, :p_boot] => ((a, b) -> mean((a .<= α) .== (b .<= α))) => :agreement,
        [:p_secondary, :p_boot] => ((a, b) -> cor(a, b)) => :correlation,
        [:p_secondary, :p_boot] => ((a, b) -> mean(abs.(a .- b))) => :mean_abs_diff,
        :singular => mean => :singular, :singular_boot => mean => :singular_boot, :t_rep => mean => :t_rep)
    return sort!(out, [:design, :s1, :n, :process, :statistic, order(:weights; by=w -> w == "lrt" ? -1.0 : weights_rank(w))])
end

## ---------------------------------------------------------------- joint decisions in the main study

"""
Joint decisions of the F, O and O_l tests on the certified replicates of the main study
(`root` = data/sims/<config> of the study): rates of rejection by each process, of rejection by the
correct level only, by a wrong level, by several levels, and the outcome of the sequential reading
(F first; if F does not reject and O rejects, the levels with a rejecting O_l).
"""
function localisation(root; designs=(:nested, :crossed, :three), hypotheses=(:H0, :fixed, :slope1, :slope2, :slopes, :omit2, :omit3),
    ns=(1000, 4000, 16000), weights=("indicator", "minp"), statistic="CvM", α=0.05)
    rows = DataFrame(design=Symbol[], hypothesis=Symbol[], n=Int[], weights=String[], reps=Int[],
        F=Float64[], O=Float64[], O1=Float64[], O2=Float64[], O3=Float64[], anyOl=Float64[],
        correct_only=Float64[], wrong_only=Float64[], several=Float64[],
        seq_fixed=Float64[], seq_random=Float64[], seq_level_correct=Float64[], seq_level_wrong=Float64[], seq_none=Float64[])
    target = Dict(:slope1 => [1], :slope2 => [2], :slopes => [1, 2], :omit2 => Int[], :omit3 => Int[], :fixed => Int[], :H0 => Int[])
    for d in designs, h in hypotheses, n in ns
        dir = joinpath(root, string(d), string(h))
        isdir(dir) || continue
        parts = DataFrame[]
        for f in readdir(dir)
            endswith(f, "_n=$(n).jld2") || continue
            df = wload(joinpath(dir, f))["results"]
            push!(parts, filter(r -> r.statistic == statistic && r.weights in weights && r.status == "ok", df))
        end
        isempty(parts) && continue
        df = reduce(vcat, parts)
        for w in weights
            sub = df[df.weights.==w, [:rep, :process, :p]]
            wide = unstack(sub, :rep, :process, :p)
            has(c) = c in names(wide)
            rej(c) = has(c) ? (wide[!, c] .<= α) : falses(nrow(wide))
            F, O = rej("F"), rej("O")
            Ol = [rej("O_$l") for l in 1:3]
            present = [has("O_$l") for l in 1:3]
            tgt = [l for l in target[h] if present[l]]
            correct = isempty(tgt) ? falses(nrow(wide)) : reduce(.|, Ol[tgt])
            others = [l for l in 1:3 if present[l] && !(l in target[h])]
            wrong = isempty(others) ? falses(nrow(wide)) : reduce(.|, Ol[others])
            nlevels = zeros(Int, nrow(wide))
            for l in 1:3
                present[l] && (nlevels .+= Ol[l])
            end
            anyOl = nlevels .>= 1
            seq_fixed = F
            seq_random = .!F .& O
            seq_corr = seq_random .& correct
            seq_wrong = seq_random .& wrong .& .!correct
            push!(rows, (d, h, n, w, nrow(wide), mean(F), mean(O), mean(Ol[1]), present[2] ? mean(Ol[2]) : NaN,
                present[3] ? mean(Ol[3]) : NaN, mean(anyOl), mean(correct .& .!wrong), mean(wrong .& .!correct),
                mean(nlevels .>= 2), mean(seq_fixed), mean(seq_random), mean(seq_corr), mean(seq_wrong), mean(.!F .& .!O)))
        end
    end
    return rows
end
