## Projection comparison for the O-type processes (author's question, 2026-10-16): the paper's
## marks P ê against the marks R y, where R is the orthogonal projection onto col[X, Z]^⊥ (the
## thesis's P₁′; the package's `LMM_P1`), each with the Gaussian secondary processes (G) and the
## exact-conditional draws (E) of Theorem 4.  Loaded on every worker by
## scripts/projection_compare.jl; reuses the kernels of exact_lib.jl.
##
## Per replicate of (design, hypothesis, n) the data are the paper's (seed `replicate_seed`),
## fitted by ML and tested twice by the package with the same Gaussian draws ξ_b (B = 999, the
## scales SCALES, the minimum-p rule): with `LMM_P` (variant G_P, the paper's p-values) and with
## `LMM_P1` (variant G_R: the marks R (u_b − X β̂_b) = R ξ_b, formed by the package's blocked
## solve with ZᵀZ followed by the rank-p correction with the pivoted Cholesky factor of XᵀPX).
## From the same draws, with R applied by that blocked route (`project_O(·, lmm_P1)`):
##   E_P   c_O + d √r R ξ_b / ‖R ξ_b‖, observed P ê / σ̂                  (the paper's exact test)
##   E_R   d √r R ξ_b / ‖R ξ_b‖, observed R y / σ̂                        (exact test, R marks; σ̂ cancels)
## with the package's orderings, scales, statistics and p-value rules (`process_statistics`);
## r = n − rank[X, Z] by a sparse QR of [X, Z].  With `check = true` (n ≤ 1000) the G_R p-values
## are also recomputed from the mark matrix R ξ_b and r from the eigenvalue route of exact_lib.

include(scriptsdir("exact_lib.jl"))

const PC_HYPOTHESES = [:H0, :fixed, :slope1, :slope2]
const PC_NS = [250, 1000, 4000]

Base.@kwdef struct PCJob
    design::Symbol
    hypothesis::Symbol
    n::Int
    chunk::Int
    reps::UnitRange{Int}
    n_p::Int = 1000
    check::Bool = true                           # recompute G_R densely and r by the eigenvalue route
end

pc_root() = datadir("sims", get(ENV, "PC_ROOT", "pcompare"))
pc_file(job::PCJob) = joinpath(pc_root(), string(job.design), string(job.hypothesis), savename((; n=job.n, chunk=job.chunk), "jld2"))
pc_job_dict(job::PCJob) = Dict("design" => job.design, "hypothesis" => job.hypothesis, "n" => job.n, "chunk" => job.chunk,
    "reps" => [first(job.reps), last(job.reps)], "n_p" => job.n_p, "check" => job.check)

"r = N − rank[X, Z] by the sparse QR (SPQR) of [X, Z]."
rank_defect(lmm) = Int(lmm.N) - rank(qr([sparse(lmm.X) sparse_Z(lmm)]))

## ---------------------------------------------------------------- one job

"""
    run_pc_job(job) -> (pvalues, replicates)

`pvalues`: one row per replicate, O-type process, statistic and scale column with the p-values of
the four variants (`p_GP`, `p_GR` are the package's; `p_GR_dense` the check, NaN if not computed);
`replicates`: r (and the eigenvalue check `r_eig`), d, σ̂, ‖c_O‖, the singular flag, whether the two
package runs used the same draws, the largest deviation of the dense G_R p-values and the times.
"""
function run_pc_job(job::PCJob)
    (; design, hypothesis, n, n_p) = job
    sc = build_scenario(design, hypothesis, n, DEFAULT_EFFECTS)
    lmd = paper_lmm(sc.levels, n, sc.β, sc.σ; mfit=sc.mfit)
    wsP = nothing
    wsP1 = nothing
    fin = [k for k in eachindex(SCALES) if isfinite(SCALES[k])]
    labels_w = [weights_label(λ, true) for λ in SCALES]

    pv = (rep=Int[], process=String[], statistic=String[], weights=String[],
        p_GP=Float64[], p_EP=Float64[], p_GR=Float64[], p_ER=Float64[], p_GR_dense=Float64[])
    push_pv!(args...) = foreach(((v, x),) -> push!(v, x), zip(pv, args))
    rp = (rep=Int[], r=Int[], r_eig=Int[], d=Float64[], sigma=Float64[], norm_cO=Float64[], singular=Bool[], same_draws=Bool[],
        max_dev_GR=Float64[], t_fit=Float64[], t_lmm=Float64[], t_lmm1=Float64[], t_gof=Float64[], t_gof1=Float64[],
        t_R=Float64[], t_rank=Float64[], t_stats=Float64[], status=String[])
    push_rp!(args...) = foreach(((v, x),) -> push!(v, x), zip(rp, args))

    for r in job.reps
        Random.seed!(replicate_seed(PAPER_SEED, design, n, r))
        try
            redraw!(lmd, sc.levels)                                     # the paper's data set
            t_fit = @elapsed fm = GOFLMM.fit(lmd; REML=false, progress=false)
            t_lmm = @elapsed lmm = GOFLMM.LMM(fm)
            t_lmm1 = @elapsed lmm1 = GOFLMM.LMM_P1(fm)
            labels = process_labels(fm)
            singular = issingular(fm)
            rng_draw = copy(Random.default_rng())                       # the draws of the paper's flow, replayed for LMM_P1
            t_gof = @elapsed g = wsP === nothing ? gof(lmm, n_p, SCALES; relative=true, processes=false) :
                                gof(wsP, lmm, SCALES; relative=true)
            wsP = g
            p_GP = copy(g.p_vals); pm_GP = copy(g.p_minp)
            eO = copy(g.plan.eO)                                        # P ê, the primary O marks (unscaled)
            Ξ0 = xi0_rows(g)
            copy!(Random.default_rng(), rng_draw)
            t_gof1 = @elapsed g1 = wsP1 === nothing ? gof(lmm1, n_p, SCALES; relative=true, processes=false) :
                                  gof(wsP1, lmm1, SCALES; relative=true)
            wsP1 = g1
            p_GR = copy(g1.p_vals); pm_GR = copy(g1.p_minp)
            same_draws = g1.ws.Ξ0 == g.ws.Ξ0

            N = Int(lmm.N)
            σ = lmm.σ
            t_R = @elapsed begin                                        # R applied by the package's blocked route
                RΞ = GOFLMM.project_O(Ξ0, lmm1)
                Ry = vec(GOFLMM.project_O(Matrix(lmm.y'), lmm1))
            end
            t_rank = @elapsed rk = rank_defect(lmm)
            r_eig = job.check ? projections(lmm).r : 0
            d = norm(Ry) / (σ * sqrt(rk))
            cO = (eO .- Ry) ./ σ
            norms = sqrt.(sum(abs2, RΞ; dims=2))
            E_EP = (d * sqrt(rk)) .* RΞ ./ norms .+ cO'
            E_EP[1, :] = eO ./ σ
            E_ER = (d * sqrt(rk)) .* RΞ ./ norms
            E_ER[1, :] = Ry ./ σ
            E_GR = nothing
            if job.check
                E_GR = RΞ
                E_GR[1, :] = Ry ./ σ
            end

            maxdev_GR = job.check ? 0.0 : NaN
            t_stats = @elapsed begin
                procs = [(2, "O", g.procsO); [(2 + l, labels[2+l], g.procsO_ls[l]) for l in eachindex(g.procsO_ls)]]
                for (j, lab, proc) in procs
                    sEP = process_statistics(E_EP, proc)
                    sER = process_statistics(E_ER, proc)
                    sGR = E_GR === nothing ? nothing : process_statistics(E_GR, proc)
                    for (k, w) in enumerate(labels_w), s in 1:2
                        pd = sGR === nothing ? NaN : mc_pvalue(sGR[s][k])
                        sGR === nothing || (maxdev_GR = max(maxdev_GR, abs(pd - p_GR[s, j, k])))
                        push_pv!(r, lab, s == 1 ? "KS" : "CvM", w, p_GP[s, j, k], mc_pvalue(sEP[s][k]), p_GR[s, j, k], mc_pvalue(sER[s][k]), pd)
                    end
                    for s in 1:2
                        pd = sGR === nothing ? NaN : minp_rule([sGR[s][k] for k in fin])[1]
                        sGR === nothing || (maxdev_GR = max(maxdev_GR, abs(pd - pm_GR[s, j])))
                        push_pv!(r, lab, s == 1 ? "KS" : "CvM", "minp", pm_GP[s, j], minp_rule([sEP[s][k] for k in fin])[1],
                            pm_GR[s, j], minp_rule([sER[s][k] for k in fin])[1], pd)
                    end
                end
            end
            push_rp!(r, rk, r_eig, d, σ, norm(cO), singular, same_draws, maxdev_GR,
                t_fit, t_lmm, t_lmm1, t_gof, t_gof1, t_R, t_rank, t_stats, "ok")
        catch err
            err isa InterruptException && rethrow()
            msg = first(sprint(showerror, err), 300)
            @warn "projection comparison failed" design hypothesis n r msg
            push_rp!(r, 0, 0, NaN, NaN, NaN, false, false, NaN, NaN, NaN, NaN, NaN, NaN, NaN, NaN, NaN, msg)
        end
    end
    return DataFrame(pv), DataFrame(rp)
end

function run_and_save_pc(job::PCJob)
    file = pc_file(job)
    isfile(file) && return 0.0
    mkpath(dirname(file))
    t = @elapsed (pvalues, replicates) = run_pc_job(job)
    meta = Dict("julia" => string(VERSION), "threads" => Threads.nthreads(), "date" => string(now()), "host" => gethostname(),
        "blas" => string(LinearAlgebra.BLAS.get_config()), "maxrss_GiB" => Sys.maxrss() / 2^30)
    wsave(file, Dict("pvalues" => pvalues, "replicates" => replicates, "job" => pc_job_dict(job), "meta" => meta))
    GC.gc()
    return t
end

## ---------------------------------------------------------------- jobs and collection

function pc_jobs(; ns=PC_NS, reps=1000, reps4000=reps, chunk=50, n_p=1000, designs=DESIGNS, hypotheses=PC_HYPOTHESES, check_n=1000)
    jobs = PCJob[]
    for design in designs, hypothesis in filter(in(HYPOTHESES[design]), hypotheses), n in ns
        nrep = n >= 4000 ? reps4000 : reps
        for c in 1:cld(nrep, chunk)
            rr = ((c - 1) * chunk + 1):min(c * chunk, nrep)
            push!(jobs, PCJob(; design, hypothesis, n, chunk=c, reps=rr, n_p, check=(n <= check_n)))
        end
    end
    return jobs
end

function collect_pc()
    root = pc_root()
    pvs = DataFrame[]
    rps = DataFrame[]
    for (dir, _, files) in walkdir(root), f in files
        endswith(f, ".jld2") || continue
        d = wload(joinpath(dir, f))
        job = d["job"]
        for (key, store) in (("pvalues", pvs), ("replicates", rps))
            df = copy(d[key])
            nr = nrow(df)
            df.design = fill(Symbol(job["design"]), nr)
            df.hypothesis = fill(Symbol(job["hypothesis"]), nr)
            df.n = fill(Int(job["n"]), nr)
            push!(store, df)
        end
    end
    isempty(pvs) && error("no results in $root")
    pv = sort!(reduce(vcat, pvs), [:design, :hypothesis, :n, :rep, :process, :statistic, order(:weights; by=weights_rank)])
    rp = sort!(reduce(vcat, rps), [:design, :hypothesis, :n, :rep])
    return pv, rp
end

"Standard error of a paired difference of two rejection rates (McNemar): sqrt((p₁₀ + p₀₁ − (p₁₀ − p₀₁)²)/N)."
function paired_se(a, b, α)
    ra = a .<= α; rb = b .<= α
    p10 = mean(ra .& .!rb); p01 = mean(.!ra .& rb)
    return sqrt(max(p10 + p01 - (p10 - p01)^2, 0.0) / length(a))
end

"""
    pc_rates(pv, rp; α=0.05) -> DataFrame

Per cell (design, hypothesis, n, process, statistic, weights): the rejection rates of the four
variants, the paired differences R − P for each calibration and E − G for the R marks with their
standard errors, the agreement of the decisions, mean d, the singular share, mean ‖c_O‖, the
checks and the mean times.
"""
function pc_rates(pv, rp; α=0.05)
    ok = filter(r -> r.status == "ok", rp)
    dstats = combine(groupby(ok, [:design, :hypothesis, :n]), :d => mean => :mean_d, :d => (x -> quantile(x, 0.05)) => :q05_d,
        :singular => mean => :singular, :norm_cO => mean => :mean_norm_cO, :norm_cO => maximum => :max_norm_cO,
        :r => first => :r, [:r, :r_eig] => ((a, b) -> count(b .> 0 .&& a .!= b)) => :r_mismatch,
        :same_draws => (x -> count(!, x)) => :draws_differ,
        :max_dev_GR => (x -> (v = filter(!isnan, x); isempty(v) ? NaN : maximum(v))) => :max_dev_GR,
        :t_fit => mean => :t_fit, :t_lmm => mean => :t_lmm, :t_lmm1 => mean => :t_lmm1, :t_gof => mean => :t_gof, :t_gof1 => mean => :t_gof1,
        :t_R => mean => :t_R, :t_rank => mean => :t_rank, :t_stats => mean => :t_stats, nrow => :reps_ok)
    okreps = Set((r.design, r.hypothesis, r.n, r.rep) for r in eachrow(ok))
    pvo = filter(r -> (r.design, r.hypothesis, r.n, r.rep) in okreps, pv)
    cells = combine(groupby(pvo, [:design, :hypothesis, :n, :process, :statistic, :weights]),
        nrow => :reps,
        :p_GP => (p -> mean(p .<= α)) => :rate_GP,
        :p_EP => (p -> mean(p .<= α)) => :rate_EP,
        :p_GR => (p -> mean(p .<= α)) => :rate_GR,
        :p_ER => (p -> mean(p .<= α)) => :rate_ER,
        [:p_GR, :p_GP] => ((a, b) -> mean(a .<= α) - mean(b .<= α)) => :diff_G_RmP,
        [:p_GR, :p_GP] => ((a, b) -> paired_se(a, b, α)) => :se_G_RmP,
        [:p_ER, :p_EP] => ((a, b) -> mean(a .<= α) - mean(b .<= α)) => :diff_E_RmP,
        [:p_ER, :p_EP] => ((a, b) -> paired_se(a, b, α)) => :se_E_RmP,
        [:p_ER, :p_GR] => ((a, b) -> mean(a .<= α) - mean(b .<= α)) => :diff_R_EmG,
        [:p_ER, :p_GR] => ((a, b) -> paired_se(a, b, α)) => :se_R_EmG,
        [:p_GR, :p_GP] => ((a, b) -> mean((a .<= α) .== (b .<= α))) => :agree_G_RP,
        [:p_ER, :p_EP] => ((a, b) -> mean((a .<= α) .== (b .<= α))) => :agree_E_RP,
        [:p_GR, :p_GP] => ((a, b) -> mean(abs.(a .- b))) => :mean_abs_dp_G_RP,
        [:p_ER, :p_EP] => ((a, b) -> mean(abs.(a .- b))) => :mean_abs_dp_E_RP)
    wide = leftjoin(cells, dstats; on=[:design, :hypothesis, :n])
    wide.α .= α
    sort!(wide, [:design, :hypothesis, :n, :process, :statistic, order(:weights; by=weights_rank)])
    return wide
end
