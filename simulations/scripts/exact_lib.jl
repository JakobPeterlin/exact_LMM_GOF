## The exact conditional calibration (paper, Theorem 4 / Proposition 3) in the simulation designs,
## evaluated on the paper's own replicates.  Loaded on every worker by scripts/exact_test.jl.
##
## For the replicate r of (design, n) the data are redrawn from the paper's seed
## (`replicate_seed(PAPER_SEED, design, n, r)`, src/runner.jl), fitted by ML and tested with the
## package exactly as in `run_job` (B = n_p − 1 = 999 Gaussian secondary processes, the scales
## SCALES, the minimum-p rule), so that the Gaussian p-values are the paper's own.  Then, with
##   P = I − Z Z⁺ (Z the random-effect design of the FITTED model), R the orthogonal projection onto
##   col[X, Z]^⊥, r = n − rank[X, Z], d = ‖R y‖ / (σ̂ √r), ê = y − X β̂, c_O = σ̂⁻¹ (P ê − R y) = σ̂⁻¹ P M S y
##   (S = I − R; M the GLS residual map at V̂),
## the b-th secondary mark vector of every O-type process (O and the O_l) is replaced by
##   c_O + d √r R ξ_b / ‖R ξ_b‖,
## where ξ_b is the package's own Gaussian draw (ws.Ξ0, the ξ₀ of the b-th pseudo-residual); the
## primary marks σ̂⁻¹ P ê = c_O + σ̂⁻¹ R y are unchanged.  Orderings (the package's processes), the
## absolute scales of the six scale columns, the KS and CvM statistics and the p-value rules are the
## package's, recomputed here from the mark matrices with the package's own kernels:
##   R ξ = P ξ − P X (Xᵀ P X)⁺ Xᵀ P ξ  (P applied with the package's blocked solves, `project_O`),
##   rank Z from the eigenvalues of ZᵀZ (relative tolerance 1e-10; SPQR's rank is recorded as a check),
##   rank(P X) from the eigenvalues of XᵀPX against 1e-9 tr(XᵀX)  (P X = 0 exactly when X ⊂ col Z).
## With `validate = true` the Gaussian secondary marks P (u_b − X β̂_b), u_b = ξ₀_b + Zλ ξ₁_b, are also
## recomputed densely and their p-values compared with the package's (a check of the whole chain).

const PAPER_SEED = 20260925                      # the seed of the paper configuration (src/configs.jl)
const EXACT_HYPOTHESES = [:H0, :slope1, :slope2]
const EXACT_NS = [250, 1000, 4000]

Base.@kwdef struct ExactJob
    design::Symbol
    hypothesis::Symbol
    n::Int
    chunk::Int
    reps::UnitRange{Int}
    n_p::Int = 1000
    validate::Bool = true                        # also recompute the Gaussian p-values densely
end

exact_root() = datadir("sims", get(ENV, "EXACT_ROOT", "exact"))
exact_file(job::ExactJob) = joinpath(exact_root(), string(job.design), string(job.hypothesis), savename((; n=job.n, chunk=job.chunk), "jld2"))
job_dict(job::ExactJob) = Dict("design" => job.design, "hypothesis" => job.hypothesis, "n" => job.n, "chunk" => job.chunk,
    "reps" => [first(job.reps), last(job.reps)], "n_p" => job.n_p, "validate" => job.validate)

## ---------------------------------------------------------------- linear algebra of one fit

"The random-effect design Z of the fitted model (sparse, N × q) in the package's observation order."
function sparse_Z(lmm)
    N = Int(lmm.N)
    q = Int(lmm.col_starts[end])
    I = Int[]; J = Int[]; V = Float64[]
    for (l, re) in enumerate(lmm.ran_efs)
        k = Int(re.groups.k)
        off = Int(lmm.col_starts[l])
        for i in 1:N
            g = re.groups.refs[i]
            for c in 1:k
                push!(I, i); push!(J, off + (g - 1) * k + c); push!(V, re.Z[c, i])
            end
        end
    end
    return sparse(I, J, V, N, q)
end

"The package's draws ξ₀ of the n_p pseudo-residuals as rows (n_p × N) of one matrix."
function xi0_rows(g)
    ws = g.ws
    N = size(ws.Ξ0, 2)
    Ξ0 = Matrix{Float64}(undef, g.n_p, N)
    for b in 1:g.n_p
        blk, m = fldmod1(b, ws.R)
        Ξ0[b, :] = @view ws.Ξ0[m, :, blk]
    end
    return Ξ0
end

"""
    projections(lmm) -> (; PX, G, rank_Z, rank_Z_spqr, rank_PX, r)

P X (N × p), the pseudo-inverse G of Xᵀ P X restricted to its numerical range, the ranks and
r = N − rank Z − rank(P X) = N − rank[X, Z].
"""
function projections(lmm)
    N = Int(lmm.N)
    X = lmm.X
    Z = sparse_Z(lmm)
    ZtZ = Symmetric(Matrix(Z' * Z))
    ev = eigvals(ZtZ)
    rank_Z = count(>(maximum(ev) * 1e-10), ev)
    rank_Z_spqr = rank(qr(Z))
    PX = Matrix(GOFLMM.project_O(Matrix(X'), lmm)')         # x ↦ x P on rows, transposed back
    XtPX = Symmetric(PX' * PX)
    tolx = 1e-9 * tr(X' * X)                                 # P X = 0 exactly when X ⊂ col Z
    F = eigen(XtPX)
    keep = F.values .> tolx
    rank_PX = count(keep)
    G = F.vectors[:, keep] * Diagonal(1 ./ F.values[keep]) * F.vectors[:, keep]'
    return (; PX, G, rank_Z, rank_Z_spqr, rank_PX, r=N - rank_Z - rank_PX)
end

"`R V` for the rows `V` (m × N) of a matrix already multiplied by P: `P v − P X (XᵀPX)⁺ XᵀP v`."
residual_projection(PV, PX, G) = PV - (PV * PX) * G * PX'

## ---------------------------------------------------------------- statistics from mark matrices

"""
    process_statistics(E, pr) -> (ks, cvm)

The KS and CvM statistics of all `n_p` processes (rows of the mark matrix `E`, n_p × N, in the
package's observation order) for the process `pr` (its ordering `pr.perm`, sorted thresholds `pr.y`
and the smoothers of every scale), with the package's conventions: indicator weights accumulate
equal thresholds together (tie blocks, multiplicity kept in the CvM sum), finite scales use the
exclusive prefix sum plus the quintic band (`band_part!`), and both statistics carry the factor
N^{-1/2}.  Returns two vectors of `n_p`-vectors, one per scale.
"""
function process_statistics(E::Matrix{Float64}, pr)
    n_p, N = size(E)
    perm = pr.perm
    Es = E[:, perm]
    cs = cumsum(Es; dims=2)
    sc = 1 / sqrt(N)
    ks = Vector{Vector{Float64}}(undef, length(pr.smoothers))
    cvm = similar(ks)
    B = similar(Es)
    for (k, sm) in enumerate(pr.smoothers)
        S = sm.S
        if S isa GOFLMM.SigfMat_band
            fill!(B, 0.0)
            GOFLMM.band_part!(B, Es, pr.y, sm.λ)
            W = cs .- Es .+ B
            ks[k] = vec(maximum(abs, W; dims=2)) .* sc
            cvm[k] = vec(sqrt.(sum(abs2, W; dims=2))) .* sc
        elseif S isa GOFLMM.SigfMat_indicator
            ends = S.ends
            if length(ends) == N
                ks[k] = vec(maximum(abs, cs; dims=2)) .* sc
                cvm[k] = vec(sqrt.(sum(abs2, cs; dims=2))) .* sc
            else
                kk = zeros(n_p); ss = zeros(n_p)
                first = 1
                for last in ends
                    @inbounds for m in 1:n_p
                        a = cs[m, last]
                        kk[m] = max(kk[m], abs(a))
                        ss[m] += (last - first + 1) * a * a
                    end
                    first = last + 1
                end
                ks[k] = kk .* sc
                cvm[k] = sqrt.(ss) .* sc
            end
        else                                                 # SigfMat_intercept: inclusive prefix sums
            ks[k] = vec(maximum(abs, cs; dims=2)) .* sc
            cvm[k] = vec(sqrt.(sum(abs2, cs; dims=2))) .* sc
        end
    end
    return ks, cvm
end

"The package's Monte Carlo p-value: the share of the n_p statistics (the observed first) at least the observed."
mc_pvalue(T) = count(>=(T[1]), T) / length(T)

"The package's minimum-p rule over the statistics `Ts` of the finite scales (vectors, the observed first): p-value and selected index."
function minp_rule(Ts)
    n = length(Ts[1])
    M = ones(n)
    best, bestval = 0, Inf
    for (k, T) in enumerate(Ts)
        sv = sort(T)
        for b in 1:n
            p = (n - searchsortedfirst(sv, T[b]) + 1) / n
            M[b] = min(M[b], p)
            b == 1 && p < bestval && (bestval = p; best = k)
        end
    end
    return count(<=(M[1]), M) / n, best
end

## ---------------------------------------------------------------- one job

"""
    run_exact_job(job) -> (pvalues, replicates)

The replicates of one scenario: `pvalues` has one row per replicate, O-type process, statistic and
scale column (`indicator`, `c=…`, `minp`) with the package's Gaussian p-value `p_gauss` (and the
selected multiplier `c_sel_gauss` for `minp`), the exact-conditional p-value `p_exact`
(`c_sel_exact`) and, if validated, the densely recomputed Gaussian p-value `p_gauss_dense`;
`replicates` has one row per replicate with r, d, the ranks, σ̂, ‖c_O‖, the singular-fit flag, the
times and the largest deviation of the dense Gaussian p-values from the package's.
"""
function run_exact_job(job::ExactJob)
    (; design, hypothesis, n, n_p) = job
    sc = build_scenario(design, hypothesis, n, DEFAULT_EFFECTS)
    lmd = paper_lmm(sc.levels, n, sc.β, sc.σ; mfit=sc.mfit)
    ws = nothing
    fin = [k for k in eachindex(SCALES) if isfinite(SCALES[k])]
    labels_w = [weights_label(λ, true) for λ in SCALES]

    pv = (rep=Int[], process=String[], statistic=String[], weights=String[], p_gauss=Float64[], p_exact=Float64[],
        p_gauss_dense=Float64[], c_sel_gauss=Float64[], c_sel_exact=Float64[])
    push_pv!(args...) = foreach(((v, x),) -> push!(v, x), zip(pv, args))
    rp = (rep=Int[], r=Int[], d=Float64[], rank_Z=Int[], rank_Z_spqr=Int[], rank_PX=Int[], sigma=Float64[], norm_cO=Float64[],
        singular=Bool[], validated=Bool[], max_dev_gauss=Float64[], t_fit=Float64[], t_gof=Float64[], t_exact=Float64[], status=String[])
    push_rp!(args...) = foreach(((v, x),) -> push!(v, x), zip(rp, args))

    for r in job.reps
        Random.seed!(replicate_seed(PAPER_SEED, design, n, r))
        try
            redraw!(lmd, sc.levels)                                     # the paper's data set
            t_fit = @elapsed fm = GOFLMM.fit(lmd; REML=false, progress=false)
            lmm = GOFLMM.LMM(fm)
            labels = process_labels(fm)
            singular = issingular(fm)
            t_gof = @elapsed g = ws === nothing ? gof(lmm, n_p, SCALES; relative=true, processes=false) :
                                 gof(ws, lmm, SCALES; relative=true)   # the paper's test (same draws as the paper run)
            ws = g

            t_exact = @elapsed begin
                N = Int(lmm.N)
                σ = lmm.σ
                pr = projections(lmm)
                Ξ0 = xi0_rows(g)
                PΞ = GOFLMM.project_O(Ξ0, lmm)
                RΞ = residual_projection(PΞ, pr.PX, pr.G)
                Py = vec(GOFLMM.project_O(Matrix(lmm.y'), lmm))
                Ry = vec(residual_projection(Matrix(Py'), pr.PX, pr.G))
                d = norm(Ry) / (σ * sqrt(pr.r))
                eO = g.plan.eO                                          # P ê, the primary O marks (unscaled)
                cO = (eO .- Ry) ./ σ
                norms = sqrt.(sum(abs2, RΞ; dims=2))
                Eex = (d * sqrt(pr.r)) .* RΞ ./ norms .+ cO'
                Eex[1, :] = eO ./ σ                                      # the primary marks are unchanged
                Eg = nothing
                if job.validate                                          # the Gaussian marks P (u_b − X β̂_b), densely
                    q = size(lmm.chol_B, 1)
                    U = copy(Ξ0)
                    tmp = similar(U)
                    GOFLMM.multZλt!(tmp, similar(tmp), lmm.ran_efs, Matrix(g.ws.Ξ1[1:n_p, :]))
                    U .+= tmp
                    UVi = copy(U)
                    GOFLMM.mult_Vi!(UVi, similar(U), similar(U), zeros(n_p, q), zeros(n_p, q), lmm)
                    C = UVi * lmm.X
                    GOFLMM.solv!(C, similar(C), lmm.H)
                    Eg = GOFLMM.project_O(U - C * Matrix(lmm.X'), lmm)
                    Eg[1, :] = eO ./ σ
                end
                maxdev = job.validate ? 0.0 : NaN
                procs = [(2, "O", g.procsO); [(2 + l, labels[2+l], g.procsO_ls[l]) for l in eachindex(g.procsO_ls)]]
                for (j, lab, proc) in procs
                    ksx, cvx = process_statistics(Eex, proc)
                    for (k, w) in enumerate(labels_w), (s, T) in enumerate((ksx[k], cvx[k]))
                        push_pv!(r, lab, s == 1 ? "KS" : "CvM", w, g.p_vals[s, j, k], mc_pvalue(T), NaN, NaN, NaN)
                    end
                    for (s, Ts) in enumerate((ksx, cvx))
                        pm, kb = minp_rule([Ts[k] for k in fin])
                        kg = g.k_minp[s, j]
                        push_pv!(r, lab, s == 1 ? "KS" : "CvM", "minp", g.p_minp[s, j], pm, NaN, kg > 0 ? SCALES[kg] : NaN, SCALES[fin[kb]])
                    end
                    if Eg !== nothing
                        ksg, cvg = process_statistics(Eg, proc)
                        rows = length(pv.rep) - 2 * (length(SCALES) + 1) + 1 : length(pv.rep)
                        i = first(rows)
                        for k in eachindex(labels_w), (s, T) in enumerate((ksg[k], cvg[k]))
                            pv.p_gauss_dense[i] = mc_pvalue(T)
                            maxdev = max(maxdev, abs(pv.p_gauss_dense[i] - pv.p_gauss[i]))
                            i += 1
                        end
                        for (s, Ts) in enumerate((ksg, cvg))
                            pv.p_gauss_dense[i] = minp_rule([Ts[k] for k in fin])[1]
                            maxdev = max(maxdev, abs(pv.p_gauss_dense[i] - pv.p_gauss[i]))
                            i += 1
                        end
                    end
                end
            end
            push_rp!(r, pr.r, d, pr.rank_Z, pr.rank_Z_spqr, pr.rank_PX, σ, norm(cO), singular, job.validate, maxdev, t_fit, t_gof, t_exact, "ok")
        catch err
            err isa InterruptException && rethrow()
            msg = first(sprint(showerror, err), 300)
            @warn "exact test failed" design hypothesis n r msg
            push_rp!(r, 0, NaN, 0, 0, 0, NaN, NaN, false, job.validate, NaN, NaN, NaN, NaN, msg)
        end
    end
    return DataFrame(pv), DataFrame(rp)
end

function run_and_save_exact(job::ExactJob)
    file = exact_file(job)
    isfile(file) && return 0.0
    mkpath(dirname(file))
    t = @elapsed (pvalues, replicates) = run_exact_job(job)
    meta = Dict("julia" => string(VERSION), "threads" => Threads.nthreads(), "date" => string(now()), "host" => gethostname(),
        "blas" => string(LinearAlgebra.BLAS.get_config()), "maxrss_GiB" => Sys.maxrss() / 2^30)
    wsave(file, Dict("pvalues" => pvalues, "replicates" => replicates, "job" => job_dict(job), "meta" => meta))
    GC.gc()
    return t
end

## ---------------------------------------------------------------- jobs and collection

"All jobs: the designs' H0 and omitted-slope hypotheses, the sizes `ns`, `reps` replicates in chunks of `chunk`."
function exact_jobs(; ns=EXACT_NS, reps=1000, reps4000=reps, chunk=50, n_p=1000, validate_all_n=1000, designs=DESIGNS)
    jobs = ExactJob[]
    for design in designs, hypothesis in filter(in(HYPOTHESES[design]), EXACT_HYPOTHESES), n in ns
        nrep = n >= 4000 ? reps4000 : reps
        for c in 1:cld(nrep, chunk)
            rr = ((c - 1) * chunk + 1):min(c * chunk, nrep)
            push!(jobs, ExactJob(; design, hypothesis, n, chunk=c, reps=rr, n_p, validate=(n <= validate_all_n || c == 1)))
        end
    end
    return jobs
end

"All results found under `exact_root()`: the p-values and the replicate diagnostics with the scenario columns."
function collect_exact()
    root = exact_root()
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

"""
    exact_rates(pv, rp; α=0.05) -> DataFrame

Per cell (design, hypothesis, n, process, statistic, weights) and calibration (`gaussian`, `exact`):
the rejection rate at α, the number of replicates, the agreement rate of the two 5% decisions,
mean |p_exact − p_gauss|, mean d, the 5% quantile of d, the singular-fit fraction, and for the
validated replicates the share with |p_gauss_dense − p_gauss| > 1e-12 (`dense_mismatch`).
"""
function exact_rates(pv, rp; α=0.05)
    ok = filter(r -> r.status == "ok", rp)
    dstats = combine(groupby(ok, [:design, :hypothesis, :n]), :d => mean => :mean_d, :d => (x -> quantile(x, 0.05)) => :q05_d,
        :d => (x -> mean(x .< 1)) => :frac_d_below_1, :singular => mean => :singular, :r => first => :r, nrow => :reps_ok)
    okreps = Set((r.design, r.hypothesis, r.n, r.rep) for r in eachrow(ok))
    pvo = filter(r -> (r.design, r.hypothesis, r.n, r.rep) in okreps, pv)
    cells = combine(groupby(pvo, [:design, :hypothesis, :n, :process, :statistic, :weights]),
        nrow => :reps,
        :p_gauss => (p -> mean(p .<= α)) => :rate_gaussian,
        :p_exact => (p -> mean(p .<= α)) => :rate_exact,
        [:p_gauss, :p_exact] => ((a, b) -> mean((a .<= α) .== (b .<= α))) => :agreement,
        [:p_gauss, :p_exact] => ((a, b) -> mean(abs.(a .- b))) => :mean_abs_dp,
        [:p_gauss, :p_exact] => ((a, b) -> cor(a, b)) => :correlation,
        [:p_gauss, :p_gauss_dense] => ((a, b) -> (v = .!isnan.(b); any(v) ? mean(abs.(a[v] .- b[v]) .> 1e-12) : NaN)) => :dense_mismatch,
        :p_gauss_dense => (b -> count(!isnan, b)) => :validated)
    wide = leftjoin(cells, dstats; on=[:design, :hypothesis, :n])
    wide.α .= α
    long = vcat(
        select(wide, :design, :hypothesis, :n, :process, :statistic, :weights, [] => (() -> "gaussian") => :calibration, :rate_gaussian => :rate,
            :reps, :agreement, :mean_abs_dp, :correlation, :mean_d, :q05_d, :frac_d_below_1, :singular, :r, :dense_mismatch, :validated, :α),
        select(wide, :design, :hypothesis, :n, :process, :statistic, :weights, [] => (() -> "exact") => :calibration, :rate_exact => :rate,
            :reps, :agreement, :mean_abs_dp, :correlation, :mean_d, :q05_d, :frac_d_below_1, :singular, :r, :dense_mismatch, :validated, :α))
    sort!(long, [:design, :hypothesis, :n, :process, :statistic, order(:weights; by=weights_rank), :calibration])
    sort!(wide, [:design, :hypothesis, :n, :process, :statistic, order(:weights; by=weights_rank)])
    return long, wide
end

"Compare the package's Gaussian p-values of this run with the stored chunks of the paper run (same seeds)."
function paper_crosscheck_exact(pv)
    paper = get_config("paper")
    rows = NamedTuple[]
    for g in groupby(pv, [:design, :hypothesis, :n])
        d, h, n = g.design[1], g.hypothesis[1], g.n[1]
        reps = unique(g.rep)
        cells = identical = changed = 0
        maxd = 0.0
        for c in 1:cld(maximum(reps), paper.chunk)
            f_old = GOFLMMSimulations.job_file(paper, d, h, n, c)
            isfile(f_old) || continue
            old = wload(f_old)["results"]
            old = select(filter(r -> r.weights != "" && r.process != "F" && r.weights != "adaptive", old), :rep, :weights, :process, :statistic, :p => :p_paper)
            m = innerjoin(select(g, :rep, :weights, :process, :statistic, :p_gauss), old; on=[:rep, :weights, :process, :statistic])
            diff = abs.(m.p_gauss .- m.p_paper)
            cells += nrow(m); identical += count(iszero, diff); maxd = max(maxd, maximum(diff; init=0.0))
            changed += count((m.p_gauss .<= 0.05) .!= (m.p_paper .<= 0.05))
        end
        push!(rows, (; design=d, hypothesis=h, n, replicates=length(reps), cells, identical, max_abs_diff=maxd, decisions_changed=changed))
    end
    return DataFrame(rows)
end
