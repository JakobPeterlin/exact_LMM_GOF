## The simulation study of paper 1 (exact tests): the exact calibration of the O-type processes and of
## the fixed-part process, and the within-block permutation reference O_P, on the paper's replicates and
## on intercept-only designs under three error laws.  Loaded on every worker by scripts/exact1.jl.
##
## Per replicate: the paper's data set (seed `replicate_seed(PAPER_SEED, design, n, r)`; for the
## intercept-only designs a seed of the same form with the law and design mixed in), the ML fit, the
## package's test with P1 marks and the symmetric whitener (B = n_p − 1 Gaussian draws ξ_b), then with
##   U an orthonormal basis of col[X, Z] (fitted model), R = I − U Uᵀ, r = n − rank[X, Z],
##   d = ‖R y‖ / (σ̂ √r),  S_b = d √r R ξ_b / ‖R ξ_b‖  (the exact draws of Theorem 4),
## the mark matrices
##   exact O-type: row 1 = R y / σ̂, rows b = S_b                       (every O-type ordering)
##   exact F:      row 1 = e_F (the package's whitened marks), rows b = c_F + S_b, c_F = e_F − R y / σ̂
##   O_P:          row 1 = R y / σ̂, rows b = R π_b R y / σ̂, π_b uniform within the blocks of the finest
##                 fitted intercept factor; only when every column of the fitted Z is constant within
##                 those blocks (condition (D) of the paper), otherwise skipped,
## and the package's working-Gaussian p-values for reference.  Orderings, scales, KS/CvM statistics and
## the p-value rules are the package's (exact_lib.jl).

const PAPER_SEED = 20260925
const EXACT1_NS = [250, 1000, 4000]
const LAWS = [:gauss, :t3, :exp]
const INT_DESIGNS = [:single_int, :nested_int, :finite_int]
const INT_HYPOTHESES = Dict(:single_int => [:H0, :fixed, :slope1],
                            :nested_int => [:H0, :fixed, :slope1, :slope2, :omit2],
                            :finite_int => [:H0, :fixed, :slope1, :omit2])
const INT_BASE = Dict(:single_int => :single, :nested_int => :nested, :finite_int => :finite)
const INT_ID = Dict(:single_int => 6, :nested_int => 7, :finite_int => 8)
const LAW_ID = Dict(:gauss => 0, :t3 => 1, :exp => 2)

Base.@kwdef struct Exact1Job
    design::Symbol
    hypothesis::Symbol
    law::Symbol = :gauss
    n::Int
    chunk::Int
    reps::UnitRange{Int}
    n_p::Int = 1000
end

exact1_root() = datadir("sims", get(ENV, "EXACT1_ROOT", "exact1"))
exact1_file(job::Exact1Job) = joinpath(exact1_root(), string(job.design), string(job.law), string(job.hypothesis),
    savename((; n=job.n, chunk=job.chunk), "jld2"))
job_dict(job::Exact1Job) = Dict("design" => job.design, "hypothesis" => job.hypothesis, "law" => job.law, "n" => job.n,
    "chunk" => job.chunk, "reps" => [first(job.reps), last(job.reps)], "n_p" => job.n_p)

is_int(design) = haskey(INT_BASE, design)

"Seed of a replicate: the paper's seed for the paper's designs; the same form with the design and law ids for the intercept-only designs."
function exact1_seed(design, law, n, r)
    is_int(design) || return replicate_seed(PAPER_SEED, design, n, r)
    return ((Int128(PAPER_SEED) * 100 + 10 * INT_ID[design] + LAW_ID[law]) * 10^8 + n) * 10^6 + r
end

"The intercept-only scenarios: random intercepts in the data and in the fit; `slope1`/`slope2` add a random slope (sd 0.75) to the data that the fit omits; `omit2` drops level 2 from the fit; `fixed` adds x1² to the data."
function build_int_scenario(design::Symbol, hypothesis::Symbol, n::Integer, e=DEFAULT_EFFECTS)
    hypothesis in INT_HYPOTHESES[design] || throw(ArgumentError("hypothesis :$hypothesis is not defined for :$design"))
    m = GOFLMMSimulations.level_groups(INT_BASE[design], n)
    β = [e.β; hypothesis == :fixed ? e.βq : 0.0]
    D(d, s) = [d 0.0; 0.0 s]
    subj = hypothesis == :slope1 ? LevelDesign(:subject, m[1], :blocks, [1, 2], D(e.d1, e.s1); kfit=1) :
                                   LevelDesign(:subject, m[1], :blocks, [1], fill(e.d1, 1, 1))
    levels = if design == :single_int
        [subj]
    elseif design == :nested_int
        [subj, hypothesis == :slope2 ? LevelDesign(:cluster, m[2], :nested, [1, 3], D(e.d2, e.s2); kfit=1, parent=1) :
                                       LevelDesign(:cluster, m[2], :nested, [1], fill(e.d2, 1, 1); parent=1, omit=hypothesis == :omit2)]
    else
        [subj, LevelDesign(:centre, m[2], :nested, [1], fill(e.d2, 1, 1); parent=1, omit=hypothesis == :omit2)]
    end
    return (; design, hypothesis, n, levels, β, σ=e.σ, mfit=3)
end

"Weak omitted subject slopes (grid W): the slope1 scenario with the generating slope standard deviation s1 replaced."
const WEAK_SD = Dict(:slope1_w0 => 0.0, :slope1_w10 => 0.1, :slope1_w25 => 0.25, :slope1_w50 => 0.5)
build_any_scenario(design, hypothesis, n) = is_int(design) ? build_int_scenario(design, hypothesis, n) :
    haskey(WEAK_SD, hypothesis) ? build_scenario(design, :slope1, n, merge(DEFAULT_EFFECTS, (s1=WEAK_SD[hypothesis],))) :
    build_scenario(design, hypothesis, n, DEFAULT_EFFECTS)

## ---------------------------------------------------------------- non-Gaussian errors (op_smoke.jl of paper_OGP)

draw_t3!(v) = (for i in eachindex(v); c = randn()^2 + randn()^2 + randn()^2; v[i] = randn() / sqrt(c / 3) / sqrt(3.0); end; v)
draw_exp!(v) = (for i in eachindex(v); v[i] = -log(rand()) - 1.0; end; v)
function assemble_y!(lmm)
    mul!(lmm.y, lmm.X, lmm.β); lmm.y .+= lmm.ϵ
    for re in lmm.ran_efs, i in 1:re.n
        idx = GOFLMM.indexes_i(re, i); mul!(view(lmm.y2, idx), re.Z[:, idx]', re.bs[:, i])
        for k in idx; lmm.y[k] += lmm.y2[k]; end
    end
    lmm
end
"Replace the Gaussian errors of a freshly drawn data set by t3/sqrt(3) or centred exponential errors (unit variance) and reassemble y."
function nongaussian!(lmd, law)
    law == :gauss && return lmd
    law == :t3 ? draw_t3!(lmd.ϵ) : draw_exp!(lmd.ϵ); lmd.ϵ .*= lmd.σ; assemble_y!(lmd)
end

## ---------------------------------------------------------------- blocks and condition (D)

"""
    blocks_and_D(lmm) -> (blocks, okD, l_finest)

The groups of the fitted random-effect term with the most groups (the finest factor), as index vectors,
and whether every column of the fitted Z is constant within them (condition (D)); `okD` is false when
the finest term has no groups of size at least two.
"""
function blocks_and_D(lmm)
    ls = eachindex(lmm.ran_efs)
    l = ls[argmax([Int(lmm.ran_efs[l].groups.n) for l in ls])]
    blocks = [Vector{Int}(idx) for idx in lmm.ran_efs[l].groups.indexes]
    okD = any(length(b) >= 2 for b in blocks)
    if okD
        for (l2, re) in enumerate(lmm.ran_efs)
            # the term's groups must be unions of the blocks (it nests the finest factor, or is that factor) ...
            l2 == l || all(allequal(re.groups.refs[idx]) for idx in blocks) || (okD = false; break)
            for idx in blocks                                   # ... and its coefficient covariates constant within blocks
                Zb = re.Z[:, idx]
                if maximum(abs.(Zb .- Zb[:, 1]); init=0.0) > 1e-10
                    okD = false; break
                end
            end
            okD || break
        end
    end
    return blocks, okD, l
end

"Within-block permutation of the observation indices, in place."
function block_permutation!(perm, blocks, rng)
    for idx in blocks
        perm[idx] = idx[randperm(rng, length(idx))]
    end
    perm
end

## ---------------------------------------------------------------- one job

"""
    run_exact1_job(job) -> (pvalues, replicates)

`pvalues`: one row per replicate, process (F, O, O_l), calibration (gauss, exact, perm), statistic and
scale column (the six scales and `minp`) with the p-value and the selected c of `minp`.
`replicates`: one row per replicate with r, d, σ̂, the singular flag, condition (D), the number of
blocks, the times and the status.
"""
function run_exact1_job(job::Exact1Job)
    (; design, hypothesis, law, n, n_p) = job
    sc = build_any_scenario(design, hypothesis, n)
    lmd = paper_lmm(sc.levels, n, sc.β, sc.σ; mfit=sc.mfit)
    ws = nothing
    fin = [k for k in eachindex(SCALES) if isfinite(SCALES[k])]
    labels_w = [weights_label(λ, true) for λ in SCALES]
    pv = (rep=Int[], process=String[], calibration=String[], statistic=String[], weights=String[], p=Float64[], c_sel=Float64[])
    push_pv!(args...) = foreach(((v, x),) -> push!(v, x), zip(pv, args))
    rp = (rep=Int[], r=Int[], d=Float64[], sigma=Float64[], singular=Bool[], condD=Bool[], nblocks=Int[], blocksize=Float64[],
        t_fit=Float64[], t_gof=Float64[], t_exact=Float64[], t_perm=Float64[], status=String[])
    push_rp!(args...) = foreach(((v, x),) -> push!(v, x), zip(rp, args))
    rng = MersenneTwister(0)

    for r in job.reps
        Random.seed!(exact1_seed(design, law, n, r))
        try
            redraw!(lmd, sc.levels); nongaussian!(lmd, law)
            t_fit = @elapsed fm = GOFLMM.fit(lmd; REML=false, progress=false)
            lmm = projection_model(fm; projection=:P1, whitening=:symmetric)
            labels = process_labels(fm)
            singular = issingular(fm)
            t_gof = @elapsed g = ws === nothing ? gof(lmm, n_p, SCALES; relative=true, processes=false) : gof(ws, lmm, SCALES; relative=true)
            ws = g
            t_exact = @elapsed begin
                N = Int(lmm.N); σ = lmm.σ; y = lmm.y
                X = Matrix(lmm.X); Z = Matrix(sparse_Z(lmm))
                Fq = qr(hcat(X, Z), ColumnNorm()); dR = abs.(diag(Fq.R)); k = count(dR .> dR[1] * 1e-9)
                U = Matrix(Fq.Q)[:, 1:k]; rr = N - k
                Ry = y - U * (U' * y)
                d = norm(Ry) / (σ * sqrt(rr))
                Ξ0 = xi0_rows(g); RΞ = Ξ0 - (Ξ0 * U) * U'
                S = (d * sqrt(rr)) .* RΞ ./ sqrt.(sum(abs2, RΞ; dims=2))
                E_O = S; E_O[1, :] = Ry ./ σ                                         # exact O-type marks
                eF = vec(GOFLMM.whiten(Matrix((y - X * lmm.β)'), lmm)) ./ σ         # the package's primary F marks
                cF = eF - Ry ./ σ
                E_F = S .+ cF'; E_F[1, :] = eF                                       # exact F marks
            end
            blocks, okD, lf = blocks_and_D(lmm)
            t_perm = @elapsed E_P = if okD
                Random.seed!(rng, exact1_seed(design, law, n, r) % Int64(2)^62)
                perm = collect(1:N); EP = Matrix{Float64}(undef, n_p, N); EP[1, :] = Ry
                for b in 2:n_p
                    block_permutation!(perm, blocks, rng); EP[b, :] = Ry[perm]
                end
                EP .-= (EP * U) * U'
                EP[1, :] = Ry
                EP ./= σ
                EP
            else
                nothing
            end
            procs = [(1, "F", g.procsF); (2, "O", g.procsO); [(2 + l, labels[2+l], g.procsO_ls[l]) for l in eachindex(g.procsO_ls)]]
            joint = Dict{String,Vector{Any}}()        # "exact", "exactO", "perm", "permO" => [(ks, cvm) of each process]
            for (j, lab, proc) in procs
                for (kk, w) in enumerate(labels_w), (s, st) in enumerate(("KS", "CvM"))
                    push_pv!(r, lab, "gauss", st, w, g.p_vals[s, j, kk], NaN)
                end
                for (s, st) in enumerate(("KS", "CvM"))
                    kg = g.k_minp[s, j]
                    push_pv!(r, lab, "gauss", st, "minp", g.p_minp[s, j], kg > 0 ? SCALES[kg] : NaN)
                end
                mats = j == 1 ? [("exact", E_F)] : (E_P === nothing ? [("exact", E_O)] : [("exact", E_O), ("perm", E_P)])
                if j == 1          # O_∅: the fixed-part ordering with the projected marks (exact draws; permutation reference)
                    for (cal, E) in (E_P === nothing ? [("exact", E_O)] : [("exact", E_O), ("perm", E_P)])
                        ks0, cvm0 = process_statistics(E, proc)
                        for (kk, w) in enumerate(labels_w), (s, T) in enumerate((ks0[kk], cvm0[kk]))
                            push_pv!(r, "O_0", cal, s == 1 ? "KS" : "CvM", w, mc_pvalue(T), NaN)
                        end
                        for (s, Ts) in enumerate((ks0, cvm0))
                            pm, kb = minp_rule([Ts[kk] for kk in fin])
                            push_pv!(r, "O_0", cal, s == 1 ? "KS" : "CvM", "minp", pm, SCALES[fin[kb]])
                        end
                    end
                end
                for (cal, E) in mats
                    ks, cvm = process_statistics(E, proc)
                    push!(get!(joint, cal, Any[]), (ks, cvm))
                    j >= 2 && push!(get!(joint, cal * "O", Any[]), (ks, cvm))
                    for (kk, w) in enumerate(labels_w), (s, T) in enumerate((ks[kk], cvm[kk]))
                        push_pv!(r, lab, cal, s == 1 ? "KS" : "CvM", w, mc_pvalue(T), NaN)
                    end
                    for (s, Ts) in enumerate((ks, cvm))
                        pm, kb = minp_rule([Ts[kk] for kk in fin])
                        push_pv!(r, lab, cal, s == 1 ? "KS" : "CvM", "minp", pm, SCALES[fin[kb]])
                    end
                end
            end
            # The joint minimum-p tests over processes, calibrated by the same draws (Theorem 4 and Theorem 7 with a
            # finite set of statistic columns): process "joint" = every process of the calibration (F_E, O and the O_l
            # for the exact draws), "jointO" = the O-type processes only; the scale columns are the minimum-p over the
            # processes at that scale, "minp" the minimum-p over the processes and the five finite scales.
            for (key, stats) in joint
                cal = replace(key, r"O$" => ""); proc_lab = endswith(key, "O") ? "jointO" : "joint"
                (cal == "perm" && proc_lab == "joint") && continue           # O_P has no F process: "joint" = "jointO"
                length(stats) >= 2 || continue
                for s in 1:2
                    cols = [stats[m][s] for m in eachindex(stats)]            # per process: the vectors of every scale
                    for (kk, w) in enumerate(labels_w)
                        push_pv!(r, proc_lab, cal, s == 1 ? "KS" : "CvM", w, minp_rule([c[kk] for c in cols])[1], NaN)
                    end
                    push_pv!(r, proc_lab, cal, s == 1 ? "KS" : "CvM", "minp", minp_rule([c[kk] for c in cols for kk in fin])[1], NaN)
                end
            end
            push_rp!(r, rr, d, σ, singular, okD, length(blocks), mean(length.(blocks)), t_fit, t_gof, t_exact, t_perm, "ok")
        catch err
            err isa InterruptException && rethrow()
            msg = first(sprint(showerror, err), 300)
            @warn "exact1 failed" design hypothesis law n r msg
            push_rp!(r, 0, NaN, NaN, false, false, 0, NaN, NaN, NaN, NaN, NaN, msg)
        end
    end
    return DataFrame(pv), DataFrame(rp)
end

function run_and_save_exact1(job::Exact1Job)
    file = exact1_file(job)
    isfile(file) && return 0.0
    mkpath(dirname(file))
    t = @elapsed (pvalues, replicates) = run_exact1_job(job)
    meta = Dict("julia" => string(VERSION), "threads" => Threads.nthreads(), "date" => string(now()), "host" => gethostname(),
        "blas" => string(LinearAlgebra.BLAS.get_config()), "maxrss_GiB" => Sys.maxrss() / 2^30)
    wsave(file, Dict("pvalues" => pvalues, "replicates" => replicates, "job" => job_dict(job), "meta" => meta))
    GC.gc()
    return t
end

"All jobs: grid A (the paper's 28 scenarios, Gaussian errors) and grid B (the intercept-only designs under the three laws)."
function exact1_jobs(; ns=EXACT1_NS, reps=1000, reps4000=500, chunk=50, n_p=1000, grids=("A", "B"))
    jobs = Exact1Job[]
    function add!(design, hyp, law)
        for n in ns
            R = n >= 4000 ? reps4000 : reps
            for (c, start) in enumerate(1:chunk:R)
                push!(jobs, Exact1Job(; design, hypothesis=hyp, law, n, chunk=c, reps=start:min(start + chunk - 1, R), n_p))
            end
        end
    end
    "A" in grids && for design in DESIGNS, hyp in HYPOTHESES[design]; add!(design, hyp, :gauss); end
    "B" in grids && for design in INT_DESIGNS, hyp in INT_HYPOTHESES[design], law in LAWS; add!(design, hyp, law); end
    "W" in grids && for design in (:nested, :crossed), hyp in sort(collect(keys(WEAK_SD)))      # weak slopes at the largest n only
        n = maximum(ns); R = n >= 4000 ? reps4000 : reps
        for (c, start) in enumerate(1:chunk:R)
            push!(jobs, Exact1Job(; design, hypothesis=hyp, law=:gauss, n, chunk=c, reps=start:min(start + chunk - 1, R), n_p))
        end
    end
    return jobs
end

## ---------------------------------------------------------------- summaries

"All results under `exact1_root()`: the p-values and the replicate diagnostics with the scenario columns."
function collect_exact1()
    pvs = DataFrame[]; rps = DataFrame[]
    for (root, _, files) in walkdir(exact1_root()), f in files
        endswith(f, ".jld2") || continue
        dct = wload(joinpath(root, f))
        job = dct["job"]
        for (df, acc) in ((dct["pvalues"], pvs), (dct["replicates"], rps))
            d = copy(df)
            d.design .= string(job["design"]); d.hypothesis .= string(job["hypothesis"]); d.law .= string(job["law"]); d.n .= job["n"]
            push!(acc, d)
        end
    end
    isempty(pvs) && return DataFrame(), DataFrame()
    return reduce(vcat, pvs), reduce(vcat, rps)
end

"""
    exact1_rates(pv, rp; α) -> DataFrame

Rejection rates per design, law, hypothesis, n, process, calibration, statistic and weights, with the
Monte Carlo standard error, the number of replicates, the share of singular fits, the share of replicates
with condition (D) and the number of failed replicates.
"""
function exact1_rates(pv, rp; α=0.05)
    ok = filter(r -> r.status == "ok", rp)
    diag = combine(groupby(ok, [:design, :law, :hypothesis, :n]), :singular => mean => :singular, :condD => mean => :condD,
        :d => mean => :mean_d, :t_fit => mean => :t_fit, :t_gof => mean => :t_gof, :t_exact => mean => :t_exact, :t_perm => mean => :t_perm)
    fails = combine(groupby(rp, [:design, :law, :hypothesis, :n]), :status => (s -> count(!=("ok"), s)) => :failed)
    rates = combine(groupby(pv, [:design, :law, :hypothesis, :n, :process, :calibration, :statistic, :weights]),
        :p => (p -> mean(p .<= α)) => :rate, nrow => :reps,
        [:c_sel, :weights] => ((c, w) -> first(w) == "minp" ? mean(c .== 1.0) : NaN) => :share_c1)
    rates.se = sqrt.(rates.rate .* (1 .- rates.rate) ./ rates.reps)
    rates.α .= α
    rates = leftjoin(rates, diag; on=[:design, :law, :hypothesis, :n])
    rates = leftjoin(rates, fails; on=[:design, :law, :hypothesis, :n])
    sort!(rates, [:design, :law, :hypothesis, :n, :process, :calibration, :statistic, :weights])
    return rates
end
