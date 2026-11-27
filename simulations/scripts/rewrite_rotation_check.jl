# Numerical refitting check of the conditional-sphere invariance; not a size study.
# Run: julia +1.12 --project=. scripts/rewrite_rotation_check.jl
using GOFLMM, MixedModels, DataFrames, CSV, Random, LinearAlgebra, Statistics, Dates, SHA
BLAS.set_num_threads(1)
const FORM=@formula(y~1+x1+x2+(1+x1|group))
const OUT=joinpath(@__DIR__,"..","data","exp_pro","rewrite_rotation")
mkpath(OUT)
isfile(joinpath(OUT,"rotations.csv")) && error("Refusing to overwrite completed rotations")
function designmatrix(lm)
    n=length(lm.y); Z=zeros(n,Int(lm.col_starts[end]))
    for (l,re) in enumerate(lm.ran_efs),i=1:n,j=1:re.groups.k
        Z[i,Int(lm.col_starts[l])+(re.groups.refs[i]-1)*re.groups.k+j]=re.Z[j,i]
    end
    hcat(Matrix(lm.X),Z)
end
rows=NamedTuple[]; failures=NamedTuple[]; start=time()
for (cell,layout) in enumerate((:small_rank,:boundary)),rep=1:50,reml in (false,true)
    seed=2026103029+10000cell+100rep+Int(reml); rng=MersenneTwister(seed)
    g,m=layout==:small_rank ? (4,3) : (6,5); n=g*m
    group=repeat(1:g;inner=m);x1=2rand(rng,n).-1;x2=2rand(rng,n).-1
    # A zero true slope variance encourages fitted covariance boundaries.
    y=1 .+x1.+x2.+(layout==:boundary ? randn(rng,g)[group] : zeros(n)).+randn(rng,n)
    df=DataFrame(;y,x1,x2,group=string.(group))
    try
        fm=fit(MixedModel,FORM,df;REML=reml,progress=false)
        lm=GOFLMM.LMM_P1(fm;whitening=:symmetric)
        obs,_=GOFLMM.nested_order([rt.refs for rt in fm.reterms],[length(rt.levels) for rt in fm.reterms])
        Q=nullspace(designmatrix(lm)');r=size(Q,2);e=Q*(Q'*lm.y);fixed=lm.y-e
        fitted=GOFLMM.calculate_yO(lm,0); q0=sum(abs2,GOFLMM.whiten(Matrix((lm.y-lm.X*lm.β)'),lm))
        for rotation=1:3
            z=randn(rng,r);yr=fixed+norm(e)*(Q*z)/norm(z)
            dfr=copy(df);dfr.y[obs]=yr
            fr=fit(MixedModel,FORM,dfr;REML=reml,progress=false)
            lr=GOFLMM.LMM_P1(fr;whitening=:symmetric)
            q1=sum(abs2,GOFLMM.whiten(Matrix((yr-lm.X*lm.β)'),lm))
            push!(rows,(;layout=string(layout),rep,reml,seed,rotation,n,r,
                singular_original=issingular(fm),singular_rotated=issingular(fr),
                status_original=string(fm.optsum.returnvalue),status_rotated=string(fr.optsum.returnvalue),
                component_error=norm((yr-Q*(Q'*yr))-fixed,Inf)/(1+norm(fixed,Inf)),
                radius_error=abs(norm(Q'*yr)-norm(e))/(1+norm(e)),
                fixed_parameter_quadratic_error=abs(q1-q0)/(1+abs(q0)),
                deviance_error=abs(deviance(fr)-deviance(fm))/(1+abs(deviance(fm))),
                beta_error=norm(lr.β-lm.β,Inf)/(1+norm(lm.β,Inf)),
                sigma_error=abs(lr.σ-lm.σ)/(1+lm.σ),
                ordering_error=norm(GOFLMM.calculate_yO(lr,0)-fitted,Inf)/(1+norm(fitted,Inf))))
        end
    catch err
        push!(failures,(;layout=string(layout),rep,reml,seed,error=sprint(showerror,err)))
        showerror(stderr,err,catch_backtrace());println(stderr)
    end
end
CSV.write(joinpath(OUT,"rotations.csv"),DataFrame(rows))
isempty(failures) || CSV.write(joinpath(OUT,"failures.csv"),DataFrame(failures))
open(joinpath(OUT,"run.txt"),"w") do io
    println(io,"Completed $(now()); Julia $VERSION; elapsed_seconds=$(time()-start)")
    println(io,"50 independent datasets per layout and fit type; ML and REML use separate seeds; three rotations per fit.")
    println(io,"Small-rank: 4 groups x 3 rows, true random covariance zero; boundary: 6 groups x 5 rows, true random intercept SD=1, slope SD=0.")
    println(io,"Both: independent U(-1,1) x1/x2, fixed mean=1+x1+x2, iid N(0,1) errors; fit an unstructured random intercept/x1 slope.")
    println(io,"Rotations hold the projection onto col[X,Z] and residual length fixed. Refits use default optimizer settings.")
    println(io,"Errors are relative to 1+the original absolute value/supremum norm; this is a numerical check, not a Monte Carlo size assertion.")
    println(io,"Successful rotation rows=$(length(rows)); failed datasets=$(length(failures)); no failures replaced.")
    println(io,"SHA256 ",bytes2hex(sha256(read(@__FILE__)))," rewrite_rotation_check.jl")
    println(io,"SHA256 ",bytes2hex(sha256(read(joinpath(@__DIR__,"..","Manifest.toml"))))," Manifest.toml")
end
println("Saved ",length(rows)," rotations, ",length(failures)," failures; seconds=",time()-start)
