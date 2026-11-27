#!/usr/bin/env python3
"""Aggregate the per-replicate p-values of scripts/exact_F_power.jl and scripts/exact_F_stress.jl
(the exact calibration of the fixed-part process, Theorem 4 of the paper with c_a = c_F, against the
F test with Gaussian draws and the projected marks with the F ordering) into rejection rates at 5%, and
merge the stored rates of the graph-calibration stress study (f_g/results/stress_*) for the same
designs. Only the aggregates are kept in the repository (data/exp_pro/exactF/).

    python3 scripts/exact_F_aggregate.py <dir with the per-replicate csv files> [out_dir]
"""
import csv, glob, os, sys, collections, hashlib, datetime, re
src = sys.argv[1]
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(root, 'data', 'exp_pro', 'exactF')
os.makedirs(out, exist_ok=True)
alpha = 0.05
rates, info = [], []
for f in sorted(glob.glob(os.path.join(src, '*.csv'))):
    name = os.path.basename(f)[:-4]
    if name.endswith('_info') or name.startswith('smoke'): continue
    m = re.match(r'stress_(\w+)_(H0|fixed)$', name)
    if m:
        study, design, hyp, n = 'stress', m.group(1), m.group(2), 992
    else:
        design, hyp, n = name.split('_'); study, n = 'main', int(n)
    byrep = collections.defaultdict(dict)
    for r in csv.DictReader(open(f)):
        byrep[int(r['rep'])][(r['method'], r['statistic'], r['weights'])] = float(r['p'])
    reps = len(byrep)
    keys = sorted({k for d in byrep.values() for k in d})
    for (method, statistic, weights) in keys:
        k = sum(1 for d in byrep.values() if d[(method, statistic, weights)] <= alpha)
        rates.append(dict(study=study, design=design, hypothesis=hyp, n=n, method=method, statistic=statistic,
                          weights=weights, rejections=k, reps=reps, rate=k / reps, B=999, grid='full'))
    inf = list(csv.DictReader(open(f[:-4] + '_info.csv')))
    info.append(dict(study=study, design=design, hypothesis=hyp, n=n, reps=reps, r=inf[0]['r'],
                     mean_d=sum(float(x['d']) for x in inf) / len(inf),
                     singular=sum(x['singular'] == 'true' for x in inf) / len(inf),
                     max_cF_outside_span=max(float(x['cF_outside_span']) for x in inf),
                     seconds=float(inf[-1]['t'])))
# the graph-calibration stress study: its 41-grid F and F_G (B = 399), same data streams
for phase, hyp in (('stress_size', 'H0'), ('stress_power', 'fixed')):
    for r in csv.DictReader(open(os.path.join(root, 'f_g', 'results', phase, 'rates.csv'))):
        rates.append(dict(study='stress', design=r['design'], hypothesis=hyp, n=992, method=r['method'] + '_study',
                          statistic=r['statistic'], weights=r['tuning'], rejections=r['rejections'], reps=r['completed'],
                          rate=float(r['rate']), B=r['B'], grid=r['grid']))
cols = ['study', 'design', 'hypothesis', 'n', 'method', 'statistic', 'weights', 'rejections', 'reps', 'rate', 'B', 'grid']
with open(os.path.join(out, 'rates.csv'), 'w', newline='') as fh:
    w = csv.DictWriter(fh, fieldnames=cols); w.writeheader(); w.writerows(rates)
with open(os.path.join(out, 'info.csv'), 'w', newline='') as fh:
    w = csv.DictWriter(fh, fieldnames=list(info[0])); w.writeheader(); w.writerows(info)
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
with open(os.path.join(out, 'run.txt'), 'w') as fh:
    fh.write(f"Aggregated {datetime.datetime.now():%Y-%m-%d %H:%M}; alpha = 0.05.\n"
             "Main-study cells: the first replicates of the paper's study (seed 20260925; 1000 at n <= 1000, 500 at n = 4000),\n"
             "ML, P1 projection, symmetric root, B = 999, full observed-value grid, the six scale columns and the minimum-p rule.\n"
             "Methods: F_gaussian = the package's F test with Gaussian draws; F_exact = Theorem 4 with c_a = c_F (offset plus the\n"
             "package's draws projected by R and rescaled to the observed length); O_F = the same draws without the offset\n"
             "(projected marks, fixed-prediction ordering). Stress cells: the data streams of f_g/stress.jl (base seed 2026102017),\n"
             "1000 fixed-mean null and 500 mean-alternative replicates; F_study and F_G_study are the stored rates of that\n"
             "study (41 quantile positions, B = 399, 500/300 replicates). Per-replicate p-values are not stored.\n")
    for p in ('scripts/exact_F_power.jl', 'scripts/exact_F_stress.jl', 'scripts/exact_F_aggregate.py', 'scripts/exact_lib.jl'):
        fh.write(f"SHA256 {sha(os.path.join(root, p))} {p}\n")
print(f"{len(rates)} rate rows, {len(info)} cells -> {out}")
for i in info: print(f"  {i['study']:6} {i['design']:19} {i['hypothesis']:6} n={i['n']:5} reps={i['reps']:5} r={i['r']:>5} d={i['mean_d']:.4f} sing={i['singular']:.3f} cF_out={i['max_cF_outside_span']:.1e} {i['seconds']:.0f}s")
