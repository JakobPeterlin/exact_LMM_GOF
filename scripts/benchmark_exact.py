#!/usr/bin/env python3
"""Paper 1: the benchmark tables with the exact tests of this paper's study in the process columns.
Reads tables/benchmark.tex (the Wald and likelihood-ratio columns of the companion's run on the same
replicates) and simulations/data/exp_pro/exact1/rates.csv (F_E, O_E, O_1, O_2: CvM, minimum-p rule,
exact calibration); rewrites tables/benchmark.tex and writes tables/benchmark-main.tex (n = 4000)."""
import csv, re, pathlib
ROOT = pathlib.Path(__file__).resolve().parents[1]
SIM = ROOT / 'simulations' / 'data' / 'exp_pro' / 'exact1' / 'rates.csv'
rates = {}
for r in csv.DictReader(open(SIM)):
    if r['law'] == 'gauss' and r['calibration'] == 'exact' and r['statistic'] == 'CvM' and r['weights'] == 'minp':
        rates[(r['design'], r['hypothesis'], int(float(r['n'])), r['process'])] = float(r['rate'])
NEWCAP = r'''\caption{Rejection rates at $\alpha=0.05$ of the exact tests $F_E$, $O_E$ and the factor-specific $O_E$ tests with CvM (minimum-$p$ rule over $\lambda=c/I$, $c\in\{1,2,10,100,1000\}$), from this paper's study (the minimum-$p$ CvM entries of Tables~\ref{tab:exact-nested} and~\ref{tab:exact-crossed}), and of the tests that name the alternative, computed by the companion paper on the same 1000 replicates (ML fits, $B=999$): the Wald $z$-test of the $x_1^2$ coefficient in the fitted model augmented by $x_1^2$, and the likelihood-ratio tests $\mathrm{LRT}_l$ of one additional correlated random slope for factor $l$ (reference $\tfrac12\chi^2_k+\tfrac12\chi^2_{k+1}$, $k$ the number of random coefficients of the factor in the fitted model).}'''+'\n'
HYP = {'$H_0$': 'H0', 'omitted $x_1^2$': 'fixed', 'omitted slope, level 1': 'slope1', 'omitted slope, level 2': 'slope2'}
src = (ROOT / 'tables' / 'benchmark.tex').read_text().splitlines()
out, design, hyp, rows = [], None, None, []
for line in src:
    m = re.match(r'^(\\multirow\{8\}\{\*\}\{(\w+)\})? & (\\multirow\{2\}\{\*\}\{([^}]*)\})? & (\d+) & ', line)
    if m:
        if m.group(2): design = m.group(2)
        if m.group(4): hyp = HYP[m.group(4)]
        n = int(m.group(5))
        cells = [c.strip() for c in line.rstrip(' \\').split('&')]
        for k, proc in enumerate(('F', 'O', 'O_1', 'O_2')):
            cells[3 + k] = '%.3f' % rates[(design, hyp, n, proc)]
        line = ' & '.join(cells) + r' \\'
        rows.append((design, hyp, n, cells))
    out.append(line)
text = '\n'.join(out) + '\n'
text = re.sub(r'\\caption\{.*?\}\n', lambda m: NEWCAP, text, count=1, flags=re.S)
text = text.replace(r'design & hypothesis & $n$ & $F$ & $O$ & $O_{1}$ & $O_{2}$ & Wald $x_1^2$', r'design & hypothesis & $n$ & $F_E$ & $O$ & $O_{1}$ & $O_{2}$ & Wald $x_1^2$')
(ROOT / 'tables' / 'benchmark.tex').write_text(text)
LAB = {'H0': 'nothing ($H_0$)', 'fixed': '$x_1^2$', 'slope1': 'subject slope', 'slope2': {'nested': 'centre slope', 'crossed': 'item slope'}}
main = [r'\begin{table}[tb]', r'\centering\footnotesize\setlength{\tabcolsep}{4pt}',
 r'\caption{Rejection rates at $\alpha=0.05$ and $n=4000$ of the exact tests ($F_E$, $O_E$ and the factor-specific tests; CvM with the minimum-$p$ rule) against tests that name the alternative, on the same 1000 replicates of the nested and crossed designs (ML fits, $B=999$): the Wald $z$-test of $x_1^2$ added to the fitted model and the likelihood-ratio tests $\mathrm{LRT}_l$ of one additional correlated random slope for factor $l$ with the boundary-corrected reference, computed by the companion paper on these replicates. $^{\dagger}$: the fitted model already contains the slope of that covariate for that factor, so a slope of the other covariate is added; these entries are sizes, or the reaction of the test to a misspecification elsewhere. $n=1000$ and the details are in Table~\ref{S-tab:benchmark}.}',
 r'\label{tab:benchmark-main}', r'\begin{tabular}{@{}llrrrrrrr@{}}', r'\toprule',
 r'Design & omitted & $F_E$ & $O$ & $O_1$ & $O_2$ & Wald $x_1^2$ & $\mathrm{LRT}_1$ & $\mathrm{LRT}_2$ \\', r'\midrule']
for design in ('nested', 'crossed'):
    first = True
    for hyp in ('H0', 'fixed', 'slope1', 'slope2'):
        cells = next(c for d, h, n, c in rows if d == design and h == hyp and n == 4000)
        lab = LAB[hyp][design] if isinstance(LAB[hyp], dict) else LAB[hyp]
        main.append(f"{design if first else ''} & {lab} & " + ' & '.join(cells[3:10]) + r' \\')
        first = False
    if design == 'nested': main.append(r'\addlinespace[2pt]')
main += [r'\bottomrule', r'\end{tabular}', r'\end{table}']
(ROOT / 'tables' / 'benchmark-main.tex').write_text('\n'.join(main) + '\n')
print('benchmark tables with exact process columns;', len(rows), 'rows')
