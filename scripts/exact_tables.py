#!/usr/bin/env python3
"""Write the exact-test tables of the Supplementary Information from the cell-level rates of the
simulation repository (simulations/data/exp_pro/exact/exact_rates.csv, produced by
scripts/exact_test.jl there): tables/exact-main.tex (CvM, all hypotheses, n = 250, 1000, 4000) and
tables/exact-ks.tex (KS, null hypothesis only, same sample sizes). No computation beyond reading
and formatting the stored rates."""
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CSV = ROOT / 'simulations' / 'data' / 'exp_pro' / 'exact' / 'exact_rates.csv'
DESIGNS = [('single', 'one level'), ('nested', 'nested'), ('crossed', 'crossed'),
           ('finite', '5 centres'), ('three', 'three levels')]
HYPOTHESES = [('H0', '$H_0$'), ('slope1', 'slope 1'), ('slope2', 'slope 2')]
NS = ['250', '1000', '4000']
PROCESSES = ['O', 'O_1', 'O_2']
WEIGHTS = ['indicator', 'minp']

rows = list(csv.DictReader(open(CSV)))
cell = {}
for r in rows:
    cell[(r['design'], r['hypothesis'], r['n'], r['process'], r['statistic'], r['weights'], r['calibration'])] = r


def fmt(x):
    s = f'{float(x):.3f}'
    return s[1:] if s.startswith('0') else s


def body(statistic, hypotheses):
    lines = []
    for di, (design, dlabel) in enumerate(DESIGNS):
        hyps = [(h, hl) for h, hl in hypotheses
                if (design, h, '250', 'O', statistic, 'indicator', 'exact') in cell]
        nrows = len(hyps) * len(NS)
        first_design = True
        for hi, (h, hl) in enumerate(hyps):
            for ni, n in enumerate(NS):
                vals = []
                for w in WEIGHTS:
                    for p in PROCESSES:
                        g = cell.get((design, h, n, p, statistic, w, 'gaussian'))
                        e = cell.get((design, h, n, p, statistic, w, 'exact'))
                        vals += [fmt(g['rate']) if g else '--', fmt(e['rate']) if e else '--']
                ref = cell[(design, h, n, 'O', statistic, 'indicator', 'exact')]
                dbar = f"{float(ref['mean_d']):.2f}"
                sing = f"{float(ref['singular']):.2f}"
                lead = (f'\\multirow{{{nrows}}}{{*}}{{{dlabel}}}' if first_design else '') + ' & '
                lead += (f'\\multirow{{{len(NS)}}}{{*}}{{{hl}}}' if ni == 0 else '') + ' & '
                lines.append(lead + n + ' & ' + ' & '.join(vals) + f' & {dbar} & {sing} \\\\')
                first_design = False
            if hi < len(hyps) - 1:
                lines.append('\\addlinespace[1pt]')
        if di < len(DESIGNS) - 1:
            lines.append('\\midrule')
    return '\n'.join(lines)


HEAD = r"""\begin{tabular}{@{}llr rrrrrr rrrrrr rr@{}}
\toprule
 & & & \multicolumn{6}{c}{indicator weights} & \multicolumn{6}{c}{minimum-$p$ rule} & & \\
\cmidrule(lr){4-9}\cmidrule(lr){10-15}
 & & & \multicolumn{2}{c}{$O$} & \multicolumn{2}{c}{$O_1$} & \multicolumn{2}{c}{$O_2$} & \multicolumn{2}{c}{$O$} & \multicolumn{2}{c}{$O_1$} & \multicolumn{2}{c}{$O_2$} & & \\
\cmidrule(lr){4-5}\cmidrule(lr){6-7}\cmidrule(lr){8-9}\cmidrule(lr){10-11}\cmidrule(lr){12-13}\cmidrule(lr){14-15}
design & hypothesis & $n$ & G & E & G & E & G & E & G & E & G & E & G & E & $\bar d$ & sing. \\
\midrule
"""
TAIL = "\n\\bottomrule\n\\end{tabular}\n\\end{table}\n"

CAPTION_CVM = r"""\caption{Gaussian (G) and exact-conditional (E) calibrations of the CvM tests of the projected processes at $\alpha=0.05$ in the simulation designs at $n=250$, $1000$ and $4000$: rejection rates on the first 1000 replicates of the paper's study (ML fits, $B=999$; the Gaussian $p$-values are those of the main study), with indicator weights ($\lambda=\infty$) and the minimum-$p$ rule (minimum-$p$ rule over $\lambda=c/I$, $c\in\{1,2,10,100,1000\}$). E replaces the $b$th secondary mark vector of every projected process by $\bm c_O+d\sqrt r\,\bm R\bm\xi_b/\|\bm R\bm\xi_b\|$ with the same Gaussian draws $\bm\xi_b$, orderings, scales and statistics, where $\bm R$ projects onto $\operatorname{col}[\bm X,\bm Z]^{\perp}$ of the fitted model, $r=n-\operatorname{rank}[\bm X,\bm Z]$, $d=\|\bm R\bm y\|/(\widehat\sigma\sqrt r)$ and $\bm c_O=\widehat\sigma^{-1}\bm P\bm M\bm\Pi\bm y$ ($\bm P=\bm I-\bm Z\bm Z^{+}$, $\bm M$ the GLS residual map at $\widehat{\bm V}$, $\bm\Pi=\bm I-\bm R$), so that the primary marks $\widehat\sigma^{-1}\bm P\widehat{\bm e}=\bm c_O+\widehat\sigma^{-1}\bm R\bm y$ are unchanged. $\bar d$ is the mean of $d$ and ``sing.'' the share of singular ML fits over the replicates of the row. Under $H_0$ the entries are sizes, under the omitted-slope alternatives (slope 1: the subject slope omitted from the fit; slope 2: the slope of level 2) powers. $O_1$ indexes level 1 (subjects), $O_2$ level 2 (centres, items or centres); the five-centre design has no level-2 slope. Monte Carlo standard error at most 0.016 (0.007 at the nominal level). Leading zeros are omitted.}
\label{tab:exact-simulation}
"""
CAPTION_KS = r"""\caption{Gaussian (G) and exact-conditional (E) sizes of the KS tests of the projected processes at $\alpha=0.05$ under $H_0$ in the simulation designs at $n=250$, $1000$ and $4000$, computed as in Table~\ref{tab:exact-simulation} on the same replicates and draws; together with the $H_0$ rows of that table these are the cells summarised in the exact-test columns of Table~\ref{M-tab:size-summary} of the paper. Monte Carlo standard error 0.007. Leading zeros are omitted.}
\label{tab:exact-ks}
"""

(ROOT / 'tables' / 'exact-main.tex').write_text(
    "\\begin{table}[htbp]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{1.7pt}\n" + CAPTION_CVM + HEAD
    + body('CvM', HYPOTHESES) + TAIL)
(ROOT / 'tables' / 'exact-ks.tex').write_text(
    "\\begin{table}[htbp]\n\\centering\n\\scriptsize\n\\setlength{\\tabcolsep}{1.7pt}\n" + CAPTION_KS + HEAD
    + body('KS', HYPOTHESES[:1]) + TAIL)
print('wrote tables/exact-main.tex and tables/exact-ks.tex')
