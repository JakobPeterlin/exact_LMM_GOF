#!/usr/bin/env python3
"""Generate the main-text statement map of paper1: the number of every
theorem-like statement of main.pdf, its supplement counterpart(s) and the
Lean modules recorded in lean/PROOF_MAP.md. Writes statement-map.md and
replaces the corresponding section of lean/PROOF_MAP.md."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]

# label -> supplement labels; the Lean names come from the coverage table of lean/PROOF_MAP.md,
# so that the published table and the proof map list the same theorems for every statement
SUPP = {
 'prop:finite-rank-main': '',
 'prop:mean-main': 'prop:mean-function',
 'thm:consistency-main': 'thm:exact-power; cor:exact-consistency',
 'lem:residual-space': '',
 'prop:exact-main': 'prop:exact-F',
 'thm:exact-main': '',
 'cor:blind-main': '',
 'cor:joint-main': '',
}
pm = (ROOT / 'lean' / 'PROOF_MAP.md').read_text(encoding='utf-8')
LEAN = {}
for line in pm.splitlines():
    cells = [c.strip() for c in line.strip().strip('|').split('|')]
    if len(cells) < 3 or not cells[1].startswith('`'):
        continue
    for lab in re.findall(r'`([^`]+)`', cells[1]):
        lean = cells[2].replace('`', '').replace('ResidualProcesses.', '')
        lean = re.sub(r' and the .*? below$', ' (further rows in lean/PROOF_MAP.md)', lean)
        lean = re.sub(r'^the rows of the appendix section below$', 'the rows of the appendix section of lean/PROOF_MAP.md', lean)
        LEAN.setdefault(lab, lean)
LEAN.setdefault('cor:joint-main', 'EP.joint_calibration, EP.joint_lower_bound and EP.joint_lower_unconditional')
MAP = {lab: (SUPP[lab], LEAN.get(lab, '?')) for lab in SUPP}
KIND = {'thm': 'Theorem', 'lem': 'Lemma', 'prop': 'Proposition', 'cor': 'Corollary'}

aux = (ROOT / 'main.aux').read_text(errors='replace')
saux = (ROOT / 'supplement.aux').read_text(errors='replace')
snum = dict(re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}', saux))
rows = []
for lab, num in re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}', aux):
    if lab.startswith('S-') or lab.split(':')[0] not in KIND:
        continue
    supp, lean = MAP.get(lab, ('?', '?'))
    supp_num = '; '.join(f'{l} ({snum[l]})' if l in snum else l
                         for l in re.split(r'[;,]\s*', supp))
    rows.append(f'| {KIND[lab.split(":")[0]]} {num} | `{lab}` | {supp_num} | {lean} |')
table = ['# Main-text statement map (Statistical Papers version, restructured: R marks)', '',
         'Every numbered statement of `main.pdf`, its counterpart(s) in the Supplementary Information',
         '(labels with their S-numbers) and the Lean modules that verify it; the module-level theorem',
         'lists and the recorded differences are in `lean/PROOF_MAP.md` and `lean/STATEMENT_CHANGES.md`.', '',
         '| Main text | Label | Supplement | Lean |', '|---|---|---|---|'] + rows
(ROOT / 'statement-map.md').write_text('\n'.join(table) + '\n')
tex = [r'\begingroup\footnotesize\setlength{\LTcapwidth}{\textwidth}', r'\begin{longtable}{@{}p{.17\textwidth}>{\raggedright\arraybackslash}p{.78\textwidth}@{}}',
       r'\caption{Statements of the main paper and the Lean modules that verify them; the S-numbered counterparts are listed in the guide at the start of this supplement, \texttt{lean/PROOF\_MAP.md} lists the theorem names and \texttt{lean/STATEMENT\_CHANGES.md} the recorded differences.}',
       r'\label{tab:statement-map}\\', r'\toprule', r'Main text & Lean modules\\', r'\midrule', r'\endfirsthead',
       r'\caption[]{(continued)}\\\toprule', r'Main text & Lean modules\\', r'\midrule', r'\endhead', r'\bottomrule\endfoot']
for row in rows:
    cells = [c.strip() for c in row.strip('|').split('|')]
    main, lab, supp, lean = cells
    supp_tex = supp.replace('_', r'\_')
    lean_tex = lean.replace('_', r'\_\allowbreak ').replace('.', r'.\allowbreak ').replace(', ', r', \allowbreak ').replace('*', r'$^*$')
    for ch, tex_ch in (('∈', r'$\in$'), ('ᵀ', r'$^{\mathsf T}$'), ('≤', r'$\le$'), ('≥', r'$\ge$'), ('→', r'$\to$'), ('σ̂', r'$\widehat\sigma$'), ('Π', r'$\Pi$'), ('Λ', r'$\Lambda$'),
                       ('–', '--'), ('—', '---'), ('−', '$-$'), ('²', '$^2$'), ('λ', r'$\lambda$'), ('∞', r'$\infty$'), ('‖', r'$\|$'), ('σ', r'$\sigma$')):
        lean_tex = lean_tex.replace(ch, tex_ch)
    lean_tex = ''.join(c if ord(c) < 128 else '?' for c in lean_tex)
    tex.append(f'{main} & {lean_tex}\\\\')
tex += [r'\end{longtable}', r'\endgroup']
(ROOT / 'tables' / 'statement-map.tex').write_text('\n'.join(tex) + '\n')
missing = [lab for lab, _ in re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}', aux)
           if not lab.startswith('S-') and lab.split(':')[0] in KIND and lab not in MAP]
if missing:
    raise SystemExit(f'unmapped main-text statements: {missing}')
print('\n'.join(table))
