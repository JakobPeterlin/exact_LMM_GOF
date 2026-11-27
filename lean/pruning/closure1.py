#!/usr/bin/env python3
"""Paper 1 (exact tests): the transitive import closure of the Lean modules behind the theorem-like
statements of paper1/main.tex and paper1/sections/*.tex, read off PROOF_MAP.md, plus the modules of
the permutation calibration. Writes pruning/keep.txt and pruning/drop.txt for prune.py."""
import re, glob, os, sys, collections
from pathlib import Path
root = Path(__file__).resolve().parents[1]          # paper1/Lean
paper = root.parent
mods = {p.stem for p in (root / 'ResidualProcesses').glob('*.lean')}
imports = {m: set(re.findall(r'^import ResidualProcesses\.([A-Za-z0-9_]+)', (root / 'ResidualProcesses' / f'{m}.lean').read_text(encoding='utf-8'), re.M)) for m in mods}
# theorem-like labels of the documents
labels = set()
for f in [paper / 'main.tex'] + sorted((paper / 'sections').glob('*.tex')):
    s = f.read_text(encoding='utf-8')
    labels |= set(re.findall(r'\\begin\{(?:theorem|lemma|proposition|corollary)\}(?:\[[^\]]*\])?\s*\\label\{([^}]+)\}', s))
    # labels on the line after the environment (\begin{...}[title]\n\label{...})
    labels |= set(re.findall(r'\\begin\{(?:theorem|lemma|proposition|corollary)\}[^\n]*\n\\label\{([^}]+)\}', s))
pm = (root / 'PROOF_MAP.md').read_text(encoding='utf-8')
# collect theorem names from the proof-map rows/paragraphs mentioning kept labels
needed = set()
for para in re.split(r'\n\s*\n', pm):
    labs = set(re.findall(r'`([a-z]+:[A-Za-z0-9-]+)`', para))
    if labs & labels:
        for t in re.findall(r'`ResidualProcesses\.([A-Za-z0-9_]+)(?:\.[A-Za-z0-9_\']+)?`', para):
            if t in mods: needed.add(t)
for row in pm.split('\n'):
    if row.startswith('|'):
        labs = set(re.findall(r'`([a-z]+:[A-Za-z0-9-]+)`', row))
        if labs & labels:
            for t in re.findall(r'`ResidualProcesses\.([A-Za-z0-9_]+)(?:\.[A-Za-z0-9_\']+)?`', row):
                if t in mods: needed.add(t)
needed |= {'OPExchangeability', 'OPExactCalibration'} & mods
closure = set(); stack = list(needed)
while stack:
    m = stack.pop()
    if m in closure: continue
    closure.add(m); stack.extend(imports.get(m, ()))
others = mods - closure
def lines(m): return sum(1 for _ in open(root / 'ResidualProcesses' / f'{m}.lean', encoding='utf-8'))
print(f'labels: {len(labels)}; modules: {len(mods)}; directly needed: {len(needed)}; closure: {len(closure)} ({sum(lines(m) for m in closure)} lines); dropped: {len(others)} ({sum(lines(m) for m in others)} lines)')
unmapped = sorted(l for l in labels if not re.search(r'`' + re.escape(l) + r'`', pm))
print('labels without a proof-map entry:', unmapped)
(root / 'pruning' / 'keep.txt').write_text('\n'.join(sorted(closure)) + '\n')
(root / 'pruning' / 'drop.txt').write_text('\n'.join(sorted(others)) + '\n')
