#!/usr/bin/env python3
"""Recompile the exact-power extension proofs and reject nonstandard axioms.

Uses the Lean project given by --paper-lean (pinned toolchain, pinned and built
Mathlib, built base modules), by default ../.. relative to this file, i.e.
paper1/lean.  Every module of lean/ is compiled in dependency order; all
compiler output and .olean files go to a temporary directory.  The script then
prints the axioms of every named declaration of the extension and fails if any
axiom other than propext, Classical.choice and Quot.sound appears.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--paper-lean', type=Path)
args = parser.parse_args()
root = Path(__file__).resolve().parent
paper = (args.paper_lean or root.parent).resolve()
# Dependency order.  The modules import Mathlib, earlier modules of this list and
# base modules ResidualProcesses.* (checked below to have the same sources here
# and in the --paper-lean project, together with all their transitive imports).
modules = ['EPPower', 'EPRootCvm', 'EPMoment', 'EPSup', 'EPSupTransfer', 'EPAssembly', 'EPKolmogorov', 'EPJoint', 'EPMeanIndependence', 'EPTightness', 'EPGridMoment', 'EPReflection', 'EPGaussianPrefix', 'EPProjectionMaximum', 'EPOrderedWeights', 'EPOrderedKS', 'EPActual', 'EPHomogeneous',
           'EPExactInstances', 'EPExactLaw', 'EPExactMean', 'EPExactSecondary', 'EPExactAnchored',
           'EPRateML', 'EPRateJoint', 'EPRateColumns', 'EPRateMoment', 'EPRatePower', 'EPRateGaussian', 'EPAudit']
present = sorted(p.stem for p in (root / 'lean').glob('*.lean'))
if sorted(modules) != present:
    raise SystemExit(f'FAILED: module list {sorted(modules)} differs from sources {present}')

for name in modules:
    text = (root / 'lean' / (name + '.lean')).read_text()
    code = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
    code = re.sub(r'--[^\n]*', '', code)
    if re.search(r'\b(sorry|admit)\b', code) or re.search(r'^\s*axiom\s', code, flags=re.M):
        raise SystemExit(f'FAILED: {name} contains sorry, admit or an axiom declaration')

# Base modules: the transitive closure of the ResidualProcesses imports must have
# identical sources in this paper's lean/ResidualProcesses and in --paper-lean.
own_base = root.parent / 'ResidualProcesses'
used_base = paper / 'ResidualProcesses'
todo = []
for name in modules:
    todo += re.findall(r'^import (ResidualProcesses\.\S+)', (root / 'lean' / (name + '.lean')).read_text(),
                       flags=re.M)
closure = set()
while todo:
    mod = todo.pop()
    if mod in closure:
        continue
    closure.add(mod)
    rel = mod.split('.', 1)[1].replace('.', '/') + '.lean'
    own, used = own_base / rel, used_base / rel
    if not own.exists() or not used.exists() or own.read_bytes() != used.read_bytes():
        raise SystemExit(f'FAILED: base module {mod} differs or is missing')
    todo += re.findall(r'^import (ResidualProcesses\.\S+)', own.read_text(), flags=re.M)
print(f'PASS base sources: {len(closure)} imported base modules identical', flush=True)

lean = subprocess.check_output(['lake', 'env', 'which', 'lean'], cwd=paper, text=True).strip()
lean_path = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=paper,
                                    text=True).strip()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
with tempfile.TemporaryDirectory(prefix='ep-lean-') as tmp:
    out = Path(tmp)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(out) + os.pathsep + lean_path
    declarations = []
    for name in modules:
        source = root / 'lean' / (name + '.lean')
        proc = subprocess.run([lean, '-R', str(source.parent), '-o', str(out / (name + '.olean')),
                               str(source)], cwd=paper, env=env, text=True, capture_output=True)
        log = proc.stdout + proc.stderr
        if proc.returncode or "declaration uses 'sorry'" in log or 'error:' in log:
            print(log)
            raise SystemExit(f'FAILED: {name}')
        print(f'PASS {name}', flush=True)
        # Collect the named declarations (comments removed first; private ones cannot be
        # named from the audit file and are covered through the declarations that use them).
        code = re.sub(r'/\-.*?\-/', '', source.read_text(), flags=re.S)
        code = re.sub(r'--[^\n]*', '', code)
        nested = []
        for line in code.splitlines():
            opened = re.match(r'namespace\s+(\S+)\s*$', line.strip())
            if opened and opened.group(1) != 'EP':
                nested.append(opened.group(1))
            closed = re.match(r'end\s+(\S+)\s*$', line.strip())
            if closed and nested and nested[-1] == closed.group(1):
                nested.pop()
            namespace = '.'.join(['EP'] + nested)
            match = re.match(r'(?:noncomputable )?(?:def|theorem|lemma|abbrev|structure)\s+(\S+)',
                             line)
            if match:
                declarations.append(namespace + '.' + match.group(1))
    audit = out / 'AuditEP.lean'
    audit.write_text(''.join(f'import {m}\n' for m in modules) + '\n' +
                     ''.join(f'#print axioms {d}\n' for d in declarations))
    proc = subprocess.run([lean, str(audit)], cwd=paper, env=env, text=True, capture_output=True)
    if proc.returncode:
        print(proc.stdout + proc.stderr)
        raise SystemExit('FAILED: axiom audit')
    used = set()
    for group in re.findall(r'depends on axioms:\s*\[([^]]*)\]', proc.stdout):
        used.update(x.strip() for x in group.split(',') if x.strip())
    if used - allowed:
        raise SystemExit(f'FAILED: unexpected axioms {used - allowed}')
    if len(re.findall(r'depends on axioms:|does not depend on any axioms',
                      proc.stdout)) != len(declarations):
        print(proc.stdout)
        raise SystemExit('FAILED: incomplete axiom audit')
    print(f'PASS axiom audit: {len(modules)} modules, {len(declarations)} named declarations; '
          f'axioms used: {", ".join(sorted(used))}')
    print(subprocess.check_output([lean, '--version'], cwd=paper, text=True).strip())
