#!/usr/bin/env python3
"""Ask Lean for the transitive axioms of every theorem in this project."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
def theorem_names(text):
    """Fully qualified names of the theorems declared in a Lean source.

    Namespaces are tracked from `namespace`/`end` lines, and block comments
    and docstrings are skipped so that prose beginning with "theorem" is
    not mistaken for a declaration."""
    stack = []
    found = []
    depth = 0
    for line in text.splitlines():
        stripped = line.strip()
        if depth == 0:
            if re.match(r'^namespace\s+(\S+)', stripped):
                stack.append(re.match(r'^namespace\s+(\S+)', stripped).group(1))
                continue
            if re.match(r'^end\s+(\S+)', stripped) and stack and \
                    re.match(r'^end\s+(\S+)', stripped).group(1) == stack[-1]:
                stack.pop()
                continue
            match = re.match(r"^(?:@\[[^\]]*\]\s*)?theorem\s+(\w[\w']*)", line)
            if match:
                found.append('.'.join(stack + [match.group(1)]))
        depth += stripped.count('/-') - stripped.count('-/')
        depth = max(depth, 0)
    return found


def main():
    # No source module may escape the compiled-environment audit merely by
    # being absent from the library root (including definition-only files).
    modules = {f'ResidualProcesses.{p.stem}'
               for p in (root / 'ResidualProcesses').glob('*.lean')}
    imports = set(re.findall(r'^import\s+(\S+)',
                            (root / 'ResidualProcesses.lean').read_text(), re.M))
    if modules - imports:
        raise SystemExit(f'Library root omits project modules: {sorted(modules-imports)}')
    names = []
    for path in sorted((root / 'ResidualProcesses').glob('*.lean')):
        names.extend(theorem_names(path.read_text()))
    if not names:
        raise SystemExit('No theorems found; refusing an empty audit.')
    if len(names) != len(set(names)):
        raise SystemExit('Duplicate parsed theorem names; refusing an incomplete audit.')
    audit_source = 'import ResidualProcesses\n\n' + ''.join(f'#print axioms {n}\n' for n in names)
    (root / 'Audit.lean').write_text(audit_source)
    result = subprocess.run(['lake', 'env', 'lean', 'Audit.lean'], cwd=root,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (root / 'axioms.log').write_text(result.stdout)
    if result.returncode:
        print(result.stdout)
        raise SystemExit(result.returncode)
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    checked = set()
    for name, body in re.findall(r"'([^\n]+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout, re.S):
        checked.add(name)
        dependencies = {x.strip() for x in body.split(',') if x.strip()}
        if dependencies - allowed:
            raise SystemExit(f'Unapproved axiom dependencies for {name}: {dependencies - allowed}')
    checked.update(re.findall(r"'([^\n]+)' does not depend on any axioms", result.stdout))
    if checked != set(names):
        raise SystemExit(f'Audit output mismatch: missing={set(names)-checked}, extra={checked-set(names)}')
    print(f'Axiom audit passed for all {len(names)} project theorems.')
    print('Only propext, Classical.choice, and Quot.sound are permitted.')

    # Every theorem named in PROOF_MAP.md must be one of the audited theorems,
    # and every theorem-like label of the paper and the supplement must appear in the map.
    proof_map = (root / 'PROOF_MAP.md').read_text()
    mapped = set(re.findall(r"`(ResidualProcesses(?:\.\w[\w']*)+)`", proof_map))
    unknown = mapped - set(names)
    if unknown:
        raise SystemExit(f'PROOF_MAP.md names non-theorems or unknown names: {sorted(unknown)}')
    # The labels are those of the current paper and supplement (main.tex and sections/*.tex of
    # the parent folder); source-baseline.tex is the historical source of the original statements.
    docs = [root.parent / 'main.tex'] + sorted((root.parent / 'sections').glob('*.tex'))
    labels = []
    for doc in docs:
        labels.extend(re.findall(r'\\begin\{(?:theorem|lemma|proposition|corollary)\}(?:\[[^\]]*\])?\s*'
                                 r'\\label\{([^}]+)\}', doc.read_text()))
    missing = [label for label in labels if f'`{label}`' not in proof_map]
    if missing:
        raise SystemExit(f'PROOF_MAP.md is missing paper labels: {missing}')
    print(f'PROOF_MAP.md: {len(mapped)} mapped theorems audited; all {len(labels)} labels of the paper and supplement mapped.')


if __name__ == '__main__':
    main()
