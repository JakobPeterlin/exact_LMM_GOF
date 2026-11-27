#!/usr/bin/env python3
"""Reduce the Lean project to the modules that the restructured paper and its supplement need
(Lean/STATEMENT_CHANGES.md, entry 55): delete the modules listed in drop.txt (the complement of the
transitive import closure of the modules behind the kept statements, computed by closure.py),
rewrite the root import file ResidualProcesses.lean, and remove the proof-map rows whose labels
belong to dropped statements. Run from the Lean folder after `lake build` of the current state
succeeds, then `./check.sh` again; nothing here is undone except through git."""
from pathlib import Path
import re, sys

root = Path(__file__).resolve().parents[1]
keep = set((root / 'pruning' / 'keep.txt').read_text().split())
drop = set((root / 'pruning' / 'drop.txt').read_text().split())
mods = {p.stem for p in (root / 'ResidualProcesses').glob('*.lean')}
assert keep <= mods and drop <= mods and not (keep & drop), "lists out of date: rerun closure.py"
unknown = mods - keep - drop
if unknown:
    sys.exit(f'modules not classified (rerun closure.py): {sorted(unknown)[:10]} ...')
# every kept module must import kept modules only
for m in keep:
    imps = set(re.findall(r'^import ResidualProcesses\.(\w+)', (root / 'ResidualProcesses' / f'{m}.lean').read_text(), re.M))
    bad = imps - keep
    assert not bad, f'{m} imports dropped modules {sorted(bad)}'
if '--apply' not in sys.argv:
    print(f'would delete {len(drop)} modules and keep {len(keep)}; run with --apply to do it')
    sys.exit(0)
for m in sorted(drop):
    (root / 'ResidualProcesses' / f'{m}.lean').unlink()
(root / 'ResidualProcesses.lean').write_text(''.join(f'import ResidualProcesses.{m}\n' for m in sorted(keep)))
print(f'deleted {len(drop)} modules; ResidualProcesses.lean now imports {len(keep)} modules; rebuild with `lake build`, then `python3 audit.py` and `./check.sh`')
