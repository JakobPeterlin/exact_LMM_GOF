#!/usr/bin/env python3
"""Regenerate Paper 1's numerical rotation/refit table from retained comparisons."""
import csv
from pathlib import Path

root = Path(__file__).resolve().parents[1]
with (root / "data/exp_pro/rewrite_rotation/rotations.csv").open() as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 600
assert len({(r["layout"],r["rep"],r["reml"],r["rotation"]) for r in rows}) == 600
assert max(float(r["fixed_parameter_quadratic_error"]) for r in rows) < 2.2e-15
lines = [r"\begin{tabular}{@{}llrrrrr@{}}", r"\toprule",
         r"Layout & Fit & Singular & Deviance & $\widehat{\bm\beta}$ & $\widehat\sigma$ & Ordering\\", r"\midrule"]


def fmt(x):
    m,e = f"{x:.2e}".split("e")
    return f"${m}\\!\\times\\!10^{{{int(e)}}}$"


for layout in ("small_rank", "boundary"):
    for mode in ("false", "true"):
        rs = [r for r in rows if r["layout"] == layout and r["reml"] == mode]
        assert len(rs) == 150
        vals = [max(float(r[k]) for r in rs) for k in
                ("deviance_error", "beta_error", "sigma_error", "ordering_error")]
        sing = sum(r["singular_original"] == "true" and r["rotation"] == "1" for r in rs)
        lines.append(("Small rank" if layout == "small_rank" else "Boundary") + " & " +
                     ("ML" if mode == "false" else "REML") + " & " + str(sing) + " & " +
                     " & ".join(map(fmt,vals)) + r"\\")
lines += [r"\bottomrule", r"\end{tabular}"]
(root.parent / "paper1/tables/rotation-refit.tex").write_text("\n".join(lines)+"\n")
print("Validated 600 unique rotation comparisons and generated table.")
