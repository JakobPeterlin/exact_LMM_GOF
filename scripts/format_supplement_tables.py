#!/usr/bin/env python3
"""Make two legacy simulation-table exports break across pages.

Run after regenerating the simulation exports. Already formatted tables are
left untouched; numerical rows and captions are preserved.
"""
from pathlib import Path

root = Path(__file__).resolve().parents[1]
for name, columns in (("exact-main", 17), ("projection-compare", 15)):
    path = root / "tables" / (name + ".tex")
    if not path.exists():
        continue
    source = path.read_text()
    if r"\begin{longtable}" in source:
        continue
    lines = source.splitlines()
    caption = next(l for l in lines if l.startswith(r"\caption"))
    label = next(l for l in lines if l.startswith(r"\label"))
    begin = next(i for i, l in enumerate(lines) if l.startswith(r"\begin{tabular}"))
    middle = next(i for i in range(begin, len(lines)) if lines[i] == r"\midrule")
    end = lines.index(r"\end{tabular}")
    assert lines[end-1] == r"\bottomrule"
    header = lines[begin+1:middle+1]
    body = lines[middle+1:end-1]
    # Allow page breaks only at design boundaries, preserving multirow cells.
    body = [l + "*" if l.endswith(r"\\") else l for l in body]
    for i, line in enumerate(body):
        if line == r"\midrule":
            previous = next(j for j in range(i-1, -1, -1) if body[j].endswith(r"\\*"))
            body[previous] = body[previous][:-1]
    out = [
        r"\begingroup",
        r"\AtBeginEnvironment{longtable}{\scriptsize\renewcommand{\arraystretch}{1}}",
        next(l for l in lines if l.startswith(r"\setlength")),
        r"\setlength{\LTcapwidth}{\textwidth}",
        lines[begin].replace("tabular", "longtable"),
        caption, label + r"\\", *header, r"\endfirsthead",
        r"\caption[]{Continued.}\\", *header, r"\endhead",
        r"\midrule", rf"\multicolumn{{{columns}}}{{r}}{{Continued on next page}}\\",
        r"\endfoot", r"\bottomrule", r"\endlastfoot",
        *body, r"\end{longtable}", r"\endgroup",
    ]
    path.write_text("\n".join(out) + "\n")
    print(f"Formatted {path.relative_to(root)}; numerical rows unchanged.")
