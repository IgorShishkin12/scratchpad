#!/usr/bin/env python3
"""Transitive source-import closure of PoincareLib in a DifferentialGeometry checkout.
Usage: python3 compute_dg_closure.py /path/to/differential-geometry-mathdb > modules.txt
"""
from pathlib import Path
import re, sys
root = Path(sys.argv[1])
mods = {".".join(p.relative_to(root).with_suffix("").parts): p for p in root.rglob("*.lean")}
seen, stack = set(), ["PoincareLib"]
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m)
    p = mods.get(m)
    if p is None: continue
    text = re.sub(r"/-.*?-/", "", p.read_text(errors="replace"), flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    for line in text.splitlines():
        line = line.strip()
        if line.startswith("import "):
            stack.extend(x for x in line[7:].split() if x not in seen)
print("\n".join(sorted(m for m in seen if m in mods)))
