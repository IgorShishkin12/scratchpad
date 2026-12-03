#!/usr/bin/env python3
"""Import-closure size of a DifferentialGeometry declaration module.

Usage: python3 tools/closure.py <path-to-differential-geometry-checkout> <Module.Name> [more modules]
Prints the number of modules and lines in the transitive import closure (DifferentialGeometry.* only),
and the forbidden-construct census that matters for inlining into a single Left-to-Solve proof file.
"""
import os, re, sys
from collections import defaultdict

root = sys.argv[1]
targets = sys.argv[2:]
mods, lines = {}, {}
for dp, dn, fn in os.walk(root):
    if "/.git" in dp:
        continue
    for f in fn:
        if f.endswith(".lean"):
            p = os.path.join(dp, f)
            if os.path.islink(p) and not os.path.exists(p):
                continue
            txt = open(p, encoding="utf-8", errors="replace").read()
            m = os.path.relpath(p, root)[:-5].replace("/", ".")
            mods[m] = [i for i in re.findall(r"^import\s+([A-Za-z0-9_.]+)", txt, re.M) if i.startswith("DifferentialGeometry")]
            lines[m] = txt.count("\n")

def closure(start):
    seen, st = set(), [start]
    while st:
        m = st.pop()
        if m in seen:
            continue
        seen.add(m)
        st.extend(mods.get(m, []))
    return seen

FORB = ["attribute", "notation", "macro", "syntax", "elab", "native_decide", "opaque", "partial",
        "unsafe", "implemented_by", "extern", "initialize", "run_cmd", "simproc", "sorry", "admit",
        "axiom", "local instance", "scoped", "noncomputable", "private", "structure", "class",
        "inductive", "instance", "example", "abbrev"]
for t in targets:
    c = closure(t)
    print(f"== {t}: {len(c)} modules, {sum(lines[m] for m in c)} lines")
    d = defaultdict(lambda: [0, 0])
    for m in c:
        k = ".".join(m.split(".")[:3]); d[k][0] += 1; d[k][1] += lines[m]
    for k, v in sorted(d.items(), key=lambda kv: -kv[1][1])[:12]:
        print(f"   {v[0]:6d} modules {v[1]:9d} lines  {k}")
    cnt = defaultdict(int)
    for m in c:
        txt = open(os.path.join(root, m.replace(".", "/") + ".lean"), encoding="utf-8", errors="replace").read()
        for k in FORB:
            cnt[k] += len(re.findall(r"(?<![\w.])" + re.escape(k) + r"(?![\w.])", txt))
        cnt['"'] += txt.count('"')
    print("   forbidden-construct census:", dict(cnt))
