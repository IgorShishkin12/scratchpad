#!/usr/bin/env python3
"""Snapshot the Left-to-Solve reduction tree of the Poincare problems.

Usage: python3 tools/reduction_tree.py <path-to-open-math-agents-checkout> <out-prefix>
Writes <out-prefix>.json and <out-prefix>.md with every step, its status and its statement.
"""
import glob, json, os, re, sys
root, out = sys.argv[1], sys.argv[2]
red = {}
for p in glob.glob(os.path.join(root, "reductions", "PoincareConjecture*.lean")):
    rid = os.path.basename(p)[:-5]
    txt = open(p, encoding="utf-8").read()
    red[rid] = {m.group(1): " ".join(m.group(2).split()) for m in re.finditer(
        r"^def\s+(H[1-9])\s*:\s*Prop\s*:=\s*(.*?)(?=^\s*(?:def|theorem|lemma|end|namespace|open|section|variable|@\[)\b|\Z)",
        txt, re.S | re.M)}
def status(step):
    return "proved" if os.path.exists(os.path.join(root, "proofs", step + ".lean")) else "open"
def children(node):
    return [r for r in red if re.fullmatch(re.escape(node) + r"\.R\d+", r)]
rows = []
def walk(node, depth):
    kids = children(node)
    if not kids:
        if not rows or rows[-1]["step"] != node:
            rows.append(dict(step=node, depth=depth, status=status(node), statement=""))
        return
    for r in sorted(kids, key=lambda x: int(x.split(".R")[-1])):
        for k, h in red[r].items():
            rows.append(dict(step=r + "." + k, depth=depth, status=status(r + "." + k), statement=h))
            walk(r + "." + k, depth + 1)
for base in ["PoincareConjecture.poincare_conjecture"] + [
        "PoincareConjecture.poincare_conjecture.variants." + v for v in
        ["dimension_two", "dimension_ge_five", "dimension_four", "smooth_for_three",
         "smooth_implication", "smooth_known_cases", "smooth_dimension_four", "smooth_other_cases"]]:
    walk(base, 0)
json.dump(rows, open(out + ".json", "w"), indent=1)
with open(out + ".md", "w") as f:
    f.write("# Left-to-Solve reduction tree (Poincaré problems)\n\n")
    for r in rows:
        f.write(f"{'  ' * r['depth']}- `{r['step']}` [{r['status']}]\n")
        if r["statement"]:
            f.write(f"{'  ' * r['depth']}  {r['statement'][:700]}\n")
print(len(rows), "steps;", sum(r["status"] == "open" for r in rows), "open")
