#!/usr/bin/env python3
"""Estimate a small Mathlib import set for a Lean file (no elaboration needed).

Usage: python3 tools/min_imports.py <mathlib-checkout> <lean-file> [--json out.json]

Scans Mathlib's sources once for (a) the import graph and (b) an index declaration-name -> modules,
extracts the identifiers used in the file, and prints the modules that define them together with the
size of the transitive closure.  Ambiguous short names are resolved to candidates that are already
in the closure (fixed point).  The result is a starting point: notations and instances can still be
missing, so compile and iterate.
"""
import os, re, sys, json, collections

root, target = sys.argv[1], sys.argv[2]
mathlib = os.path.join(root, "Mathlib")
import_re = re.compile(r"^(?:public\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)", re.M)
decl_re = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+|scoped\s+|local\s+|nonrec\s+)*"
    r"(?:public\s+|meta\s+)*(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.M)
imports, index, olean_size = {}, collections.defaultdict(set), {}
for dp, dn, fn in os.walk(mathlib):
    for f in fn:
        if not f.endswith(".lean"):
            continue
        p = os.path.join(dp, f)
        mod = "Mathlib." + os.path.relpath(p, mathlib)[:-5].replace(os.sep, ".")
        txt = open(p, encoding="utf-8", errors="replace").read()
        imports[mod] = [i for i in import_re.findall(txt) if i.startswith("Mathlib.")]
        for nm in decl_re.findall(txt):
            index[nm].add(mod)
            index[nm.split(".")[-1]].add(mod)
        o = os.path.join(root, ".lake", "build", "lib", "lean", mod.replace(".", os.sep) + ".olean")
        try:
            olean_size[mod] = os.path.getsize(o)
        except OSError:
            olean_size[mod] = 0

def closure(seeds):
    seen, st = set(), list(seeds)
    while st:
        m = st.pop()
        if m in seen:
            continue
        seen.add(m)
        st.extend(imports.get(m, []))
    return seen

src = open(target, encoding="utf-8").read()
# drop comments crudely
src = re.sub(r"/-.*?-/", " ", src, flags=re.S)
src = re.sub(r"--[^\n]*", " ", src)
toks = set(re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*", src))
toks |= {t.split(".")[-1] for t in list(toks)}
toks = {t.strip(".") for t in toks if len(t.strip(".")) > 1}
direct, ambiguous = set(), {}
for t in toks:
    c = index.get(t)
    if not c:
        continue
    if len(c) == 1:
        direct |= c
    else:
        ambiguous[t] = c
if "--no-tactic-umbrella" not in sys.argv:
    direct.add("Mathlib.Tactic")
if "--extra" in sys.argv:  # modules that define notations the identifier scan cannot see
    direct |= set(sys.argv[sys.argv.index("--extra") + 1].split(","))
cl = closure(direct)
for _ in range(6):
    add = set()
    for t, c in ambiguous.items():
        hit = c & cl
        if hit:
            add |= hit
    if not add:
        break
    cl = closure(direct | add)
size = sum(olean_size.get(m, 0) for m in cl)
print(f"identifiers: {len(toks)}; resolved modules: {len(direct)}; closure: {len(cl)} modules, {size/1e9:.2f} GB of .olean")
print("top-level areas:", collections.Counter(".".join(m.split(".")[:2]) for m in cl).most_common(12))
if "--json" in sys.argv:
    json.dump({"closure": sorted(cl), "direct": sorted(direct)}, open(sys.argv[sys.argv.index("--json") + 1], "w"))
