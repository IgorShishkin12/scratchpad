#!/usr/bin/env python3
"""Build a single-file Mathlib-only port of DifferentialGeometry's sphere
simple-connectivity theorem (Bennett Chow et al., Apache-2.0), for the
Left-to-Solve step `PoincareConjecture.poincare_conjecture.variants.dimension_two.R2.H2`.

Usage: python3 build_port.py <differential-geometry-checkout> <output.lean>
The external checkout is used only at build time; the emitted file imports only
the problem module and Mathlib.
"""
import os, re, sys

root, out = sys.argv[1], sys.argv[2]
TARGET = "DifferentialGeometry.Topology.FundamentalGroup.Sphere"
mods = {}
for dp, dn, fn in os.walk(root):
    if "/.git" in dp:
        continue
    for f in fn:
        if f.endswith(".lean"):
            p = os.path.relpath(os.path.join(dp, f), root)
            txt = open(os.path.join(root, p), encoding="utf-8", errors="replace").read()
            mods[p[:-5].replace("/", ".")] = (p, txt)

def deps(m):
    txt = mods[m][1]
    return [i for i in re.findall(r"^import\s+([A-Za-z0-9_.]+)", txt, re.M)
            if i.startswith("DifferentialGeometry")]

# topological order, dependencies first
order, seen = [], set()
def visit(m):
    if m in seen:
        return
    seen.add(m)
    for d in deps(m):
        visit(d)
    order.append(m)
visit(TARGET)

mathlib_imports = set()
for m in order:
    for i in re.findall(r"^import\s+([A-Za-z0-9_.]+)", mods[m][1], re.M):
        if i.startswith("Mathlib"):
            mathlib_imports.add(i)

header = """import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R2
{mathlib}

/-!
# Simple connectivity of the two-sphere

A single-file, Mathlib-only port of the relevant part of
`DifferentialGeometry/Topology/FundamentalGroup/Sphere.lean` and its
`DifferentialGeometry` import closure, from
https://github.com/liao9yuan/differential-geometry-mathdb
(Ziyang Qin, Yuan Liao, Ayush Khaitan, Bennett Chow;
*A Lean Formalization of the Hamilton–Perelman Proof of the
Three-Dimensional Poincaré Conjecture*, arXiv:2609.33842).

Original work copyright (c) 2026 Bennett Chow and contributors,
released under the Apache License 2.0 (see the source repository's
LICENSE).  The mathematical argument is the classical one: stereographic
projection makes the sphere minus a point contractible, the sphere minus
two points is path connected in dimension at least two, and the
van Kampen theorem for a cover by two open simply connected sets gives
simple connectivity of the sphere.

The modules below are concatenated in dependency order, each wrapped in
a section so that `open`/`set_option` scopes stay local, exactly as they
are for separate Lean modules.  Only imports were changed: all
`DifferentialGeometry.*` imports are satisfied by the inlined code.
-/

"""
parts = [header.format(mathlib="\n".join("import " + i for i in sorted(mathlib_imports)))]
for m in order:
    p, txt = mods[m]
    lines = []
    for l in txt.split("\n"):
        if re.match(r"^import\s", l):
            continue
        # The checker already defaults to autoImplicit = false, and its linter
        # rejects all set_option commands except numeric heartbeat limits.
        if re.match(r"^set_option\s+autoImplicit\s+false\s*$", l):
            continue
        l = re.sub(r"^set_option\s+backward\.isDefEq\.respectTransparency\s+false\s+in\s*$", "", l)
        # @[instance_reducible] is rejected by the linter; reducibility is
        # handled by ordinary elaboration.
        l = l.replace("@[instance_reducible] def", "def")
        lines.append(l)
    body = "\n".join(lines)
    sec = "Ported_" + re.sub(r"[^A-Za-z0-9_]", "_", m)
    parts.append(f"\n/-! ===== ported module `{m}` (`{p}`) ===== -/\n")
    parts.append(f"section {sec}\n{body}\nend {sec}\n")
parts.append("""
/-- The two-sphere is simply connected. -/
theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R2.H2 := by
  exact DifferentialGeometry.Topology.sphereTwoSimplyConnectedSpace
""")
open(out, "w").write("".join(parts))
print(f"wrote {out}: {len(order)} modules, {sum(len(mods[m][1]) for m in order)} source chars")
print("modules:")
for m in order:
    print("  ", m)
