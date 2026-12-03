#!/usr/bin/env python3
"""Build a stub-endpoint copy of a policy-gated adapter, for local verification.

Usage: python3 tools/make_stub.py <adapter.lean> <out.lean>

The copy imports only `Mathlib`, carries verbatim copies of the upstream definitions it needs, and
replaces every external declaration by a `sorry`-ed stand-in with the same signature.  Everything
else (the whole adapter body and its final theorem) is unchanged, so compiling the copy checks the
adapter modulo the external library.  The stand-ins are inserted right after the adapter's own
top-level `open` line, so they are elaborated under exactly the scopes the adapter sets up.
(`open scoped ContDiff` is added inside the stand-in namespaces only, because the copied
`SmoothConjectureFor` and two stand-ins spell `∞`; the real adapter takes those from the imports.)

`SmoothConjectureFor` is copied universe-polymorphically (`M : Type u`), as upstream: a copy with
`M : Type` would accept a proof that does not generalise, and the real checker would reject it.
"""
import re
import sys

adapter, out = sys.argv[1], sys.argv[2]

UPSTREAM = '''
/-- Verbatim copy of the upstream definition (FormalConjectures/Millennium/Poincare.lean). -/
def ConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- Verbatim copy of the upstream definition (FormalConjectures/Millennium/Poincare.lean), including
its universe polymorphism. -/
def SmoothConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M], M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
'''

# Stand-ins for the two auxiliary library lemmas used by the short-form adapters.
LIB_AUX = '''
namespace DifferentialGeometry.Topology

universe u

/-- Stand-in for `DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere`
(DifferentialGeometry/Topology/Homology/Spheres/HomotopySphereCompactness.lean). -/
theorem compactSpace_of_homotopyEquiv_sphere {n : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : CompactSpace M := by
  sorry

/-- Stand-in for `DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le`
(DifferentialGeometry/Topology/Sphere/SphereSimplyConnected.lean). -/
theorem simplyConnectedSpace_sphere_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := by
  sorry
'''

POINCARE_END = '''
/-- Stand-in for `DifferentialGeometry.Topology.poincare_conjecture` (arXiv:2609.33842). -/
theorem poincare_conjecture (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  sorry

end DifferentialGeometry.Topology
'''

SMOOTH_END = '''
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open scoped ContDiff
universe u

/-- Stand-in for `DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds`
(arXiv:2609.33842). -/
theorem smoothPoincareConjecture_holds
    (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M] :
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  sorry

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
'''

MOISE = '''
namespace DifferentialGeometry.Topology.PiecewiseLinear

open scoped ContDiff
universe u

/-- Stand-in for `DifferentialGeometry.Topology.PiecewiseLinear.exists_isManifold_three`
(arXiv:2609.33842). -/
theorem exists_isManifold_three {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M,
      letI := C
      IsManifold (𝓡 3) ∞ M := by
  sorry

end DifferentialGeometry.Topology.PiecewiseLinear
'''

def in_pc(decl):
    """Wrap a stand-in declaration in namespace PoincareConjecture."""
    return "namespace PoincareConjecture\n" + decl.rstrip("\n") + "\nend PoincareConjecture"


# key -> (target type of OMA.solution, stand-in blocks, replacements in the final proof)
CONFIG = {
    "PoincareConjecture.poincare_conjecture.lean": (
        "PoincareConjecture.ConjectureFor 3",
        in_pc('''
/-- Stand-in for `DifferentialGeometry.Topology.poincare_conjecture` (arXiv:2609.33842). -/
theorem poincare_conjecture_stub (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  sorry
'''),
        [("exact DifferentialGeometry.Topology.poincare_conjecture M",
          "exact PoincareConjecture.poincare_conjecture_stub M")],
    ),
    "PoincareConjecture.poincare_conjecture.frenzymath.lean": (
        "PoincareConjecture.ConjectureFor 3",
        in_pc('''
/-- Stand-in for `PoincareConjecture.topologicalPoincareSkeleton` (arXiv:2610.08329), with the
signature of `PoincareConjecture/Statement.lean`'s `TopologicalPoincare`. -/
theorem topologicalPoincareSkeleton_stub (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [CompactSpace M] [SimplyConnectedSpace M] :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  sorry
'''),
        [("exact PoincareConjecture.topologicalPoincareSkeleton M",
          "exact PoincareConjecture.topologicalPoincareSkeleton_stub M")],
    ),
    "PoincareConjecture.poincare_conjecture.variants.smooth_implication.lean": (
        "PoincareConjecture.SmoothConjectureFor 3 → PoincareConjecture.ConjectureFor 3",
        MOISE, [],
    ),
    "minimal/PoincareConjecture.poincare_conjecture.lean": (
        "PoincareConjecture.ConjectureFor 3", LIB_AUX + POINCARE_END, [],
    ),
    "minimal/PoincareConjecture.poincare_conjecture.variants.smooth_for_three.lean": (
        "PoincareConjecture.SmoothConjectureFor 3",
        LIB_AUX + "\nend DifferentialGeometry.Topology\n" + SMOOTH_END, [],
    ),
    "minimal/PoincareConjecture.poincare_conjecture.variants.smooth_implication.lean": (
        "PoincareConjecture.SmoothConjectureFor 3 → PoincareConjecture.ConjectureFor 3",
        LIB_AUX + "\nend DifferentialGeometry.Topology\n" + MOISE, [],
    ),
}

name = adapter.split("/")[-1]
key = ("minimal/" + name) if "/minimal/" in adapter else name
target_type, stub_decl, repls = CONFIG[key]
lines = open(adapter, encoding="utf-8").read().split("\n")
idx = [i for i, l in enumerate(lines) if l.startswith("import ")]
head = "\n".join(lines[: idx[0]]).rstrip()
body = lines[idx[-1] + 1 :]

# insert the stand-ins right after the adapter's own top-level `open` line
pos = next((i for i, l in enumerate(body) if l.startswith("open ")), -1)
insert_at = pos + 1 if pos >= 0 else 0
stub = ("namespace PoincareConjecture\nopen scoped ContDiff\nuniverse u\n" + UPSTREAM
        + "\nend PoincareConjecture\n" + stub_decl.rstrip("\n")).split("\n")
body = body[:insert_at] + [""] + stub + [""] + body[insert_at:]
body = "\n".join(body)

m = re.search(r"^theorem OMA\.solution : type_of% @(\S+) := by$", body, re.M)
assert m, "final theorem header not found"
body = body.replace(m.group(0), f"theorem OMA.solution : {target_type} := by")
for a, b in repls:
    assert a in body, a
    body = body.replace(a, b)

open(out, "w", encoding="utf-8").write(
    head
    + "\n\n/- STUB COPY for local verification: every external declaration is a `sorry`-ed stand-in. -/\n"
    + "import Mathlib\n"
    + body
)
print(f"wrote {out}: target `{target_type}`")
