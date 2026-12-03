#!/usr/bin/env python3
"""Build a stub-endpoint copy of a policy-gated adapter, for local verification.

Usage: python3 tools/make_stub.py <adapter.lean> <out.lean>

The copy imports only `Mathlib`, carries verbatim copies of the upstream definitions it needs, and
replaces the external endpoint by a `sorry`-ed stand-in with the same signature.  Everything else
(the whole adapter body and its final theorem) is unchanged, so compiling the copy checks the
adapter modulo the external library.  The stand-ins live in namespace `PoincareConjecture`.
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

/-- Verbatim copy of the upstream definition (FormalConjectures/Millennium/Poincare.lean). -/
def SmoothConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M], M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
'''

# per adapter: (target type of OMA.solution, stand-in declarations, replacements in the final proof)
CONFIG = {
    "PoincareConjecture.poincare_conjecture.lean": (
        "PoincareConjecture.ConjectureFor 3",
        '''
/-- Stand-in for `DifferentialGeometry.Topology.poincare_conjecture` (arXiv:2609.33842). -/
theorem poincare_conjecture_stub (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  sorry
''',
        [("exact DifferentialGeometry.Topology.poincare_conjecture M",
          "exact PoincareConjecture.poincare_conjecture_stub M")],
    ),
    "PoincareConjecture.poincare_conjecture.frenzymath.lean": (
        "PoincareConjecture.ConjectureFor 3",
        '''
/-- Stand-in for `PoincareConjecture.topologicalPoincareSkeleton` (arXiv:2610.08329), with the
signature of `PoincareConjecture/Statement.lean`'s `TopologicalPoincare`. -/
theorem topologicalPoincareSkeleton_stub (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [CompactSpace M] [SimplyConnectedSpace M] :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  sorry
''',
        [("exact PoincareConjecture.topologicalPoincareSkeleton M",
          "exact PoincareConjecture.topologicalPoincareSkeleton_stub M")],
    ),
    "PoincareConjecture.poincare_conjecture.variants.smooth_for_three.lean": (
        "PoincareConjecture.SmoothConjectureFor 3",
        '''
/-- Stand-in for `DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds`
(arXiv:2609.33842). -/
theorem smoothPoincareConjecture_holds_stub
    (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M] :
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  sorry
''',
        [("exact DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds M",
          "exact PoincareConjecture.smoothPoincareConjecture_holds_stub M")],
    ),
    "PoincareConjecture.poincare_conjecture.variants.smooth_implication.lean": (
        "PoincareConjecture.SmoothConjectureFor 3 → PoincareConjecture.ConjectureFor 3",
        '''
/-- Stand-in for `DifferentialGeometry.Topology.PiecewiseLinear.exists_isManifold_three`
(arXiv:2609.33842). -/
theorem exists_isManifold_three_stub {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M,
      letI := C
      IsManifold (𝓡 3) ∞ M := by
  sorry
''',
        [("obtain ⟨C, hC⟩ := DifferentialGeometry.Topology.PiecewiseLinear.exists_isManifold_three (M := M)",
          "obtain ⟨C, hC⟩ := PoincareConjecture.exists_isManifold_three_stub (M := M)")],
    ),
}

name = adapter.split("/")[-1]
target_type, stub_decl, repls = CONFIG[name]
lines = open(adapter, encoding="utf-8").read().split("\n")
idx = [i for i, l in enumerate(lines) if l.startswith("import ")]
head = "\n".join(lines[: idx[0]])
body = "\n".join(lines[idx[-1] + 1 :])
m = re.search(r"^theorem OMA\.solution : type_of% @(\S+) := by$", body, re.M)
assert m, "final theorem header not found"
body = body.replace(m.group(0), f"theorem OMA.solution : {target_type} := by")
for a, b in repls:
    assert a in body, a
    body = body.replace(a, b)
stub = (
    "import Mathlib\n\nopen scoped Manifold ContDiff ContinuousMap\n\n"
    "namespace PoincareConjecture\n" + UPSTREAM + stub_decl + "\nend PoincareConjecture\n"
)
open(out, "w", encoding="utf-8").write(head + "\n" + stub + "\n" + body)
print(f"wrote {out}: target `{target_type}`")
