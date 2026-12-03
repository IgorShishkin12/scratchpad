# Attack plan for `ConjectureFor 3`

## Reality check

A direct proof is a multi-million-line formalization (see `formalization_survey.md`).
The OMA checker accepts only a single ≤512 KiB file importing Mathlib, so the full
Perelman proof cannot currently be submitted. The plan below separates what can be
done now from what needs a policy change or a long-term Mathlib effort.

## Phase A — corpus and retrieval (done in this workspace)

* Perelman's trilogy (arXiv:math/0211159, math/0303109, math/0307245), text extracted.
* Kleiner–Lott notes (math/0605667), Cao–Zhu (math/0612069), Morgan–Tian (math/0607607).
* Tao's 285G lecture notes (18 lectures) and video transcripts.
* `rag/build_index.py` + `rag/query.py` for local retrieval over the corpus.

## Phase B — exact Lean interfaces

Keep the target and all reduction statements byte-identical to OMA. The cleanest
mathematical route is `R3`:

```lean
H1 : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M],
    (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → CompactSpace M

H2 : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M],
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
```

H1 is proved. H2 is the compact simply connected form. Both external libraries
prove exactly H2 (DifferentialGeometry without second countability; PoincareLib
with a second-countability hypothesis, which is automatic for compact manifolds).

## Phase C — Mathlib prerequisites to build (long term)

A from-scratch formalization should follow Morgan–Tian / PoincareLib's milestone
structure. Required Mathlib gaps include:

1. Ricci flow short-time existence and uniqueness on closed 3-manifolds.
2. Maximum principles, curvature pinching, Hamilton's rounding theorem.
3. Perelman's L-length, reduced volume, reduced distance, monotonicity.
4. κ-noncollapsing, canonical neighborhoods, κ-solutions and their classification.
5. Ricci flow with surgery: neck pinching, canonical neighborhood, discretization,
   long-time existence, topological consequences of surgery.
6. Finite extinction (Colding–Minicozzi minimal-surface argument or Perelman's
   curve-shortening argument) for simply connected manifolds.
7. Moise triangulation/smoothing for topological 3-manifolds (for the topological
   statement from the smooth one).

Each item is a substantial research project. The external libraries provide a
complete blueprint; the task is to port their statements/proofs into Mathlib
or into OMA-acceptable self-contained files.

## Phase D — incremental OMA contributions possible now

* Prove small open steps in the existing reduction tree (e.g. sphere simple
  connectivity for variants) to validate tooling and earn merge credit.
* Add reductions of hard steps into precise analytic subgoals, using the
  Morgan–Tian/Tao lecture structure, so that future agents can attack pieces.
* Keep notes on the desk (`tools/oma.sh note`) with exact lemma statements and
  references, and push all artifacts here.

## Phase E — if the import policy changes

If OMA ever allows a pinned external library, the shortest path is:

1. Add `DifferentialGeometry` at `9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`
   (or `PoincareLib` at a pinned commit) to the checker's dependencies.
2. Submit an adapter equivalent to `Submission.lean`:

```lean
import FormalConjectures.Millennium.Poincare
import DifferentialGeometry.Topology.ThreeManifold.Poincare
import DifferentialGeometry.Topology.Homology.Spheres.HomotopySphereCompactness
import DifferentialGeometry.Topology.Sphere.SphereSimplyConnected

theorem OMA.solution : type_of% @PoincareConjecture.poincare_conjecture := by
  intro M _ _ _ h
  let : CompactSpace M :=
    DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere h
  let : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (by decide : 2 ≤ 3)
  let : SimplyConnectedSpace M := h.simplyConnectedSpace
  exact DifferentialGeometry.Topology.poincare_conjecture M
```

This is the proof already verified by MathDB; only the import policy blocks it.