# Blueprint: how the existing Lean 4 proof of the 3-dimensional Poincaré conjecture is organised

This note connects the mathematics (Perelman's papers and the expositions in `resources/`) to the
Lean development that already formalises it (`liao9yuan/differential-geometry-mathdb` @ `9f65eaf95b`,
release v0.1.3 of `qinz1yang/differential-geometry`), and to the Left-to-Solve reduction tree.
It is meant as the map for a future port into Mathlib (see `PORTING.md` for the size of that job).

Sources: `resources/formalization/qin_liao_khaitan_chow_lean_formalization.*` (arXiv:2609.33842),
`resources/formalization/differential_geometry_README.md`, `resources/formalization/mathdb_submission.md`,
`resources/formalization/dg_Poincare.lean`.

## 1. The three endpoints

| theorem | Lean endpoint | module area | closure |
|---|---|---|---|
| Moise: every closed topological 3-manifold is smoothable | `PiecewiseLinear.exists_isManifold_three` | `DifferentialGeometry/Topology/PiecewiseLinear/` | 3 507 modules / 720 934 lines |
| Smooth Poincaré (Hamilton–Perelman) | `PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds` | `DifferentialGeometry/Geometry/Flow/RicciFlow/`, `DifferentialGeometry/Analysis/` | 11 348 modules / 3 521 557 lines |
| Topological Poincaré | `Topology.poincare_conjecture` | `DifferentialGeometry/Topology/ThreeManifold/Poincare.lean` (23 lines) | 14 196 modules / 4 020 820 lines |

```lean
theorem DifferentialGeometry.Topology.poincare_conjecture
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
```

The MathDB adapter `Submission.lean` turns this into `ConjectureFor 3` (the Left-to-Solve target):

1. `Topology.compactSpace_of_homotopyEquiv_sphere` — a manifold homotopy equivalent to a sphere is
   compact (already formalised on the desk as step `R3.H1`);
2. `Topology.Sphere.SphereSimplyConnected` — `S³` is simply connected (desk step `R1.H4.R1.H1`);
3. `h.simplyConnectedSpace` — homotopy equivalence preserves simple connectedness;
4. `Topology.poincare_conjecture`.

Axioms of all four endpoints: `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`).

## 2. The mathematical route and where it lives in Lean

| step | mathematics | Lean area |
|---|---|---|
| 1 | Moise: triangulation of a 3-manifold, then smoothing of the PL structure | `Topology/PiecewiseLinear/` (`Moise352Producer` and friends), planar/PL input from `External/ClassificationOfSurfaces`, `External/Schoenflies` |
| 2 | Short-time existence of Ricci flow by DeTurck's method | `Analysis/Spectral/Intrinsic/DeTurck/`, `Geometry/Flow/RicciFlow/ShortTime/` |
| 3 | Hamilton–Ivey pinching | `Geometry/Flow/RicciFlow/Pinching/` (HamiltonIvey), `Analysis/…` |
| 4 | Perelman non-collapsing (`W`, `F`, `L`-functionals, reduced volume) | `Geometry/Flow/RicciFlow/Entropy/`, `…/ReducedVolume/`, `Analysis/Heat/` |
| 5 | Pointed compactness of ancient `κ`-solutions, canonical neighbourhood theorem | `Geometry/Flow/RicciFlow/Ancient/`, `…/CanonicalNeighborhood/`, `Analysis/Sobolev/` |
| 6 | Surgery: neck detection, cuts, caps, restart, volume cost per cut | `Geometry/Flow/RicciFlow/Surgery/` (≈ 3.4 M lines of closure) |
| 7 | Extinction: least-area width on the space of contractible loops, Poincaré duality, Hurewicz, `positiveFreeContractibleClass`, `exists_poincare_controlled_extinction` | `Topology/Homology/`, `Topology/Morse/`, `Geometry/Flow/RicciFlow/Surgery/Topology/` |
| 8 | Assembly: simply connected closed smooth 3-manifold ≅ `S³` | `Geometry/Flow/RicciFlow/Surgery/Skeleton/PoincareEndgame.lean` |

Vendored material (with provenance preserved in the repository): DeGiorgi elliptic regularity
(Armstrong–Kempe), Jordan–Schönflies (Begué), planar topology and triangulations (SF LEAN
Classification of Compact Surfaces), Sard / Morse genericity / immersion charts (Tau Ceti),
Riemann mapping (Kudryashov, Mathlib PR #33505), a derivative-homotopy construction
(`plby/HopfProblem`).

## 3. Relation to the Left-to-Solve reduction tree

| desk step | statement | status |
|---|---|---|
| `R3.H1` | manifold homotopy equivalent to `S³` is compact | proved (merged) |
| `R1.H4.R1.H1` | `S³` is simply connected | proved (merged) |
| `R2.H2.R1.H1` | existence of finite universal covers | proved (merged) |
| `R1.H3` and children | Moise smoothing (`∃ atlas … IsManifold (𝓡 3) ∞ M`) | open — pillar 1 |
| `R1.H4` and children | smooth Poincaré | open — pillar 2 |
| `R3.H2` | closed simply connected topological 3-manifold ≅ `S³` | open — the combination |

So the desk has formalised every step that Mathlib can currently reach, and the two remaining
branches are exactly the two pillars of the existing 4.0 M-line library.

## 4. Using the RAG

```bash
python3 rag/query.py "canonical neighbourhood theorem surgery" -k 5
python3 rag/query.py "Moise triangulation smoothing" --file resources/papers/perelman2_ricci_flow_surgery.ar5iv.txt --context 2
python3 rag/query.py "least area width extinction" --ask      # grounded answer through a free model
```

The index (`rag/index.json`, 4 172 chunks, 38 files) covers Perelman's three papers and the ICM
abstract, Kleiner–Lott, Morgan–Tian, Cao–Zhu, Bessières, Anderson, Leeb, the Clay problem
description, the formalization paper and adapter, and the auto-captions of eleven lectures.
