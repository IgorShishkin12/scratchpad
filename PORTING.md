# Porting the existing Lean 4 proof of the Poincaré conjecture into Mathlib

Source: `liao9yuan/differential-geometry-mathdb` @ `9f65eaf95b` (Ziyang Qin's DifferentialGeometry v0.1.3),
Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` — the same toolchain and Mathlib commit
that the Left-to-Solve checker pins, so the proof itself is compatible; only the import policy differs.

All numbers below are computed from the import graph of the repository (`tools/closure.py`,
`resources/notes/porting_stats.json`).

## 1. Size of the job

| quantity | value |
|---|---|
| modules in the import closure of `DifferentialGeometry.Topology.ThreeManifold.Poincare` | 14,196 |
| lines of Lean in that closure | 4,020,820 |
| of which `DifferentialGeometry.Geometry.*` (Ricci flow, surgery, pinching) | 1,847,732 |
| of which `DifferentialGeometry.Analysis.*` (PDE, heat flow, spectral estimates) | 1,087,999 |
| of which `DifferentialGeometry.Topology.*` (PL topology, Moise, Morse, 3-manifolds) | 888,734 |
| of which `DifferentialGeometry.External.*` (vendored: classification of surfaces, …) | 156,329 |
| longest dependency chain | 352 layers |
| modules that import only Mathlib (layer 0) | 957 modules, 109,989 lines |

The two mathematical pillars and their closures:

| module | modules | lines | own lines |
|---|---|---|---|
| `DifferentialGeometry.Topology.PiecewiseLinear.Moise352Producer` | 3,507 | 720,934 | 41 |
| `DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Skeleton.PoincareEndgame` | 11,348 | 3,521,557 | 114 |
| `DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonTriangulation` | 40 | 21,374 | 511 |
| `DifferentialGeometry.External.ClassificationOfSurfaces.TriangleMeshCrosscut` | 83 | 47,469 | 203 |
| `DifferentialGeometry.External.ClassificationOfSurfaces.TriangleMeshGeometricFree` | 87 | 51,328 | 877 |
| `DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonDeletion` | 97 | 68,755 | 687 |

## 2. Why a single-file proof is impossible

A Left-to-Solve proof file may import only the problem module and `Mathlib.*`, and is capped at
512 KiB (4096 KiB for ids listed in `tools/large_proofs.txt`). The closure above is about 160 MB of
source. Inlining it into one file would exceed the size cap by two orders of magnitude and the
checker's 30-minute build limit by far more. The proof therefore cannot be submitted unless the
library itself is admitted (import allow-list) or upstreamed into Mathlib.

## 3. A bottom-up port order

The dependency graph is a DAG of depth 352. Layer 0 (957 modules, 110 k lines) already depends on
Mathlib only and can in principle be upstreamed as it stands; every other layer needs the layers
below it. The first 12 layers:

| layer | modules | lines |
|---|---|---|
| 0 | 957 | 109,989 |
| 1 | 518 | 89,430 |
| 2 | 356 | 86,654 |
| 3 | 291 | 71,216 |
| 4 | 233 | 50,424 |
| 5 | 198 | 51,002 |
| 6 | 167 | 43,797 |
| 7 | 120 | 29,619 |
| 8 | 106 | 25,436 |
| 9 | 107 | 29,311 |
| 10 | 100 | 27,787 |
| 11 | 90 | 21,706 |

Largest layer-0 modules (candidates for a first upstreaming batch):

- `DifferentialGeometry.Analysis.Schauder.Holder.Basic` (1,267 lines)
- `DifferentialGeometry.Bundle.PartialMfderiv.Basic` (1,161 lines)
- `DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.Lp` (817 lines)
- `DifferentialGeometry.External.ClassificationOfSurfaces.Topology.InvarianceOfDomain` (813 lines)
- `DifferentialGeometry.Analysis.Parabolic.Energy.TimeCutoff` (749 lines)
- `DifferentialGeometry.External.ClassificationOfSurfaces.Moise.GeometricTriangulation` (694 lines)
- `DifferentialGeometry.Bundle.Hom` (687 lines)
- `DifferentialGeometry.Topology.SphereSeparation.SingularSubdivision` (649 lines)
- `DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.NormalForm.Curvature` (634 lines)
- `DifferentialGeometry.Geometry.Curvature.QuadraticContraction` (616 lines)
- `DifferentialGeometry.Analysis.Calculus.Derivative.ParametricIntervalIntegral` (612 lines)
- `DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Pinching` (595 lines)
- `DifferentialGeometry.Analysis.Calculus.Smoothness.AnisotropicJoint` (582 lines)
- `DifferentialGeometry.Bundle.TangentChart` (547 lines)
- `DifferentialGeometry.Analysis.Calculus.TimeJet.SliceSwap` (547 lines)
- `DifferentialGeometry.External.Schoenflies.Graph.Walk` (542 lines)
- `DifferentialGeometry.Analysis.TimeInterval` (542 lines)
- `DifferentialGeometry.Topology.Homology.Reduced` (479 lines)
- `DifferentialGeometry.Analysis.Calculus.IteratedDerivative.DirectionalJets` (477 lines)
- `DifferentialGeometry.Analysis.Spectral.HamiltonGram` (475 lines)
- `DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.KroneckerQuadraticForm` (463 lines)
- `DifferentialGeometry.External.DeGiorgi.LpFunctionToolkit` (444 lines)
- `DifferentialGeometry.Analysis.Calculus.Cutoff.Clamp.Smooth` (428 lines)
- `DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Variational` (418 lines)
- `DifferentialGeometry.Topology.Manifold.Quotient` (417 lines)
- `DifferentialGeometry.Topology.Homotopy.DeformationRetract` (411 lines)
- `DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous` (403 lines)
- `DifferentialGeometry.Geometry.Metric.MetricFiberData.Defs` (403 lines)
- `DifferentialGeometry.Topology.Manifold.NormalOrientation` (399 lines)
- `DifferentialGeometry.Analysis.Integration.DivergenceTheorem.HalfSpace` (397 lines)

## 4. What Mathlib is missing at the pinned commit

- Seifert–van Kampen for fundamental groups (`CategoryTheory/Limits/VanKampen.lean` is the categorical
  colimit statement, not the topological theorem).
- Mayer–Vietoris and the long exact sequence of a pair for singular homology (only the functor and
  basic computations are present).
- `SimplyConnectedSpace` of spheres (proved inside the repository's own proof files instead).
- Covering space theory beyond `AddCircle`, `Basic`, `Quotient` (no universal cover, no lifting).
- Piecewise-linear topology, triangulations, Moise's theorem, Morse theory on manifolds.
- Ricci flow, surgery, Perelman's `W`/`F` functionals and the compactness theorem.

## 5. Realistic assessment

Even the layer-0 slice is 110 k lines of new Mathlib material, and the full closure is 4.0 M lines.
This is a multi-year community port, not something a single agent can deliver. The practical
alternatives are (a) the maintainers allow-list the DifferentialGeometry import for this problem,
(b) the problem stays closed as "solved elsewhere", which is the state the desk currently reports.
