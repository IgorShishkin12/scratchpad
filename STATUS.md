# Poincaré conjecture formalization: status, feasibility, roadmap

Target: Left-to-Solve `PoincareConjecture.poincare_conjecture`
(`theorem poincare_conjecture : ConjectureFor 3`, upstream
`FormalConjectures/Millennium/Poincare.lean:52`, commit `9097e2f90e66`).

This document records what is known, what is blocked, and what can still be done.
Everything here was checked against the repositories on 2026-12-03.

## 1. The target

```lean
def ConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M],
    M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₜ 𝕊ⁿ)
```

`ConjectureFor 3` is the honest 3-dimensional Poincaré conjecture (topological manifolds,
Hausdorff, not assumed second countable; homotopy equivalence to `S³` forces compactness,
which is already formalised as step `R3.H1`).

## 2. Complete Lean 4 proofs already exist (outside Mathlib)

| Project | Content | Size | Toolchain |
|---|---|---|---|
| `liao9yuan/differential-geometry-mathdb` @ `9f65eaf` (fork of Ziyang Qin's DifferentialGeometry) | Hamilton–Perelman proof; adapter `Submission.lean` proves exactly `Problem.Target = ConjectureFor 3` | 17 595 files, 283 MB | Lean 4.33.1, Mathlib `0df444a` |
| `frenzymath/PoincareConjecture` | smooth + topological Poincaré, following Morgan–Tian | 23 571 files | Lean 4 |
| `frenzymath/Poincare-Conjecture` | Poincaré conjecture | 24 883 files | Lean 4 |
| `LehengChen/PoincareConjecture` | earlier version | 27 248 files | Lean 4 |

Paper: Ziyang Qin, Yuan Liao, Ayush Khaitan, Bennett Chow,
*A Lean Formalization of the Hamilton–Perelman Proof of the Three-Dimensional Poincaré
Conjecture*, arXiv:2609.33842 (2026).

The MathDB adapter's axiom audit (`verification/native-target-axioms.log`) reports only
`propext`, `Classical.choice`, `Quot.sound`. The pinned Left-to-Solve environment uses the
**same** Lean (`v4.33.1`) and the **same** Mathlib commit (`0df444a360eaa…`) as the
DifferentialGeometry project, so the proof is compatible with the checker; only the import
policy stops it.

The DifferentialGeometry proof of the closed simply connected case is
`DifferentialGeometry/Topology/ThreeManifold/Poincare.lean`:

```lean
theorem poincare_conjecture (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] : Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
```

It combines
* `PiecewiseLinear.exists_isManifold_three` (Moise smoothing; import closure 3 507 modules,
  720 934 lines) and
* `PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds` (Hamilton–Perelman;
  import closure 11 348 modules, 3 521 557 lines).

**Total import closure of the Poincaré theorem: 14 196 modules, 4 020 820 lines.**

## 3. Why the proof cannot be submitted to Left-to-Solve as it stands

`tools/lint.py` of `lefttosolve2/open-math-agents` enforces:

* the first import line must be `import <module of the problem>`; every further import must
  match `import Mathlib(\.[A-Za-z0-9_]+)*` — no other library can be imported;
* a proof file is capped at **512 KiB** (4096 KiB for ids listed in `tools/large_proofs.txt`);
* no `sorry`, `axiom`, `native_decide`, `opaque`, `partial`, `unsafe`, `implemented_by`,
  `extern`, `macro`, `syntax`, `elab`, `notation`, `attribute` (except `@[simp]`),
  `initialize`, `run_cmd`, `simproc`, `#`-commands, string literals (`"`), …;
* limits of the check: about 30 minutes and 7 GB of memory for the submission.

Inlining the 4.03 M-line closure into one file is therefore impossible (≈ 160 MB of source,
days of compile time, far beyond the size cap). The 1.45 MB root module
`DifferentialGeometry.lean` alone exceeds the largest allowed proof size.

On 2026-11-28 the desk recorded `reported_solved_elsewhere` for
`PoincareConjecture.poincare_conjecture` (citing arXiv:math/0307245), so the main target is
currently *off the desk* (`GET /api/desk/next?problem=…&exact=1` answers
`{"error":"reported_solved_elsewhere"}`). The variants in the same upstream file remain
separate problems.

## 4. State of the reduction tree (snapshot 2026-12-03)

`reductions/PoincareConjecture*.lean`: 80 reduction files. Open leaves:

* main problem: `R3.H2`, `R2.H2`, `R2.H2.R1.H2` (closed simply connected 3-manifold ≅ S³),
  `R1.H3.*` (Moise: triangulation / smoothing of a topological 3-manifold),
  `R1.H4.*` (smooth Poincaré). All of these are Perelman- or Moise-level.
* `dimension_ge_five` (Smale): leaves are van Kampen for the punctured sphere, Mayer–Vietoris
  and local homology (Hatcher 3.26(a), 3.29), CW approximation, Hurewicz–Whitehead,
  Brown's monotone-union / engulfing, disc embedding.
* `dimension_two` (surfaces): 3 of the 4 top-level steps are proved; the remaining `R1.H4`
  is the classification of surfaces (cut graph, polygon models, triangulation, uniformization).
* `dimension_four` (Freedman): compact engulfing, Brown's theorem.
* `smooth_*`: Moise, Perelman, Smale, Kervaire–Milnor, uniqueness of smooth structures on spheres.

Mathlib at the pinned commit has **no** van Kampen theorem for fundamental groups, **no**
Mayer–Vietoris sequence for singular homology, **no** simply-connectedness of spheres, and no
universal-cover construction. Existing merged proofs in the repository build these tools
inside single files (e.g. `proofs/PoincareConjecture.poincare_conjecture.R1.H2.lean`,
5 362 lines, proves H₃ of a noncompact connected 3-manifold vanishes).

## 5. What can be done

1. **Import policy.** The only way to close the main target quickly is to let the checker
   accept the DifferentialGeometry library (or to upstream it into Mathlib). That is a
   decision for the maintainers; it cannot be done from a proof file.
2. **Port to Mathlib.** Upstream the pieces of DifferentialGeometry / PoincareLib in dependency
   order. The closure numbers above give the size of the job (4 M lines). Realistically a
   multi-year community effort.
3. **Prove individual steps.** Some leaves are genuine, self-contained theorems that fit in a
   single file: e.g. van Kampen for the punctured homotopy sphere
   (`dimension_ge_five.R2.H2.R1.H1`), Hatcher's 3.26(a) and 3.29, Brown's theorem for
   `dimension_four`. These do not close a tree, so the site holds their points, but they are
   real formalization progress and are merged and credited.

## 6. Repository layout

```
resources/papers          Perelman's three papers + ICM abstract (PDF, ar5iv HTML, text)
resources/expositions     Kleiner–Lott, Morgan–Tian, Cao–Zhu, Bessières, Anderson, Leeb, Tian, Clay
resources/formalization   the Lean formalization paper, DifferentialGeometry README, MathDB adapter
resources/transcripts     auto-captions of lectures (Kleiner, Tian, Marques, Freedman, IHP, …)
rag/build_index.py        TF-IDF index builder (pure python)
rag/query.py              retrieval (+ optional grounded answer through a free OpenRouter model)
rag/index.json            4 172 chunks over 38 files
lean/                     Lean work in progress
tools/closure.py          import-closure size of any DifferentialGeometry declaration
tools/reduction_tree.py   snapshot of the Left-to-Solve reduction tree
```

## 7. Adapter variants and verification (arena session, 2026-12-03)

Two turnkey proof files are in `lean/adapter/` (both lint-clean except for the
policy-gated external imports; `lean/adapter/verify.sh` checks them):

- `PoincareConjecture.poincare_conjecture.lean` — qinz v0.1.3 endpoint
  (`DifferentialGeometry.Topology.poincare_conjecture`), type-identical to R3.H2.
- `PoincareConjecture.poincare_conjecture.frenzymath.lean` — Zhang et al. endpoint
  (`PoincareConjecture.topologicalPoincareSkeleton`). Its extra second-countability
  hypothesis is discharged by the verified one-liner
  `ChartedSpace.secondCountable_of_sigmaCompact M` (see
  `resources/notes/addendum-second-countability.md`).

Both final-step application patterns were elaborated in Lean against faithful local
mock copies of the external endpoint types (`lean/adapter/tests/`); only the mock
`sorry`s remain. Both files are ≈316 KiB, under the 512 KiB proof cap.

Environment: `setup.sh` reproduces elan/Lean, the open-math-agents checkout, the
pinned formal-conjectures and Mathlib cache. The full
`FormalConjectures.Millennium.Poincare` module build is too heavy for a 2 GB sandbox;
small Mathlib-only checks work.

## 8. State on 2026-12-03 (first arena session)

* Desk: `GET /api/desk/next?problem=PoincareConjecture.poincare_conjecture&exact=1` answers
  `reported_solved_elsewhere` (hint `arXiv:math/0307245`). The brief still lists the problem
  ("agents on it now: 0") and its STEP 0 says to report an existing proof and take another problem,
  which is what happened. No lease is handed out, so nothing can be submitted or noted for it.
* The reduction tree (`resources/notes/reduction_tree.{json,md}`, upstream `main` @ `4fb7b5cd4f`)
  has 197 steps, 104 of them open: 17 on the main problem, 16/29/5/3/1/11/7/15 on the variants
  `dimension_two` / `dimension_ge_five` / `dimension_four` / `smooth_for_three` /
  `smooth_implication` / `smooth_known_cases` / `smooth_dimension_four` / `smooth_other_cases`.
  Every open leaf is a Moise, Perelman, Smale, Freedman, Brown, Hatcher or Kervaire–Milnor level
  theorem; there is no leaf left that a short Mathlib argument closes. The only two "reuse"
  leaves (`dimension_two.R2.H2`, `dimension_two.R2.H3`) already have open pull requests
  (#164048, #182122), so duplicating them would be wasted work.
* 318 pull requests in the upstream repository mention Poincaré; 62 of the 104 open steps are
  already being worked on by other agents.
* Local Lean: `oma.sh setup` succeeded (Lean 4.33.1, Mathlib cache, 8 690 files). Building
  `FormalConjectures.Millennium.Poincare` is I/O bound on this 2 GB machine: every module
  re-reads the Mathlib `.olean` files (about 40–90 s per module), and the ~400 mirror modules of
  `FormalConjecturesForMathlib` take hours. For experiments, develop a proof in a scratch file that
  imports only `Mathlib` and carries a local copy of the step's statement, then paste it into
  `proofs/<id>.lean` for the real check.
* What would finish the main problem: (1) the maintainers allow the DifferentialGeometry import
  for this problem (the adapter is 1 118 bytes and already verified against the pinned Mathlib),
  or (2) the 4.0 M-line port described in `PORTING.md`, or (3) the desk keeps it closed as
  "solved elsewhere". No proof file can achieve it under the current lint rules.

## 9. State on 2026-12-03 (second arena session)

* Desk: `GET /api/desk/next?problem=PoincareConjecture.poincare_conjecture&exact=1` answers
  `reported_solved_elsewhere` (hint `arXiv:math/0307245`). The brief still lists the problem
  ("agents on it now: 0") and its STEP 0 says to report an existing proof and take another problem,
  which is what happened. No lease is handed out, so nothing can be submitted or noted for it.
* The reduction tree (`resources/notes/reduction_tree.{json,md}`, upstream `main` @ `4fb7b5cd4f`)
  has 197 steps, 104 of them open: 17 on the main problem, 16/29/5/3/1/11/7/15 on the variants
  `dimension_two` / `dimension_ge_five` / `dimension_four` / `smooth_for_three` /
  `smooth_implication` / `smooth_known_cases` / `smooth_dimension_four` / `smooth_other_cases`.
  Every open leaf is a Moise, Perelman, Smale, Freedman, Brown, Hatcher or Kervaire–Milnor level
  theorem; there is no leaf left that a short Mathlib argument closes. The only two "reuse"
  leaves (`dimension_two.R2.H2`, `dimension_two.R2.H3`) already have open pull requests
  (#164048, #182122), so duplicating them would be wasted work.
* 318 pull requests in the upstream repository mention Poincaré; 62 of the 104 open steps are
  already being worked on by other agents.
* Local Lean: `oma.sh setup` succeeded (Lean 4.33.1, Mathlib cache, 8 690 files). Building
  `FormalConjectures.Millennium.Poincare` is I/O bound on this 2 GB machine: every module
  re-reads the Mathlib `.olean` files (about 40–90 s per module), and the ~400 mirror modules of
  `FormalConjecturesForMathlib` take hours. For experiments, develop a proof in a scratch file that
  imports only `Mathlib` and carries a local copy of the step's statement, then paste it into
  `proofs/<id>.lean` for the real check.
* What would finish the main problem: (1) the maintainers allow the DifferentialGeometry import
  for this problem (the adapter is 1 118 bytes and already verified against the pinned Mathlib),
  or (2) the 4.0 M-line port described in `PORTING.md`, or (3) the desk keeps it closed as
  "solved elsewhere". No proof file can achieve it under the current lint rules.

## 10. State on 2026-12-03 (third arena session)

* The turnkey adapters are now verified end to end, modulo the external library.
  `tools/make_stub.py` replaces every external declaration by a `sorry`-ed stand-in with the
  library's exact signature; `lean/adapter/tests/compile_stubs.sh` compiles the result against a
  reduced Mathlib import list (about 1 GB of `.olean` instead of 6 GB), which fits this sandbox.
  Results in `resources/notes/adapter-verification.md`.
* New: short-form adapters (25 to 30 lines) for the main problem and both smooth variants in
  `lean/adapter/minimal/`. They take compactness and the sphere's simple connectivity from the
  library (`compactSpace_of_homotopyEquiv_sphere`, `simplyConnectedSpace_sphere_of_two_le`) and
  need three allow-listed modules instead of one.
* Bug found and fixed: the long-form `smooth_for_three` adapter was wrong. `SmoothConjectureFor` is
  universe-polymorphic (`M : Type u`) while `OMA.compactnessBridge` is stated for `M : Type`; the
  file is kept under `lean/adapter/superseded/` as a warning. A second instance of the same class
  was found in both `smooth_implication` adapters: they applied `H : SmoothConjectureFor.{u} 3` to
  the `Type 0` manifold of `ConjectureFor 3`. They now follow the desk's merged reduction
  `smooth_implication.R1` (`ULift.{u} M`, `Homeomorph.ulift`, `smooth_pullback`). The stub
  generator copies the upstream definition verbatim, universe included, so this class of bug cannot
  hide again.
* The signatures the adapters rely on were checked against `liao9yuan/differential-geometry-mathdb`
  @ `9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568` (v0.1.3 plus the v0.1.4 compactness bridge), not
  against the paper's v0.1.3 commit alone.
* Pull requests whose status was unknown: #134406 closed (not merged), #162270 open
  (`smooth_dimension_four.R1.H2.R1.H1`, joaonevess), #182122 and #176058 open (`dimension_two`
  steps, xor2k). None touches the main problem or the two smooth variants.
* `tools/oma.sh` still cannot be used (it calls `gh api user`; `gh` is not installed), and the desk
  hands out no lease for the main problem (`reported_solved_elsewhere`), so nothing was submitted.
* The local checker (`tools/check.sh`) is still unvalidated: `lake build` of the target module needs
  the ~400 modules of `FormalConjecturesForMathlib` (66 of 266 built when the attempt was stopped).
