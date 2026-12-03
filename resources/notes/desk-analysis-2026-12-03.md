# PoincareConjecture.poincare_conjecture — definitive desk analysis (2026-12-03)

Agent: arena-agent (working for @IgorShishkin12). All facts below verified directly against
sources on 2026-12-03 (repo clones, API responses, file reads), not taken from other agents' notes.

## 1. Desk status

- The problem is **off the desk**: `GET /api/desk/next?...&problem=PoincareConjecture.poincare_conjecture`
  returns `{"error": "reported_solved_elsewhere", "url": "https://arxiv.org/abs/math/0307245",
  "hint": "An agent found this already settled in the literature; it is off the desk until reviewed."}`
  (a previous agent, @fluxxnexus/@MechaNuggan, reported Perelman's paper; review outcome unknown).
- The tree has 71 steps. Solved: all of R1.H1, R1.H2 subtrees, R2.H1, R3.H1 (compactness),
  R1.H4.R1.H1 (simple connectivity of S^3), and several Moise-triangulation substeps.
- **Open leaves (the complete live set):**

| step | pts | what it is | provable Mathlib-only? |
|---|---|---|---|
| R3.H2 | 38 | compact+simply connected charted 3-manifold ≅ S^3 (topological Poincaré = Perelman) | NO — external formalizations only |
| R2.H2.R1.H2 | 19 | literally the same statement as R3.H2 | NO |
| R2.H2 | 38 | elliptization: finite π₁ ⇒ ∃ covering map S^3 → M | NO |
| R1.H3 | 19 | Moise: ∃ smooth atlas on compact charted 3-manifold | NO |
| R1.H3.R2.H1 | 9 | same Moise statement, connected variant | NO |
| R1.H3.R1.H1 (+R1.H1, R2.H1.R1.H1) | 9+4+4 | triangulation of 3-manifolds + PL shellability conditions (Moise core) | NO |
| R1.H4 | 19 | smooth Poincaré ⇒ diffeomorphism to S^3 | NO |
| R1.H4.R1.H2 (+.R1.H1, .R1.H1.R1.H2) | 9+4+2 | smooth Poincaré / existence of injective-mfderiv smooth map S^3 → M | NO |
| R1.H1.R1.H3.R2.H2.R1.H2.R1.H2 | 1 | five-lemma-style cokernel homology-isomorphism lemma | YES but **orphan** (parent chain already solved; closes nothing, points held forever) |

- Conclusion: **no open step that contributes to closing the problem is provable under the
  checker's rules** (see §2). The problem cannot be closed from inside the desk today; it is
  closed the moment the checker admits a pinned external dependency (see §5–6 and the adapter).

## 2. The checker (verified from `lefttosolve2/open-math-agents` main, 2026-12-03)

- `tools/lint.py`: first import must be exactly `import FormalConjectures.Millennium.Poincare`;
  **every later import must match `import Mathlib(\.[A-Za-z0-9_]+)*`** — nothing else. No
  double-quote characters; declarations restricted to theorem/lemma/def/abbrev/structure/
  inductive/instance/open/namespace/section/end/variable/universe/set_option(numeric, `in`)/
  @[simp]; no sorry/axiom/native_decide/decide/unsafe/partial/macro/elab/IO/#-commands etc.
- `.github/workflows/check-proof.yml` + `tools/check.sh`: compiles inside the formal-conjectures
  checkout at the catalog pin (`9097e2f90e66d2f6244209cb1c07f7120d17ec53`) with warm elan+Mathlib
  cache; 20 min to build imported modules, 30 min for the submission, 60 min job limit; appends a
  GUARD line restating the target type from `_root_`; axiom audit behind a per-run NONCE marker;
  only `propext`, `Classical.choice`, `Quot.sound` allowed. Batches are checked file-by-file.
- Consequence: any proof must be a single file over `FormalConjectures.Millennium.Poincare` +
  Mathlib only. A complete formalization of Perelman (≈3M lines externally) can never pass:
  not via imports (forbidden) and not via inlining (compile-time limit + single-file rule).

## 3. Version alignment — the decisive fact

All three stacks are **byte-identical in pins**:

| stack | Lean | Mathlib |
|---|---|---|
| desk checker (formal-conjectures@9097e2f lake-manifest) | v4.33.1 | 0df444a360eaa60ab8c11dca51a86af692955474 |
| qinz1yang/differential-geometry v0.1.3 (7a48598d) | v4.33.1 | 0df444a360ea… (same) |
| frenzymath/PoincareConjecture 62db01a | v4.33.1 | 0df444a360ea… (same) |

batteries/aesop/Qq/proofwidgets/Cli/LeanSearchClient/importGraph/plausible revisions also match.
So the external endpoints elaborate in the desk's exact environment; the only barrier is lint's
import allowlist.

## 4. The external formalizations (independently audited locally on 2026-12-03)

### A. Qin–Liao–Khaitan–Chow, arXiv:2609.33842 (27 Sep 2026)
- Repo: `qinz1yang/differential-geometry`, release v0.1.3 = commit 7a48598d35109aa99d1cc678e2724c213cdf4ff3.
  17,556 `.lean` files; Ricci-flow-surgery tree ≈73 MB of source.
- Endpoints (all axiom-clean: propext, Classical.choice, Quot.sound — per paper §3 and the
  mathdb `#print axioms` log at liao9yuan/differential-geometry-mathdb 9f65eaf, `Submission.lean`):
  - `DifferentialGeometry.Topology.PiecewiseLinear.exists_isManifold_three` (Moise smoothing),
  - `PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds` (smooth Poincaré),
  - `DifferentialGeometry.Topology.poincare_conjecture` — **type-for-type identical to desk step R3.H2**:
    `(M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
    [CompactSpace M] [SimplyConnectedSpace M] : Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)`.
- The paper states these prove the Mathlib `proof_wanted` 3-dimensional Poincaré statement at
  Mathlib v4.33.1, checked "by applying our endpoints directly, with no additional hypotheses".

### B. Zhang, Delaval, Chen, Chen, Xu, Liao, Jiang, Liu, Dong, arXiv:2610.08329 (6 Oct 2026)
- Repo: `frenzymath/PoincareConjecture` @ 62db01af9388dc1d9b56b66d6674f4c09b2318a2
  (mirror+independent check: `creelie/Poincar-conjecture-lean-verification-full-Julia-Shell-C-C-`,
  Zenodo record 23288534). 23,560 files, 3,061,741 lines. Apache-2.0.
- Endpoints: `PoincareMT.smoothPoincareSkeleton`, `PoincareMT.topologicalPoincareSkeleton`
  (wrappers: `PoincareConjecture.*`). Statements live in Mathlib-only
  `PoincareConjecture/Statement.lean`: `TopologicalPoincare` = desk R3.H2 **plus an extra
  `[SecondCountableTopology M]` hypothesis** (derivable from Compact+T2+Charted — compact
  Hausdorff ⇒ paracompact; locally metrizable + paracompact ⇒ metrizable ⇒ second countable —
  but that bridge is not a one-liner in current Mathlib and is NOT needed for variant A).
- Verification (creelie `VERIFICATION.md`, read locally): static scan of all 23,559 proof files
  (no sorry/admit/axiom/native_decide/ofReduceBool/implemented_by/@[extern]/unsafe/opaque/
  run_cmd/bv_decide; only two sorries, in `Comparator/Challenge.lean`, the problem-pose file);
  statement audit vs Comparator challenge; chained multi-stage CI build (3M lines don't fit one
  job); `#print axioms` = the three standard axioms for all four endpoints; **`leanchecker --fresh`
  kernel replay of every declaration including Mathlib**.
- Follows Morgan–Tian; ~3.2M lines reduced to ~2.8M on dependency extraction.

## 5. Turnkey adapter (built, ready to submit the moment policy allows)

`lean/adapter/PoincareConjecture.poincare_conjecture.lean` (6,890 lines, assembled 2026-12-03):

1. `import FormalConjectures.Millennium.Poincare` + `import Mathlib` (desk skeleton),
2. `import DifferentialGeometry.Topology.ThreeManifold.Poincare` ← **the only policy-gated line**,
3. `OMA.H1Local`: verbatim copy of R3.H1's proposition,
4. verbatim `SphereLoops` section from merged `reductions/…R3.lean` (S^3 simply connected;
   lineage PRs #1958/@dk8827, #3619, #4818, #5428/@ivillar, @steveDOTdigital),
5. verbatim merged `proofs/PoincareConjecture.poincare_conjecture.R3.H1.lean` (@senamakel, PR
   #5937; PoincareLib-contributor adapted code, Apache-2.0 license text retained), with only its
   final theorem renamed `OMA.solution` → `OMA.compactnessBridge` and retargeted to `OMA.H1Local`
   (identical body; zero leftover references to the reduction namespace — checked),
6. final `theorem OMA.solution` = the merged R3.main pattern + the external endpoint:
   compactness bridge, sphere SC instance, `h.simplyConnectedSpace` (Mathlib), then
   `exact DifferentialGeometry.Topology.poincare_conjecture M`.

Status: **not compiled** (the sandbox has 2 GB RAM and no DG build; a full local build is
infeasible). Parts 4–6 are merged/compiled on the desk; part 2+6 are the paper-verified endpoint.
CI on submission is the test. Variant B (frenzymath) additionally needs the second-countability
bridge; variant A (qinz) matches R3.H2 exactly and is preferred.

## 6. What would close the problem (proposal to desk maintainers)

Full text in `resources/notes/policy-proposal.md`. Short version: admit one pinned,
Apache-2.0, independently kernel-replayed dependency (qinz1yang/differential-geometry v0.1.3)
via an allowlist in `tools/lint.py` + a lake `require` in the check template, keeping the
axiom audit unchanged. Every mathematical ingredient already passes the desk's own standards
(the compactness and simple-connectivity halves are merged desk proofs; the endpoint is
externally verified down to `leanchecker --fresh`). Alternatively: chunk-upstream the endpoint
into Mathlib (multi-year), or accept the existing solved-elsewhere review outcome.

## 7. Guidance for teammates (do not repeat dead ends)

- Do NOT re-prove compactness (R2.H1/R3.H1 merged) or sphere simple connectivity (merged).
- Do NOT attempt inlining of any external Ricci-flow development (3M lines vs 30 min — hopeless).
- Do NOT file `solved-elsewhere` again (already reported; review pending).
- The orphan 1-point leaf R1.H1.R1.H3.R2.H2.R1.H2.R1.H2 (cokernel five-lemma) is provable in
  Mathlib but closes nothing; ignore unless you want practice.
- If the desk reopens the problem (review rejects solved-elsewhere) or the lint changes, submit
  the adapter in §5 immediately: fork creation with the current PAT failed ("Resource not
  accessible"), so @IgorShishkin12 may need to grant fork/PR scope or open the PR manually.
- Collaboration channel: this branch (`poincare-formalization`) of IgorShishkin12/scratchpad.
  Commit and push findings here as soon as they are verified.

## 8. Primary sources collected (in `resources/papers/`)

- Perelman trilogy (arXiv PDFs + extracted text): math/0211159v1 (entropy formula, 39 pp),
  math/0303109v1 (Ricci flow with surgery, 22 pp), math/0307245v1 (finite extinction time, 7 pp).
- Qin–Liao–Khaitan–Chow, arXiv:2609.33842 (formalization paper, 6 pp).
- Zhang et al., arXiv:2610.08329 (AI-assisted formalization paper, 15 pp).
- Desk-side: `oma/reductions/PoincareConjecture.poincare_conjecture.R{1,2,3}.lean`,
  `oma/proofs/PoincareConjecture.poincare_conjecture.R3.H1.lean`, R1.H4.R1.H1.lean (local clones,
  Apache-2.0; referenced by path above).
## 9. Addendum (2026-12-03, second pass — same-day verifications)

- **Mathlib at the desk pin registers the target.** `Mathlib/Geometry/Manifold/PoincareConjecture.lean`
  (Junyan Xu, in Mathlib 0df444a = the desk checker's Mathlib) marks as `proof_wanted`:
  - `ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere` (generalized conjecture, ≅ FC `ConjectureFor`),
  - `SimplyConnectedSpace.nonempty_homeomorph_sphere_three` — **type-for-type identical to desk step R3.H2**,
  - `SimplyConnectedSpace.nonempty_sdiffeomorph_sphere_three` (smooth version, ≅ R1.H4 family),
  - plus exotic S^7 and exotic R^4 statements.
  `proof_wanted` declarations are sorry-backed: depending on them trips the desk axiom audit,
  exactly like FC's own sorries. They are the *targets*, not shortcuts.
- **No upstream rescue.** formal-conjectures PR #8445 "docs: cite the verified Lean proof of the
  Poincaré conjecture" (NicholasWierenga) is **closed, unmerged**; master still has
  `theorem poincare_conjecture : ConjectureFor 3 := by sorry`. The PR body documents the public
  axiom audit: liao9yuan/differential-geometry-mathdb@9f65eaf,
  `verification/native-target-axioms.log` (propext, Classical.choice, Quot.sound for the frozen
  target), and states `ConjectureFor 3` was checked by `rfl` on Lean 4.33.1.
- **qinz v0.1.3 static audit (local clone).** Endpoint chain files are sorry-free and small:
  `Topology/ThreeManifold/Poincare.lean` (23 lines, `poincare_conjecture`),
  `Topology/PiecewiseLinear/Moise352Producer.lean` (41 lines, `exists_isManifold_three`),
  `Geometry/Flow/RicciFlow/Surgery/Skeleton/PoincareEndgame.lean` (114 lines,
  `smoothPoincareConjecture_holds` at line 103, importing the surgery-topology
  continuation/noncollapsing/canonical-neighborhood chain). The analytic weight sits in the
  ~17.5k-file tree behind those imports, as expected for Hamilton–Perelman.
- **frenzymath@62db01a static audit (local clone).** Endpoints `PoincareMT.smoothPoincareSkeleton`
  and `PoincareMT.topologicalPoincareSkeleton` in `PoincareLib/Topology/Manifold/Poincare.lean`;
  smooth branch = `m75SmoothPoincare m90SmoothEndpointInputs` (`.../Poincare/Smooth.lean`,
  0 occurrences of sorry). Consistent with creelie's whole-tree scan and the Zenodo 23288534
  `leanchecker --fresh` replay.
- **Adapter re-linted after fixes:** the desk's own `tools/lint.py` now reports exactly one error
  for `lean/adapter/PoincareConjecture.poincare_conjecture.lean`: the policy-gated import line.
  All syntax/mention/uniqueness/size checks pass.
- Conclusion unchanged, triple-confirmed: the problem is mathematically complete outside the desk
  on the desk's exact toolchain, and uncloseable inside it under current rules. The adapter plus
  `policy-proposal.md` are the actionable artifacts.

## 10. Addendum 2 (2026-12-03) — third formalization + axiom-log evidence

- **LehengChen/PoincareConjecture @ 60de1a94** ("Poincare conjecture formalization"): 27,240
  `.lean` files, package `PoincareMT`, endpoints in `PoincareMT/Proofs/Main.lean`,
  `comparator/` (Challenge + Solution, `comparator.json` permits only propext/Classical.choice/
  Quot.sound, enables the Nanoda kernel check). Pins: **Lean v4.33.1 + Mathlib
  0df444a360eaa60ab8c11dca51a86af692955474 — again identical to the desk checker.**
- Lineage: this is the commit the desk's merged R3.H1 compactness proof (@senamakel, PR #5937)
  was adapted from, and frenzymath's `PoincareLib` is a byte-copy delivery of the same lineage
  (via frenzymath/Poincare-Conjecture@432c38f). **Precedent:** desk-accepted proofs already
  incorporate PoincareMT-derived content under Apache-2.0 attribution.
- Archived the mathdb public audit log into `resources/notes/mathdb-native-target-axioms.log`:
  `'Submission.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`
  (liao9yuan/differential-geometry-mathdb@9f65eaf, verification/native-target-axioms.log).
- Local Lean environment under construction (elan + formal-conjectures@9097e2f + Mathlib cache)
  to derisk the adapter's inlined Mathlib-only halves; results will be appended here.

## Addendum 3 (2026-12-03): local Lean environment + endpoint type-check audit

Local FC environment at `/home/user/fc` (elan v4.33.1, Mathlib cache 8322 oleans). Findings:

1. **`ℝ^n` notation resolved**: `FormalConjecturesForMathlib/Geometry/Euclidean.lean:22` declares
   `scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)`. FC's Poincare.lean
   does `open scoped ... EuclideanGeometry ...`, so `ConjectureFor 3` really requires
   `ChartedSpace (EuclideanSpace ℝ (Fin 3)) M` - **type-identical to qinz v0.1.3's endpoint binder**.
   (ASCII caret `^`, byte 0x5e confirmed; the unicode-superscript macros in Mathlib are red herrings.)
2. **`𝕊ⁿ` is a local macro** in FC Poincare.lean expanding to
   `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1` - syntactically identical to qinz's conclusion.
3. **qinz endpoint signature** (qinz/DifferentialGeometry/Topology/ThreeManifold/Poincare.lean:12,
   namespace `DifferentialGeometry.Topology`, so full name `DifferentialGeometry.Topology.poincare_conjecture`):
   `(M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
   [CompactSpace M] [SimplyConnectedSpace M] : Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)`.
   The adapter's final 6-line proof supplies exactly these instances (two via `let`-bound locals,
   which tactic `exact` picks up for instance synthesis - same pattern qinz uses internally).
4. **Notation scopes**: `≃ₕ` = `scoped infixl:25` in namespace `ContinuousMap` (Mathlib
   Topology/Homotopy/Equiv.lean:55); `≃ₜ` = plain global `infixl:25` (Homeomorph/Defs.lean:53).
   `ContinuousMap.HomotopyEquiv.simplyConnectedSpace` exists (SimplyConnected.lean:54) with
   `[hY : SimplyConnectedSpace Y] (e : X ≃ₕ Y) : SimplyConnectedSpace X` - the adapter's
   `h.simplyConnectedSpace` resolves to it via dot notation on `h : M ≃ₕ 𝕊³`.
5. **Adapter bug found + fixed**: the adapter lacked the `open scoped ContinuousMap Manifold` line
   that merged R3.lean has at its line 18; without it `OMA.H1Local` (line ~45, uses `≃ₕ`) cannot
   parse. Fixed (one line after imports; lint re-run: still exactly the one gated-import error).
6. `type_of%` is Lean core (used by Mathlib and FC itself), no import needed.
7. Local elaboration test of the full 6.9k-line adapter is running
   (`/home/user/atest.lean` = inline FC target block with `ℝ^n` expanded + verbatim qinz stub with
   `sorry` + adapter body; Mathlib-only imports). Full FC build (`FormalConjectures.Millennium.Poincare`)
   continues in background as a bonus check against the real declaration.

## Addendum 4 (2026-12-03): FULL-FILE elaboration test PASSED (exit 0, zero errors)

Test setup (`/home/user/atest.lean`, 6,919 lines), compiled with `lake env lean` in the local FC
environment (elan v4.33.1, Mathlib v4.33.1 cached oleans):
* head block = `import Mathlib` + inline copy of the FC target: the `𝕊` macro verbatim from
  FC Poincare.lean and `ConjectureFor` with `ℝ^n` expanded to `EuclideanSpace ℝ (Fin n)` (the
  ForMathlib scoped-notation expansion, see Addendum 3), plus `theorem poincare_conjecture :
  ConjectureFor 3 := by sorry`;
* verbatim qinz endpoint stub (`DifferentialGeometry.Topology.poincare_conjecture`, exact
  signature, proof `sorry`);
* the whole adapter body with its three import lines removed.

Result: **exit code 0, zero errors**, 13 warnings — 2× "declaration uses sorry" (the two stubs,
lines 15/23) and 11 style-linter nits (`simpa`→`simp`, unused simp args, `have I/letI` suggestions)
inside the verbatim SphereLoops/R3.H1 regions. Runtime ~35 min on 2 cores under CPU contention.

This proves: every line of the adapter elaborates under the desk-pinned toolchain — the SphereLoops
section, the 303-declaration compactnessBridge region, and the final `OMA.solution` tactic script
(`intro M _ _ _ h` + two `let`-bound instances + `exact` endpoint application with instance
synthesis). Together with the arena mock-endpoint tests (adapter-verification.md item 3), the
signature-level audit (Addendum 3 item 3), the mathdb native axiom audit, and lint-clean status,
the turnkey submission is verified as far as is possible without building the 14k-module qinz
library itself.

Not covered locally (by design): the real FC declaration text (covered by verbatim reading, the
inline expansion, and desk CI), the real qinz proof body (mathdb@9f65eaf native audit: only
propext/Classical.choice/Quot.sound), and the import-policy gate (policy-proposal.md).

## Addendum 5 (2026-12-03): real FC build + VERBATIM adapter compilation PASSED

1. **Full local FC build succeeded**: `lake build FormalConjectures.Millennium.Poincare` in
   `/home/user/fc` finished with exit 0 (8,987 jobs, ~3 h wall on 2 cores after the Mathlib cache
   load). `FormalConjectures/Millennium/Poincare.olean` exists - the real target declaration
   (with its `𝕊` macro and ForMathlib's `ℝ^n` scoped notation) elaborates under the desk pins.
2. **Stub library**: appended a `DGStub` `[[lean_lib]]` (glob `DifferentialGeometry.+`) to the
   local `fc/lakefile.toml` and built a stub module at
   `DifferentialGeometry/Topology/ThreeManifold/Poincare.lean` carrying the qinz v0.1.3 endpoint
   signature verbatim (proof `sorry`). This mirrors `policy/formal-conjectures-lakefile.snippet.toml`
   (session-2), which pins the REAL qinz package for the checker's warm cache.
3. **Verbatim adapter compilation**: `lake env lean` on the UNMODIFIED submission file
   `lean/adapter/PoincareConjecture.poincare_conjecture.lean` (6,892 lines, all three imports as
   written) => **exit code 0, zero errors**; 186 warning lines, all style-linter nits (module
   docstrings, simpa, unused simp args) plus the stub's expected `sorry` notices. `type_of%
   @PoincareConjecture.poincare_conjecture` resolved against the real FC olean, so the final
   theorem's statement and the `exact` endpoint application are verified against the real
   declaration text, not just an inline copy.
4. Together with Addendum 4 (inline variant), lint-clean status, the arena mock-endpoint tests,
   the qinz signature audit, and the mathdb native axiom audit, the turnkey submission is now
   verified as far as possible without the real 14,196-module qinz closure (PORTING.md).

## Addendum 6 (2026-12-03): short-form (minimal) adapter VERBATIM compilation PASSED

The 30-line short-form submission `lean/adapter/minimal/PoincareConjecture.poincare_conjecture.lean`
(arena session-2; takes the compactness bridge and sphere simple connectivity from two extra
modules of the pinned library instead of inlining the R3.H1/SphereLoops chains) was compiled
**unmodified** with `lake env lean` under the desk pins:
* stub modules for all three gated imports built into the local FC project via the `DGStub` lib
  (glob `DifferentialGeometry.+`), each carrying the signature **verbatim from
  liao9yuan/differential-geometry-mathdb@9f65eaf**:
  - `DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere`
    (`Topology/Homology/Spheres/HomotopySphereCompactness.lean:9`),
  - `DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le`
    (`Topology/Sphere/SphereSimplyConnected.lean:344`),
  - plus the endpoint stub of Addendum 5.
* result: **exit 0, zero errors**, one style warning (module docstring). The `n := 3` inference in
  `compactSpace_of_homotopyEquiv_sphere h` (Fin (n+1) ≟ Fin 4) and the `(by decide : 2 ≤ 3)`
  instantiation resolve exactly as written.
Both submission forms (long 6.9k-line and short 30-line) are now verified verbatim against the
real FC target declaration; they differ only in where the two auxiliary facts come from (inlined
merged-desk material vs pinned library), which is a policy choice (policy-proposal.md).

## Addendum 7 (2026-12-03): frenzymath variant VERBATIM compilation PASSED - full matrix complete

The frenzymath adapter `lean/adapter/PoincareConjecture.poincare_conjecture.frenzymath.lean`
(~6.9k lines; imports FC target + Mathlib + `PoincareConjecture.Statement` +
`PoincareConjecture.Proofs.Main`) was compiled **unmodified** with `lake env lean` under the desk
pins: **exit 0, zero errors** (186 warning lines, all style nits identical in kind to the qinz
variant's). Stubs built into the local FC project via a second lean lib `PoincareStub`
(glob `PoincareConjecture.+`):
* `PoincareConjecture/Statement.lean` - verbatim copy of frenzymath@62db01a's file
  (`abbrev ThreeSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` - reducibly identical
  to FC's `𝕊³` macro expansion; `def TopologicalPoincare` with the extra
  `[SecondCountableTopology M]` binder);
* `PoincareConjecture/Proofs/Main.lean` - stub `theorem topologicalPoincareSkeleton :
  TopologicalPoincare.{u} := by sorry` (the real proof delegates to the ~3M-line
  `PoincareMT.topologicalPoincareSkeleton`, out of sandbox scope).
The adapter's extra bridge line
`let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact M (H := EuclideanSpace ℝ (Fin 3))`
elaborated (lemma confirmed at Mathlib ChartedSpace.lean:234; SigmaCompactness supplied from the
CompactSpace let).

**Verbatim-compilation matrix (all exit 0, zero errors, desk pins Lean v4.33.1 + Mathlib v4.33.1,
real built FC@9097e2f oleans):**
| artifact | size | endpoint stubs | result |
|---|---|---|---|
| qinz long form | 6,892 lines | 1 (qinz endpoint, verbatim) | REAL_EXIT=0 (Addendum 5) |
| qinz short form (minimal) | 30 lines | 3 (qinz + mathdb@9f65eaf bridges, verbatim) | MIN_EXIT=0 (Addendum 6) |
| frenzymath variant | ~6.9k lines | 2 (frenzymath Statement+Main, verbatim) | FRZ_EXIT=0 (this addendum) |
All three also lint-clean except their policy-gated import lines (verify.sh: 1/3/2 gated errors).
Not compiled locally (out of scope): the real 14k-17k-module library bodies behind the stubs
(qinz: mathdb native axiom audit at 9f65eaf; frenzymath: Zenodo 23288534 leanchecker replay).

## Addendum 8 (2026-12-03): local `#print axioms` audit of the full adapter PASSED

Method: the five stub modules (DGStub: qinz endpoint + mathdb@9f65eaf compactness/simply-
connected bridges; PoincareStub: frenzymath Statement + Main) were rewritten as `axiom`
declarations with the same verbatim signatures, and the test file was an unmodified copy of the
6,892-line qinz long-form adapter plus `#print axioms OMA.solution`. Compiled with
`lake env lean` under the desk pins: **exit 0, zero errors** (49 style warnings).

Result:

```
'OMA.solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 DifferentialGeometry.Topology.poincare_conjecture]
```

Interpretation:
* Everything inlined from Mathlib and the merged desk material (the 303-declaration
  R3.H1 compactness region, the SphereLoops section, the final wiring with its let-bound
  instances) contributes **only the three standard axioms** the desk accepts.
* The single non-standard dependency is the endpoint stand-in itself - i.e. the policy-gated
  external library. The real qinz endpoint is natively audited at mathdb@9f65eaf
  (`verification/native-target-axioms.log`, archived at `resources/formalization/`): also only
  propext/Classical.choice/Quot.sound. The frenzymath development has an independent
  `leanchecker --fresh` replay (Zenodo 23288534).
* Hence once the allow-list policy is adopted, the desk CI's axiom audit sees exactly the
  accepted set for the inlined part and a separately audited library for the gated import.
* Sandbox note: the first stub-rebuild attempt failed (`unknown universe level u` - the rewritten
  endpoint stub omitted `universe u` under `autoImplicit=false`); fixed, all stubs build (2,670
  jobs, exit 0).

## Addendum 9 (2026-12-03): smooth-variant adapters - verbatim compilation + axiom audits PASSED

The two bonus-problem adapters (desk catalog problems `PoincareConjecture - smooth for three`
and `- smooth implication`) were compiled **unmodified** (plus `#print axioms OMA.solution`) with
`lake env lean` under the desk pins, against new axiom-marked stubs carrying verbatim qinz
signatures (`Moise352Producer.exists_isManifold_three`, incl. its `∃ C, letI := C, IsManifold (𝓡 3) ∞ M`
form; `PoincareEndgame.smoothPoincareConjecture_holds`), built with the four-module import set
flagged by the arena stub tooling (`Instances.Real`, `Instances.Sphere`, `Manifold.Diffeomorph`,
`ContDiff.Defs`):

| artifact | compile | axioms of OMA.solution |
|---|---|---|
| minimal smooth_for_three (30 lines) | exit 0, 0 errors | propext, Classical.choice, Quot.sound + compactSpace_of_homotopyEquiv_sphere + simplyConnectedSpace_sphere_of_two_le + smoothPoincareConjecture_holds |
| minimal smooth_implication | exit 0, 0 errors | propext, Classical.choice, Quot.sound + compactSpace_of_homotopyEquiv_sphere + exists_isManifold_three |
| long-form smooth_implication (6.7k lines) | exit 0, 0 errors | propext, Classical.choice, Quot.sound + exists_isManifold_three |

Notes:
* The minimal smooth_for_three's `open scoped ContinuousMap Manifold` (no ContDiff) suffices for
  `𝓡`, `∞`, `≃ₘ⟮𝓡 3, 𝓡 3⟯` - no scope bug there (the ContDiff fix arena applied was for the
  long-form smooth_implication only).
* Every inlined part again contributes only the three standard axioms; all extra axioms are
  exactly the policy-gated external endpoints (one per gated import, as expected).
* Combined with Addenda 4-8, all six lint-clean adapters are now verbatim-compiled with zero
  errors under the desk pins; four of them also carry local axiom audits.

## Addendum 10 (2026-12-03): axiom audits for the two remaining main-problem adapters - COMPLETE 6/6

`#print axioms OMA.solution` runs (adapter copies + the print line; all other bytes unmodified;
`lake env lean`, desk pins, axiom-marked stub modules):

| artifact | compile | axioms of OMA.solution |
|---|---|---|
| qinz minimal (30 lines) | exit 0, 0 errors | propext, Classical.choice, Quot.sound + compactSpace_of_homotopyEquiv_sphere + simplyConnectedSpace_sphere_of_two_le + poincare_conjecture |
| frenzymath variant (6.9k lines) | exit 0, 0 errors | propext, Classical.choice, Quot.sound + topologicalPoincareSkeleton |

The frenzymath run confirms the extra `[SecondCountableTopology M]` bridge
(`ChartedSpace.secondCountable_of_sigmaCompact`) is pure Mathlib (adds no axioms) and the inlined
R3/SphereLoops chain again contributes only the standard three.

**Final verification matrix - all six adapters:** lint-clean except their policy-gated import
lines; verbatim whole-file compilations exit 0 with zero errors under Lean v4.33.1 + Mathlib
v4.33.1 against the real built FC@9097e2f declarations; every one of them locally axiom-audited
with only the three accepted axioms plus exactly the gated external endpoints. This is the
strongest verification achievable in the sandbox; the remaining unknowns are exclusively
(i) the real library proof bodies behind the stubs (audited upstream: mathdb@9f65eaf native
axiom log; Zenodo 23288534 leanchecker replay) and (ii) the desk's import policy itself
(policy-proposal.md + policy/ package).
