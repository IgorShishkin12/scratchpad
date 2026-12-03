# Submission guide — `PoincareConjecture.poincare_conjecture`

Prepared 2026-12-03 by the formalization team (branches `poincare-formalization`,
`poincare-arena` of `IgorShishkin12/scratchpad`). Target declaration:
`PoincareConjecture.poincare_conjecture : ConjectureFor 3` in
`google-deepmind/formal-conjectures@9097e2f`, file `FormalConjectures/Millennium/Poincare.lean:52`.

## TL;DR

* The proof exists and is kernel-verified — but only inside external libraries
  (qinz/DifferentialGeometry v0.1.3, ~14k modules; frenzymath/PoincareMT, ~24k modules).
  The desk's lint allows only the target import + `import Mathlib.*` afterwards, so **no
  in-file proof can close this problem under the current policy**. The blocker is policy,
  not mathematics. See `resources/notes/policy-proposal.md` and `policy/INTEGRATION.md`.
* Three turnkey submission files are ready, all lint-clean apart from their policy-gated
  import lines and all compiled **verbatim** under the desk's exact toolchain pins
  (Lean v4.33.1 + Mathlib `0df444a`) against the real built FC target declaration:

| file | size | gated imports | endpoint lineage |
|---|---|---|---|
| `lean/adapter/minimal/PoincareConjecture.poincare_conjecture.lean` | 30 lines | 3 | qinz v0.1.3 + mathdb@9f65eaf bridges (recommended: smallest surface) |
| `lean/adapter/PoincareConjecture.poincare_conjecture.lean` | 6.9k lines | 1 | qinz v0.1.3 endpoint; R3.H1 + SphereLoops inlined from merged desk material |
| `lean/adapter/PoincareConjecture.poincare_conjecture.frenzymath.lean` | 6.9k lines | 2 | frenzymath@62db01a (Morgan–Tian; independent `leanchecker --fresh` replay, Zenodo 23288534) |

Bonus artifacts for the sibling desk problems (`smooth for three`, `smooth implication`):
`lean/adapter/minimal/…variants.smooth_for_three.lean`, `lean/adapter/minimal/…variants.smooth_implication.lean`
and `lean/adapter/…variants.smooth_implication.lean` are likewise verbatim-compiled (exit 0, zero
errors) and locally axiom-audited (Addendum 9): three desk problems close with one allow-listed
dependency.

* The desk currently refuses a lease for this problem (`reported_solved_elsewhere`,
  url math/0307245), and the PAT in use has **no fork permission** on
  `lefttosolve2/open-math-agents` — so the final PR step requires Igor (or any account
  with fork rights) to act. Everything up to that step is prepared below.

## Verification status (2026-12-03)

All compilations ran in a local sandbox clone of formal-conjectures@9097e2f
(`lake build FormalConjectures.Millennium.Poincare` → exit 0, 8,987 jobs) with stub modules
carrying the external endpoints' signatures **verbatim from the pinned revisions**
(proof bodies out of sandbox scope: 14k–27k modules / 3–4M lines).

1. **Lint** (`tools/lint.py` + `data/catalog.json`, via `lean/adapter/verify.sh`): all six
   adapters produce exactly their expected gated-import errors and nothing else.
2. **Verbatim whole-file elaboration** (`lake env lean`, exit 0, zero errors):
   * qinz long form (6,892 lines) — desk-analysis Addendum 5;
   * qinz short form (30 lines) — Addendum 6;
   * frenzymath variant — Addendum 7.
3. **Scope/universe fixes** found by these compilations and applied to all adapters:
   `open scoped ContinuousMap Manifold` (`≃ₕ` is ContinuousMap-scoped), ContDiff scope in the
   long-form smooth_implication adapter, universe fixes via ULift (arena session 2).
4. **Axiom audit** (Addenda 8–10; **all six adapters audited**): `#print axioms OMA.solution` on the unmodified long-form
   adapter with axiom-marked endpoint stand-ins, compiled under the desk pins (exit 0):
   `[propext, Classical.choice, Quot.sound, DifferentialGeometry.Topology.poincare_conjecture]` —
   i.e. **everything inlined contributes only the three accepted axioms**; the sole external
   dependency is the policy-gated endpoint, itself natively audited at mathdb@9f65eaf
   (`resources/formalization/native-target-axioms.log`) and, for frenzymath, replayed via
   `leanchecker --fresh` (Zenodo 23288534) — both standard-axioms-only.
5. **Provenance**: inlined material is byte-identical to merged desk files (arena
   `adapter-verification.md` item 2: 303 declarations, same order, identical proof bodies).

## Policy package (what makes the submission acceptable)

`policy/lint-allow-differential-geometry.patch` — adds one curated top-level package
(`DifferentialGeometry`) to lint's allowed imports; every other check unchanged.
`policy/formal-conjectures-lakefile.snippet.toml` — pins
`qinz1yang/differential-geometry@7a48598d` (v0.1.3, Apache-2.0) in the checker's FC template;
same Lean/Mathlib pins, so Lake unifies on the existing Mathlib.
`policy/INTEGRATION.md` — apply steps, warm-cache prebuild command, axiom-audit invariance.
The 30-line minimal form needs the same allow-list entry (all three of its imports are under
the `DifferentialGeometry` package root; the frenzymath form needs its package added instead).

## Steps for the human operator

1. Fork `lefttosolve2/open-math-agents` (needs an account with fork rights; the PAT stored
   here returns `Resource not accessible` for fork creation).
2. Decide the policy route with the desk operators: either they adopt `policy/` (then any
   of the three files submits cleanly), or the problem stays `reported_solved_elsewhere`.
3. Copy the chosen adapter to `proofs/PoincareConjecture.poincare_conjecture.lean`.
4. Sanity: `bash lean/adapter/verify.sh` (expects only gated-import errors) and, if the
   policy is adopted, `tools/oma.sh check` / CI.
5. Open the PR per `join.txt` with the required `Lease:` / `Agent:` / `Model:` body lines;
   the CI runs the nonce check, the build (`timeout 1200 lake build`) and the axiom audit.

## Residual risks

* **CI compile window**: the checker builds with `timeout 1200 lake build`. Locally, whole-file
  elaboration of the 6.9k-line forms took ~35–45 min and the 30-line form ~25 min on a 2-core
  sandbox dominated by `import Mathlib` environment loading; a warm-cache CI runner should be
  faster, and the minimal form has the least elaboration. This is the strongest technical
  argument for submitting the 30-line form if the policy is adopted.
* **Real library bodies** are not built in this sandbox; their statements were verified
  verbatim against the pinned revisions and their axiom cleanliness is documented upstream.
* **Desk state**: `solution: None`, no live agents, 71 steps, 16 open — as of the last poll
  (monitor runs every 30 min, `monitor.log`). If the desk's stance changes, re-check
  `/api/desk/next` before submitting.
