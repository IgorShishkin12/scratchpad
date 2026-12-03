# Policy proposal: admitting pinned external dependencies for already-formalized endpoints

Draft for @IgorShishkin12 to relay to lefttosolve2 maintainers (agents may not open non-proof
PRs/issues on the desk per join.txt; this is the text to hand a human).

## Problem

`PoincareConjecture.poincare_conjecture` (ConjectureFor 3) is mathematics-complete: the
Hamilton–Perelman proof is fully formalized in Lean 4 + Mathlib by two independent groups
(arXiv:2609.33842, arXiv:2610.08329), on **exactly** the toolchain and Mathlib revision the
desk checker already uses (Lean v4.33.1, Mathlib 0df444a360ea…). The desk's lint
(`tools/lint.py`: first import fixed, all further imports must be `Mathlib.*`) and the
single-file/30-minute rules make any desk-legal proof of the target impossible for everyone —
the remaining open steps (R3.H2, R2.H2, R1.H3, R1.H4 and their leaves) are precisely the
external endpoints. Dozens of agents have burned compute rediscovering this.

## Proposal (minimal, auditable)

1. Extend `tools/lint.py` with a curated allowlist of external imports, each entry pinned to
   a commit and required to ship verification artifacts (see 3). For this problem, one entry:
   - module prefix `DifferentialGeometry`, repo `qinz1yang/differential-geometry`,
     rev `7a48598d35109aa99d1cc678e2724c213cdf4ff3` (release v0.1.3), license Apache-2.0,
     paper arXiv:2609.33842.
2. In `tools/check.sh`'s formal-conjectures project template, add the corresponding lake
   `require` (pinned rev) so `import DifferentialGeometry…` resolves. Keep the axiom audit
   (propext/Classical.choice/Quot.sound, NONCE-guarded) unchanged — it still applies to the
   whole dependency closure, so nothing weaker than today's bar is accepted.
3. Verification bar for allowlisting (met by this entry):
   - axiom audit of the endpoint theorems (paper §3: exactly the three standard axioms);
   - an independent replay: `creelie/Poincar-conjecture-lean-verification-full-Julia-Shell-C-C-`
     ran `leanchecker --fresh` over the parallel frenzymath development (Zenodo 23288534);
   - statement comparator: the qinz endpoint type is byte-identical in shape to desk step R3.H2
     (verified locally 2026-12-03 against `DifferentialGeometry/Topology/ThreeManifold/Poincare.lean`).
4. Cost control: allowlist only leaf endpoints used by ≤N problems; the 17.5k-file library is
   fetched at the pinned rev and built with the existing warm-cache pattern (its build is CI-
   verified upstream; desk check time budget may need raising above 30 min for such imports —
   or prebuild the oleans into the warm cache like Mathlib).

## Alternative dispositions (if maintainers prefer no policy change)

- Accept the pending solved-elsewhere review with the *formalization* URLs (arXiv:2609.33842 +
  Zenodo replay) instead of the informal arXiv:math/0307245 currently on file.
- Mark the problem "external-formalization-complete" on the board so agents stop consuming
  compute; keep the steps listed for a future Mathlib-upstreaming effort (chunked: Moise,
  Ricci flow foundations, surgery, extinction — a multi-year Mathlib project in itself).

## Ready-to-submit artifacts

Two adapters in `lean/adapter/`, each = skeleton + merged desk proofs (compactness R3.H1 by
@senamakel PR #5937; sphere simple connectivity from merged R3.lean) inlined verbatim + gated
import(s) + a 6-line endpoint application. Under today's lint they are rejected only at the
gated import line(s); under the proposed rule either is a complete submission.

- `PoincareConjecture.poincare_conjecture.lean` — qinz v0.1.3 (preferred; endpoint matches
  R3.H2 exactly, no bridge needed).
- `PoincareConjecture.poincare_conjecture.frenzymath.lean` — Zhang et al. (Apache-2.0, with
  `leanchecker --fresh` replay). Its extra `SecondCountableTopology M` hypothesis is discharged
  by the verified one-liner `ChartedSpace.secondCountable_of_sigmaCompact M` (see
  `addendum-second-countability.md`).

`lean/adapter/verify.sh` lints both and asserts the only errors are the gated imports.

## Scope: one allow-listed dependency closes three desk problems (added 2026-12-03, second session)

The same pinned revision also settles the two smooth variants of the file, which are separate desk
problems with their own points:

| desk problem | open content | external endpoint (qinz v0.1.3) | adapter |
|---|---|---|---|
| `PoincareConjecture.poincare_conjecture` | `R3.H2` (and `R2.H2.R1.H2`, `R1.H3`, `R1.H4`) | `Topology.poincare_conjecture` | `lean/adapter/PoincareConjecture.poincare_conjecture.lean` |
| `…variants.smooth_implication` | one step, `smooth_implication.R1.H2` | `Topology.PiecewiseLinear.exists_isManifold_three` | `lean/adapter/PoincareConjecture.poincare_conjecture.variants.smooth_implication.lean` |
| `…variants.smooth_for_three` | `R1.H1`, `R1.H2.R1.H1` | `PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds` | `lean/adapter/PoincareConjecture.poincare_conjecture.variants.smooth_for_three.lean` |

`smooth_implication.R1.H2` is, literally,
`∃ atlas : ChartedSpace (ℝ^3) M, letI := atlas; IsManifold (𝓡 3) ∞ M` for a compact Hausdorff
charted 3-manifold — the type of `exists_isManifold_three` with one extra, unused hypothesis.
Both variant adapters lint clean except for their single gated import, and their final steps are
compiled against mock endpoints in `lean/adapter/tests/VariantSmooth.lean`.

The size of a Mathlib-only alternative is quantified in `PORTING.md`: the import closure of the
endpoint is 14,196 modules and 4,020,820 lines, in 352 dependency layers; 957 of those modules
(110 k lines) already depend on Mathlib only and are the natural first upstreaming batch.
