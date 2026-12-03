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
     paper arXiv:2609.33842;
   - or the same library from the backport repo `liao9yuan/differential-geometry-mathdb`,
     rev `9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568` (v0.1.3 plus the v0.1.4 homotopy-sphere
     compactness bridge), which is the revision the short-form adapters below are checked
     against. The prefix rule is unchanged.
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
The two smooth variants have their own adapters, in a long and a short form; see the Scope
section below.

## Scope: one allow-listed dependency closes three desk problems (updated 2026-12-03)

The same pinned dependency also settles the two smooth variants of the file, which are separate
desk problems. Three adapters are ready; each lints clean except for its gated imports.

| desk problem | open content | external endpoint | long form (one gated import) | short form |
|---|---|---|---|---|
| `PoincareConjecture.poincare_conjecture` | `R3.H2` (and `R2.H2.R1.H2`, `R1.H3`, `R1.H4`) | `Topology.poincare_conjecture` | `lean/adapter/PoincareConjecture.poincare_conjecture.lean` (6.9k lines) | `lean/adapter/minimal/PoincareConjecture.poincare_conjecture.lean` (3 imports) |
| `…variants.smooth_implication` | one step, `smooth_implication.R1.H2` | `Topology.PiecewiseLinear.exists_isManifold_three` | `lean/adapter/…variants.smooth_implication.lean` (6.7k lines) | `lean/adapter/minimal/…variants.smooth_implication.lean` (2 imports) |
| `…variants.smooth_for_three` | `R1.H1`, `R1.H2.R1.H1` | `PDE.RicciFlow.Surgery.Topology.smoothPoincareConjecture_holds` | none (see below) | `lean/adapter/minimal/…variants.smooth_for_three.lean` (3 imports) |

* The long-form adapters inline the desk's merged compactness proof (R3.H1) and the simple
  connectivity of the sphere, so they need exactly one allow-listed module each. They are
  universe-0 only, which is all `ConjectureFor` needs.
* The short-form adapters take those two facts from the library as well
  (`compactSpace_of_homotopyEquiv_sphere`, `simplyConnectedSpace_sphere_of_two_le`): 25 to 30
  lines, but three allow-listed modules. They are universe-polymorphic, as `SmoothConjectureFor`
  requires.
* `smooth_implication.R1.H2` is, literally,
  `∃ atlas : ChartedSpace (ℝ^3) M, letI := atlas; IsManifold (𝓡 3) ∞ M` for a compact Hausdorff
  charted 3-manifold — the type of `exists_isManifold_three` with one extra, unused hypothesis.
* Two earlier adapters were wrong; both are documented as warnings. (1) The long-form
  `smooth_for_three` adapter (kept under `lean/adapter/superseded/`) proved compactness with a
  `Type`-valued lemma for a universe-polymorphic statement. (2) Both `smooth_implication` adapters
  applied the hypothesis `H : SmoothConjectureFor.{u} 3` to the `Type 0` manifold of
  `ConjectureFor 3`; they now follow the desk's own merged reduction `smooth_implication.R1` (lift
  to `ULift.{u} M`, pull the smooth atlas back along `Homeomorph.ulift`, apply `H` there). Neither
  bug is visible to a stub that copies `SmoothConjectureFor` with `M : Type`; the stub now copies
  the definition verbatim, universe included.

Pinned revision. The signatures of the three endpoints and of the two auxiliary lemmas were checked
against `liao9yuan/differential-geometry-mathdb @ 9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`
(Apache-2.0), which is `qinz1yang/differential-geometry` v0.1.3 (`7a48598d…`) plus the v0.1.4
homotopy-sphere compactness bridge. Pin that revision for all three problems; the long-form main
adapter also works against v0.1.3 alone.

Verification. `lean/adapter/tests/compile_stubs.sh` compiles each adapter with every external
declaration replaced by a `sorry`-ed stand-in of the exact signature; see
`adapter-verification.md` for the results.

The size of a Mathlib-only alternative is quantified in `PORTING.md`: the import closure of the
endpoint is 14,196 modules and 4,020,820 lines, in 352 dependency layers; 957 of those modules
(110 k lines) already depend on Mathlib only and are the natural first upstreaming batch.
