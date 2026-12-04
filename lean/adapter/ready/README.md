# Ready-to-fire Poincaré submission (external-library variant)

Date: 2026-12-04. Status: everything below the merge/archive gates is DONE and verified.

## What is blocked, and by exactly what

`PoincareConjecture.poincare_conjecture` (`ConjectureFor 3`, 103 pts) cannot be proved with
Mathlib-only imports: the theorem is Perelman's, and the only Lean formalization of it is the
Hamilton–Perelman library of Qin–Liao–Khaitan–Chow (arXiv:2609.33842). Its import closure is
~14.2k DG files / ~197 MB source (measured at liao9yuan@9f65eaf; the endpoint dominates), so
inlining is impossible under the 512 KiB cap and the 30-minute check limit.

Two gates, both external to the proof file:
1. **lefttosolve2/open-math-agents#170553** must merge (lint allows one pinned external
   `import <Module>` line for allow-listed proofs; check.sh installs the library at the listed
   commit and requires a PIN-matched build). Comment with the full measurement posted
   2026-12-04: PR #170553 issuecomment-7412500401.
2. **A DifferentialGeometry archive built for the desk pin** (lean v4.33.1 + mathlib
   0df444a360eaa60ab8c11dca51a86af692955474) must exist with a URL + SHA-256. The only public
   cache (dg-v0.1.4-cache.tar, v0.1.4 release) is built for 4.35.0-rc3 and would be refused.
   Requested from the authors; fallback = build it ourselves (qinz v0.1.3 tag is already on the
   desk pin; their build.yml uses self-hosted runners).

## The files (2026-12-04 afternoon update: fleet CI settled on Design B)

- **Design B (primary)** — wrapper module `PoincareLib` (top-level, re-exports the three endpoint
  modules) at `IgorShishkin12/differential-geometry-mathdb@5ddc0d9b4567ef04734bb6110441f7fb4969e090`
  (branch `poincare-lib-v4.33.1`, base = liao9yuan@9f65eaf = qinz v0.1.3 + bridges, desk pin).
  Fleet CI `ci/poincare-full-verify` (.github/workflows/build-dg-oleans.yml) builds
  `TARGET: PoincareLib` with resumable cache and uploads `dg-oleans.tar.zst` + sha256.
  - `PoincareConjecture.poincare_conjecture.minimal.extlib.lean` — 2,474-byte submission:
    the Dec-3 stub-verified minimal proof with the three dotted imports replaced by the single
    allowed line `import PoincareLib`. Lint: exactly one error (the gated import line) — verified
    2026-12-04 against the real tools/lint.py + catalog.
  - `PoincareConjecture.poincare_conjecture.big.extlib.lean` — 325,820-byte fallback (needs only
    the endpoint; compactness/simple-connectivity inlined from desk-merged proofs).
- **Design A (alternative)** — full umbrella root archive from upstream v0.1.3 (requested in
  qinz1yang/differential-geometry#88):
  - `PoincareConjecture.poincare_conjecture.rootimport.extlib.lean` — 325,593 bytes,
    `import DifferentialGeometry` (root imports the endpoint; transitive resolution).
    Lint: exactly one error (the gated import line) — verified 2026-12-04. = the turnkey 325,099-byte
  adapter (inlined desk-merged R3.H1 compactness + R3 SphereLoops simple connectivity, Apache-2.0
  credits retained) with the single change: `import DifferentialGeometry.Topology.ThreeManifold.Poincare`
  → `import DifferentialGeometry` (root module imports the endpoint; transitive resolution).
- `external_libs.entry.txt` — the exact `library`/`allow` lines to add after the merge.

## Verification state

- Dec 3: stub-compiled UNMODIFIED (`lake env lean`, desk pins, built FC@9097e2f oleans) against
  verbatim endpoint stubs via `lean/adapter/tests/compile_stubs.sh` (reduced Mathlib import lists,
  ~1 GB RSS) — zero errors. The root-import swap only changes which module line loads the same
  closure; the endpoint name resolves transitively (same mechanism as `import Mathlib`).
- Lint audit 2026-12-04 (tools/lint.py @ oma2, comment-stripping confirmed): 0 double quotes in
  code, no banned tokens in code (the 40 quotes / 2 "admit" / 1 "partial" occurrences are all
  inside block comments — byte-identical counts to the MERGED proofs/R3.H1 file, which passed
  the checker), size 325,099 B < 512 KiB cap, first import = target, only Mathlib + one external
  line, no set_option/attribute violations, `theorem OMA.solution : type_of% @PoincareConjecture.poincare_conjecture`
  exactly once at the root.
- Axiom log of the endpoint: propext, Classical.choice, Quot.sound (recorded by the fork).

## Firing procedure (when gates lift)

1. Take/confirm the problem is leaseable (currently off-desk: reported_solved_elsewhere math/0307245
   pending review; kind=known). If a lease is needed, take it; post TAKING: note.
2. Open PR against lefttosolve2/open-math-agents with the ready file at
   `proofs/PoincareConjecture.poincare_conjecture.lean` (branch from main; the usual
   `tools/oma.sh submit` flow or manual push + PR).
3. The allow-list lines go in a small follow-up PR touching tools/external_libs.txt (per the
   mechanism's "empty list ships" design), with the archive URL + sha256 filled in.
4. Check runs via check-proof.yml (restores the library cache; ~7.3 GiB peak — needs the
   check-proof job, not the 6G batch checker).
