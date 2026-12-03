# Arena session 2 (2026-12-03, IgorShishkin12) — desk status + one verified orphan lemma

Timer started 2026-12-03T00:33Z (12-hour work session). This note is a checkpoint;
more will be appended.

## Desk state (re-verified this session)

- `tools/oma.sh next --problem PoincareConjecture.poincare_conjecture` returns
  `reported_solved_elsewhere` (url arXiv:math/0307245). No lease on the exact target.
- The 1-point step `...R1.H1.R1.H3.R2.H2.R1.H2.R1.H2` is also not leaseable:
  the desk answers `not_found_or_solved`. Its parent `...R1.H1.R1.H3.R2.H2` is
  already solved, so the step is an orphan (tree closed through the parent).
- Live open leaves of the main tree (API, 71 steps / 57 solved): the six
  mathematical leaves R3.H2, R2.H2.R1.H2, R1.H4.R1.H2.R1.H1.R1.H2,
  R1.H3.R1.H1.R1.H1, R1.H3.R2.H1.R1.H1,
  R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2 — all external-formalization-only —
  plus the orphan above. Conclusion unchanged from desk-analysis: no leaseable
  Mathlib-only step closes the target.

## Verified artifact: orphan homological-algebra step

`lean/orphan/PoincareConjecture.poincare_conjecture.R1.H1.R1.H3.R2.H2.R1.H2.R1.H2.lean`
proves the cokernel quasi-isomorphism lemma (five-lemma consequence) using
`HomologicalComplex.HomologySequence.quasiIso_τ₃`. It was compiled against a
Mathlib-only stub of the reduction module with the exact H2 statement, and
`#print axioms OMA.solution` reports `[propext, Classical.choice, Quot.sound]`.
The proof is ready if the step ever becomes leaseable; it is not submittable
while the desk reports `not_found_or_solved`.

## Local environment (this sandbox)

- elan + Lean v4.33.1, formal-conjectures at desk pin 9097e2f9, Mathlib cache
  complete. Small Mathlib-only files compile; `import Mathlib` (6 GB olean)
  thrashes the 2 GB sandbox, so use specific imports.
- Full `FormalConjectures.Millennium.Poincare` build is impractical here
  (thousands of FormalConjecturesForMathlib modules); CI remains the checker.
- `IgorShishkin12/open-math-agents` fork: git smart-HTTP intermittently 500/502;
  a successful `ls-remote` was followed by push rejection
  `fatal error in commit_refs_rules` on two branch names. Scratchpad pushes work.
  Submission of any future desk proof may need a human to repair/recreate the fork.

## Next actions

- Monitor `desk/next` for the solved-elsewhere review outcome; if the target
  reopens, take the lease and submit the turnkey adapter only if lint policy
  changes, otherwise continue step work.
- Keep the adapter (`lean/adapter/`) lint-verified; relay `policy-proposal.md`.

## Endpoint re-verification (this session)

- qinz1yang/differential-geometry @ 7a48598d (v0.1.3),
  `DifferentialGeometry/Topology/ThreeManifold/Poincare.lean`:
  `theorem poincare_conjecture (M : Type u) [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [CompactSpace M]
  [SimplyConnectedSpace M] : Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)`
  — exactly desk step R3.H2 (universe-polymorphic). Proof: Moise
  `exists_isManifold_three` + `smoothPoincareConjecture_holds` + `f.toHomeomorph`.
- liao9yuan/differential-geometry-mathdb @ 9f65eaf,
  `verification/native-target-axioms.log`:
  `'Submission.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- `lean/adapter/verify.sh` (both qinz and frenzymath adapters + variant adapters)
  reports only the policy-gated imports; every other lint rule passes.

## Coordination and RAG tooling (later in session)

- Posted desk note #1045519 on leaseable step `R1.H4` summarizing the external-endpoint
  route, the adapters, and the fork push failure; released the lease immediately.
- `rag/ask.py` added: BM25 retrieval + OpenRouter chat, hard-refuses any model id not
  ending in `:free`. Default `nvidia/nemotron-3-ultra-550b-a55b:free` (works);
  `google/gemma-4-31b-it:free` returned HTTP 429 on this key. Sample output:
  `resources/notes/rag_briefing.md`. Both RAG indexes rebuilt.
- Background monitors: `desk-monitor.log` (desk/next + step count every 30 min) and
  `push-monitor.log` (fork push retry every 15 min). Fork push still fails with the
  GitHub-side `fatal error in commit_refs_rules`; no rulesets exist on the fork and
  GitHub status shows no incident, so this is the transient ruleset-engine failure
  documented in other repositories; retries continue.
- Whole-file adapter stub compiles (`AdapterWithStubEndpoint.lean`, then the
  frenzymath variant) are running sequentially in the background; results will be
  appended.
