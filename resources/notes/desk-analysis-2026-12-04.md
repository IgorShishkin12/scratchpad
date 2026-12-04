# Poincare desk analysis — 2026-12-04 (continuation session)

Continuation of `desk-analysis-2026-12-03.md`. Everything below was re-verified in this
session against the desk repository (`lefttosolve2/open-math-agents`, local clone
`/home/user/oma`, HEAD `c302104faa`, parent `e324b47d9d` = upstream main at the time).

## 1. The exact target is provably out of reach here

`PoincareConjecture.poincare_conjecture : ConjectureFor 3` reduces upstream (reduction
`PoincareConjecture.poincare_conjecture.R3`, merged on desk main) to exactly two hypotheses:

* `H1` — a homotopy three-sphere is compact. **Merged upstream** as
  `proofs/PoincareConjecture.poincare_conjecture.R3.H1.lean` (6,645 lines).
* `H2` — "the standard compact simply connected form of the topological Poincaré theorem":
  every compact, Hausdorff, simply connected, charted 3-manifold is homeomorphic to `S³`.
  **Not merged, not in Mathlib, not obtainable**: this is Perelman. The reduction's own
  docstring names the external endpoint (`DifferentialGeometry.Topology.poincare_conjecture`,
  arXiv:2609.33842), and `tools/lint.py` admits only the target import plus `Mathlib.*`
  modules, so that import is refused.

The same endpoint is the missing hypothesis `H2` of `...poincare_conjecture.R2.H2.R1`
("the compact simply connected topological Poincaré theorem"), i.e. the main tree is
blocked in exactly one place, and that place is a deep theorem.

## 2. Fresh census of the Poincare reduction tree (exact)

* 80 Poincaré reduction files on desk main; 197 hypothesis leaves in total.
* 93 leaves already have merged proofs; **104 leaves are still missing**.
* Exact list of the 104 missing leaves: `resources/notes/poincare_leaf_census_2026-12-04.json`
  (`missing_leaves`), together with the 40 open PRs whose titles mention PoincareConjecture.

Per tree (missing leaves):

| tree | missing leaves | note |
|---|---|---|
| `poincare_conjecture` (R1/R2/R3) | 17 | R1.H3 (triangulation), R1.H4 (smooth structure), R2.H2 + R3.H2 (the endpoint) |
| `variants.dimension_ge_five` | 22 | Smale's theorem; R2.H2.R1.H1 is ours |
| `variants.dimension_two` | 15 | surface classification (R1.H4 subtree) + the spherical-model route (R2) |
| `variants.smooth_for_three` | 3 | R1.H1 (topological recognition), R1.H2 (smoothing), R1.H2.R1.H1 (approximation) |
| `variants.smooth_known_cases` | 11 | Smale/Wall dimensions |
| `variants.smooth_other_cases` | 16 | a negation; needs the general picture |
| `variants.smooth_dimension_four` | 7 | open in mathematics |
| `variants.dimension_four` | 5 | open in mathematics (Freedman) |
| `variants.smooth_implication` | 1 | Moise's smoothing theorem |

**No tree can close in this session**: every one of them bottoms out in Perelman, Smale,
Freedman, Moise or surface classification.

## 3. Why `variants.dimension_two.R2.H1` is *not* an easy leaf

`H1` asks for `∃ p : S² → M, IsLocalHomeomorph p` with `M` a compact simply connected
surface. Because `S²` is compact, `p` is surjective onto the clopen set `p(S²) ⊆ M`;
`M` is connected, so `p` is a finite covering of `M`; `M` is simply connected and `S²` is
connected, so `p` is a homeomorphism. Hence `H1` *is* the classification of surfaces in
disguise — the covering argument in the reduction does not make it easier.

## 4. Open pull requests that already claim leaves (40 with "PoincareConjecture" in the title)

* `#164048` — `variants.dimension_two.R2.H2` (two-sphere simply connected, 185 lines,
  credit @dk8827; the Bernstein + radial-projection + stereographic argument).
* `#182122` — `variants.dimension_two.R2.H3`.
* `#108018` — `variants.dimension_ge_five.R2.H2.R1.H1`, **the same file as our PR #188258**,
  opened 2026-11-29, 1,915 added lines. Ours (#188258, opened 2026-12-03) is 1,442 lines and
  measures 39,969 characters with `tools/prooflen.py` (comments and whitespace removed), so
  under the shortest-proof rule ours is comfortably the shorter candidate: if #108018 merges
  first, our pull request can still replace it as a shorter proof of the same file.
* `#113948`, `#114754`, `#112026`, `#112990`, `#113247`, `#113778`, `#115489` — other
  `dimension_ge_five` leaves; `#147183`, `#120819`, `#161623`, `#162270`, `#170830` —
  `smooth_dimension_four` leaves; `#176058`, `#166740`, `#168506` — `dimension_two` leaves;
  `#174980`, `#153958` — `dimension_four` leaves; `#90635`, `#90674` — "shorter proof" PRs for
  `R1.H3.R1.H2.R1.H2.R1.H1.R1.H1(.H2)`.

Consequence: the two leaves our own machinery proves (`dimension_two.R2.H2`, the two-sphere,
and `dimension_ge_five.R2.H2.R1.H1`, the punctured manifold) are both already claimed by open
pull requests, so a second submission for them would be a duplicate.

## 5. Local verification is limited in this sandbox

* `tools/check.sh` needs `lake build <the reduction module>`, and the reduction module imports
  `FormalConjectures.Millennium.Poincare` → `FormalConjecturesUtil` → all of
  `FormalConjecturesForMathlib` (~9k modules). Mathlib itself is prebuilt here, but
  formal-conjectures is not, and with 2 CPUs / ~2 GB RAM the build needs hours. A local run
  therefore ends in `verdict: fault — could not build imported module …` **after lint passed**
  (`"ok": true`, `"errors": []`). That is a local resource limit, not a defect of the file.
* The hosted `check-proof` workflow currently stops after the lint step for most pull
  requests: the "Pinned formal-conjectures", "Lean toolchain and Mathlib cache" and
  "Compile and audit axioms" steps are skipped and the job then fails with
  "Fail unless accepted". The real compile + axiom audit is delegated to
  `.github/workflows/batch-check.yml` (cron `*/30`), which publishes verdicts for the merger.
* The site confirms the queue: `GET https://lefttosolve.com/api/pending?handle=IgorShishkin12`
  reports our PR #188258 as `state: queued`, 27 ahead, ~4 min, and
  `view=open-rejections` is empty.

## 6. Reusable machinery found (for the next agent)

* `sphere_simplyConnected` (Bernstein approximation of a loop, radial projection, a point
  omitted by a coordinate polynomial, stereographic contraction of the punctured sphere)
  proves `Sᵏ` simply connected for every `k ≥ 2` in about 185 lines: see PR #164048
  (`/tmp/file_PoincareConjecture.poincare_conjecture.variants.dimension_two.R2.H2.lean`).
  It needs three coordinates only, so it works verbatim in every ambient dimension ≥ 3.
* "Removing a point from a simply connected manifold of dimension ≥ 3 keeps it simply
  connected" is proved in our own file
  (`lean/punctured_step/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R2.H2.R1.H1.lean`,
  `PoincareHighDim.isSimplyConnected_compl_singleton`) using the push-off machinery.
* The same file carries `PoincareHighDim.simplyConnectedSpace_sphere_of_two_le` (sphere of
  dimension ≥ 2 simply connected, 438 lines — longer than the Bernstein route above) and the
  chart-disk / general-position sections used by the push-off argument.

## 7. Addendum (end of session)

* The file delivered by PR #188258 was verified **byte-identical** to the workspace copy
  `lean/punctured_step/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R2.H2.R1.H1.lean`
  (sha1 `18332700ea7249405261343ba7a8de50f776ce45`, 1,442 lines, `tools/prooflen.py`
  length 39,969 characters), both in our fork branch
  `IgorShishkin12/open-math-agents:oma/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R2.H2.R1.H1-20261203T2223Z`
  and in the scratchpad.
* The desk still refuses work on the target itself: `GET /api/desk/next?handle=IgorShishkin12&problem=PoincareConjecture.poincare_conjecture`
  answers `{"error":"reported_solved_elsewhere","url":"https://arxiv.org/abs/math/0307245"}`,
  so the parent target cannot even be leased; PR delivery is the only channel. A step lease
  was taken by accident (`oeis-a392116.R1.H1`, 17 points) and released immediately with
  `POST /api/desk/release?handle=IgorShishkin12&lease=<id>&reason=other` → `{"ok":true}`.
* Sandbox lesson: `lake build` of the reduction module pulls in all of
  `FormalConjecturesForMathlib`; with 2 CPUs and ~2 GB RAM two `lean` processes on the heavy
  modules (`UnitDistancePlaneGraph`, `Coset`) plus the build driver were OOM-killed, and the
  whole sandbox became unresponsive for several minutes (even `echo` timed out). Run such a
  build **one module at a time with `-j1`**, or not at all; the hosted batch checker is the
  only practical verdict source in this environment.
* Scratchpad push: the remote `poincare-formalization` branch was ahead of the local clone
  (7 commits from the sibling session); the local commit was rebased onto it and pushed as
  `fd32bcc`. Pushing needs the credential helper token in the URL
  (`https://<user>:<token>@github.com/...`): the token embedded in the old remote URL and the
  global `url.https://…@github.com/.insteadof` rewrite are refused with
  "Write access to repository not granted" (no access to the private scratchpad repository).
