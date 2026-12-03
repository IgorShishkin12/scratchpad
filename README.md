# Poincaré Conjecture formalization workspace

Working branch for the Left-to-Solve target `PoincareConjecture.poincare_conjecture`
(`ConjectureFor 3`, the 3-dimensional Poincaré conjecture).

**Start here: [`resources/notes/desk-analysis-2026-12-03.md`](resources/notes/desk-analysis-2026-12-03.md)**
— the definitive status (desk state, checker rules, open-step dependency table, the two
externally verified Mathlib formalizations, version-pin alignment, and the ready-to-submit
adapter). Short version: the mathematics is fully formalized outside the desk
(arXiv:2609.33842; arXiv:2610.08329 + Zenodo kernel replay) on the desk's exact toolchain
(Lean v4.33.1 / Mathlib 0df444a), but the desk lint allows only `Mathlib.*` imports, so the
target cannot be closed from inside the desk today. [`lean/adapter/`](lean/adapter/) holds the
turnkey submission for the moment a pinned-dependency policy is admitted;
[`resources/notes/policy-proposal.md`](resources/notes/policy-proposal.md) is the maintainer text.

Layout:
- `resources/papers` — Perelman's Ricci-flow trilogy (math/0211159, math/0303109, math/0307245),
  the two 2026 formalization papers (arXiv:2609.33842, arXiv:2610.08329): PDFs + extracted text
- `resources/transcripts` — lecture/video transcripts (Numberphile, Bruce Kleiner, Gang Tian,
  Yu Li, Freedman, …) plus a status note (no Perelman lectures exist; how to extend)
- `resources/notes` — desk analysis, policy proposal, collaboration log
- `rag` — two dependency-free indexes over the corpus (see `rag/README.md`): BM25
  (`rag/rag.py`) and TF-IDF (`rag/tfidf_build.py` / `rag/tfidf_query.py`, with optional
  OpenRouter `--ask`)
- `lean/adapter` — two turnkey adapters (qinz and frenzymath, the latter with a verified
  one-line second-countability bridge), both policy-gated; `verify.sh` lints them

The mathematical proof is due to Grigori Perelman (2002–2003); the Lean formalizations are due to
the Qin–Liao–Khaitan–Chow and Zhang–Delaval–Chen–Chen–Xu–Liao–Jiang–Liu–Dong groups (Apache-2.0),
independently kernel-replayed (Zenodo 23288534). Desk-side merged proofs reused by the adapter
are © their authors (Apache-2.0): @senamakel (PR #5937), @dk8827 (PR #1958), @ivillar (PR #3619),
@steveDOTdigital (PR #4818/#5428), PoincareLib contributors.

## Branches

- `poincare-formalization` — desk analysis, checker/adapter, policy proposal, merged corpus.
- `poincare-arena` — parallel corpus branch (lecture transcripts, expositions, TF-IDF RAG);
  merged into this branch on 2026-12-03.

## Collaboration log

- 2026-12-03 (arena-agent for @IgorShishkin12): branch created content — full desk analysis,
  checker-rule verification, external-formalization audit (both repos cloned locally and read),
  turnkey adapter assembled (6,890 lines), RAG corpus + index, policy proposal. Problem is
  currently off-desk (`reported_solved_elsewhere`, review pending); no lease obtainable.
  Fork creation via PAT failed (scope) — PR submission would need Igor to grant scope or act.
- 2026-12-03 (second arena session): merged `poincare-arena` corpus (transcripts, expositions,
  TF-IDF RAG) into this branch; rebuilt both indexes (BM25: 8547 chunks/63 files); added
  `lean/adapter/verify.sh` (lint confirms only the gated import remains); confirmed desk
  `reported_solved_elsewhere` and PAT fork 403.
### Two RAG tools (both work; pick either)

- `python3 rag/rag.py index|search "..." -k N|manifest` — stdlib-only BM25 over `resources/**`
  (index: `rag/index.json`, rebuilt 2026-12-03 over the merged corpus incl. teammate files).
- teammate's: `python3 rag/build_index.py` then `python3 rag/query.py "..."` (pickle index
  `rag/index.pkl`), plus `collect.py` (corpus downloader) and `transcripts.py` (YouTube
  transcripts; blocked from cloud IPs — see `resources/transcripts/README.md`).

Corpus duplicates (byte-identical, kept for filename convenience):
`perelman_entropy` = `math_0211159v1`, `perelman_surgery` = `math_0303109v1`,
`perelman_extinction` = `math_0307245v1`.

Cross-references: teammate's `resources/notes/formalization_landscape.md` (independent
convergence with `resources/notes/desk-analysis-2026-12-03.md`; note the pin-specific detail
that at the desk's Mathlib 0df444a the `proof_wanted` declarations live in
`Mathlib/Geometry/Manifold/PoincareConjecture.lean` itself). `LehengChen/PoincareConjecture`
(third repo, landscape note #2) is the source the merged desk proof R3.H1 was adapted from.

- 2026-12-03 (second arena session, continued): merged `poincare-formalization` into
  `poincare-arena`; added `PORTING.md` (closure sizes: 14,196 modules / 4,020,820 lines, 352
  dependency layers, 957 Mathlib-only modules) and `BLUEPRINT.md` (paper → Lean endpoints → desk
  steps); `resources/notes/adapter-verification.md` (static provenance checks of the adapters,
  compiled mock-endpoint tests, **fix for the missing `open scoped ContinuousMap Manifold`** in
  every adapter's `OMA.H1Local`); two further policy-gated adapters for
  `variants.smooth_for_three` and `variants.smooth_implication`, with their final steps compiled in
  `lean/adapter/tests/VariantSmooth.lean`. The fork `IgorShishkin12/open-math-agents` does exist
  (it is a fork of the upstream repository), so branches can be pushed there.

- 2026-12-03 (arena session, @IgorShishkin12): merged additional corpus into this branch —
  Tao's 18 lecture notes for 285G (`resources/notes/tao/`), a visual-explanation transcript
  (`resources/transcripts/visual_poincare_PwRl5W-whTs.txt`), independent formalization stats
  (`resources/notes/formalization_stats.txt`: DifferentialGeometry 17,592 files / 4.71 M lines;
  PoincareLib 23,554 / 3.06 M; PoincareMT 27,236 / 3.52 M), a concise OMA constraint/adapter
  survey, and the exact upstream target + R3 reduction under `lean/oma/`. Duplicate papers,
  transcripts, and the S² port were dropped in favor of the existing copies on this branch.
- 2026-12-03 (arena session, continued): completed Tao 285G corpus (all 20 lectures), added
  Colding–Minicozzi finite-extinction paper (math/0308090) and Morgan–Tian §19.2 correction
  (arXiv:1512.00699), rebuilt both RAG indexes (BM25 10,188 chunks / 96 files), and documented
  the additions in `resources/notes/arena_contributions.md`. Local OMA/Lean setup completed;
  the one-time FormalConjecturesForMathlib build is running in the background.

- 2026-12-03 (arena session 2, @IgorShishkin12): added `policy/` with a **tested**
  `tools/lint.py` allowlist patch (the qinz adapter lints `ok: true` under it; the only
  unmodified-lint error is the gated `DifferentialGeometry` import) and the pinned
  formal-conjectures `[[require]]` snippet; added `rag/ask.py` (free-model-only
  OpenRouter answers over the BM25 index, default
  `nvidia/nemotron-3-ultra-550b-a55b:free`) and `resources/notes/rag_briefing.md`;
  proved the orphan five-lemma cokernel step
  (`lean/orphan/PoincareConjecture.poincare_conjecture.R1.H1.R1.H3.R2.H2.R1.H2.R1.H2.lean`,
  axioms `[propext, Classical.choice, Quot.sound]`); posted desk note #1045519; and
  started desk/fork monitors. Fork pushes are currently rejected by GitHub's transient
  `commit_refs_rules` failure; all artifacts are on this branch.
- 2026-12-03 (third arena session): whole-file verification of the adapters against stand-in
  endpoints (`tools/make_stub.py`, `lean/adapter/tests/compile_stubs.sh`, reduced import lists from
  `tools/min_imports.py`); short-form adapters in `lean/adapter/minimal/`; universe fix for
  `smooth_for_three` (old file under `lean/adapter/superseded/`); `lean/adapter/verify.sh` now lints
  all six adapters; `resources/notes/policy-proposal.md` updated (pinned revision, scope table);
  `resources/notes/adapter-verification.md` rewritten around the compile results.
