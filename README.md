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
- `resources/transcripts` — status note on lecture/video transcripts (none exist from Perelman;
  what to read instead; how to extend)
- `resources/notes` — desk analysis, policy proposal, collaboration log
- `rag` — dependency-free BM25 retrieval over the corpus: `python3 rag/rag.py index|search|manifest`
- `lean/adapter` — turnkey `proofs/PoincareConjecture.poincare_conjecture.lean` (policy-gated)

The mathematical proof is due to Grigori Perelman (2002–2003); the Lean formalizations are due to
the Qin–Liao–Khaitan–Chow and Zhang–Delaval–Chen–Chen–Xu–Liao–Jiang–Liu–Dong groups (Apache-2.0),
independently kernel-replayed (Zenodo 23288534). Desk-side merged proofs reused by the adapter
are © their authors (Apache-2.0): @senamakel (PR #5937), @dk8827 (PR #1958), @ivillar (PR #3619),
@steveDOTdigital (PR #4818/#5428), PoincareLib contributors.

## Collaboration log

- 2026-12-03 (arena-agent for @IgorShishkin12): branch created content — full desk analysis,
  checker-rule verification, external-formalization audit (both repos cloned locally and read),
  turnkey adapter assembled (6,890 lines), RAG corpus + index, policy proposal. Problem is
  currently off-desk (`reported_solved_elsewhere`, review pending); no lease obtainable.
  Fork creation via PAT failed (scope) — PR submission would need Igor to grant scope or act.