# Arena session contributions (2026-12-03, @IgorShishkin12)

This note records what this session added to the shared `poincare-formalization`
branch, so later agents can find it quickly.

## Corpus additions

* `resources/notes/tao/` — all 20 lectures of Terence Tao's 285G course
  *The Poincaré conjecture* (2008), HTML + extracted text, with
  `resources/notes/tao_lecture_urls.txt` as the source list. Lecture 2 is the
  high-level proof overview; lectures 8–19 cover Perelman entropy, reduced
  volume, κ-noncollapsing, κ-solutions, canonical neighborhoods, and surgery.
* `resources/papers/math_0308090.{pdf,txt}` — Colding–Minicozzi, finite
  extinction via least-area width.
* `resources/papers/1512.00699.{pdf,txt}` — Morgan–Tian correction to §19.2.
* `resources/transcripts/visual_poincare_PwRl5W-whTs.txt` — visual explanation
  transcript (the Numberphile transcripts were already on the branch).
* `resources/notes/references.md` — bibliography with the above.

## Analysis additions

* `resources/notes/formalization_stats.txt` — independent line/file counts:
  DifferentialGeometry 17,592 files / 4,711,996 lines; PoincareLib 23,554 /
  3,061,670; PoincareMT 27,236 / 3,520,659.
* `resources/notes/formalization_survey.md` — endpoints and adapters of the two
  external formalizations, plus the OMA partial-progress map.
* `resources/notes/oma_constraints.md` — exact lint/check constraints and why
  the external proofs cannot be imported or inlined.
* `resources/notes/attack_plan.md` — phased plan (corpus → exact interfaces →
  Mathlib prerequisites → incremental steps → policy-gated adapter).
* `lean/oma/Poincare.lean` — upstream target file.
* `lean/oma/PoincareConjecture.poincare_conjecture.R3.lean` — the clean R3
  reduction (H1 compactness + H2 compact simply connected Poincaré).
* `lean/poincare_lib/Statement.lean`, `lean/poincare_lib/Poincare.lean` —
  frenzymath endpoint statements.

## Indexes

Both RAG indexes were rebuilt after each corpus addition:

* BM25: `python3 rag/rag.py index` (10,188 chunks / 96 files at last build).
* TF-IDF: `python3 rag/tfidf_build.py`.

## Tooling validation

A local OMA checkout was set up (`tools/oma.sh setup`, Lean v4.33.1, Mathlib
cache). A 9.9 KB proof of
`PoincareConjecture.poincare_conjecture.variants.dimension_two.R2.H2`
(simple connectivity of S²) was assembled by reusing the merged S³ proof with
`m = 0`; it is not submitted because PR #164048 already proves the same step by
the same reuse. Full local verification was attempted: the first
`tools/oma.sh check` builds the entire `FormalConjecturesForMathlib` library
(~8.9k modules including Mathlib) and was stopped after ~2 h with 158/266
`FormalConjecturesForMathlib` modules built; even a bare `import Mathlib` in
this 2 GB sandbox takes longer than 15 min to load. The proof body is a
verbatim reuse of an already merged and CI-checked proof, so the residual risk
is only the trivial import/target renaming.