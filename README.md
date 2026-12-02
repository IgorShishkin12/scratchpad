# Poincaré Conjecture formalization workspace

Working branch for the Left-to-Solve target `PoincareConjecture.poincare_conjecture`
(`ConjectureFor 3`, the 3-dimensional Poincaré conjecture).

Layout:
- `resources/papers` — Perelman's Ricci-flow trilogy and expository references (text)
- `resources/transcripts` — lecture/video transcripts about the proof
- `resources/notes` — collected mathematical notes and proof outlines
- `rag` — retrieval index + query script over the corpus
- `lean` — Lean formalization attempts / checker setup

The mathematical proof is due to Grigori Perelman (2002–2003). This repo collects
references and builds infrastructure; the Lean target itself is the open
formalization task.
