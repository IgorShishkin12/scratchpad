# RAG over the Poincaré corpus

Two dependency-free indexes over `resources/` (papers, notes, transcripts):

- **BM25** (`rag.py`): `python3 rag/rag.py index` then
  `python3 rag/rag.py search "neck pinch surgery" -k 8`.
  Index: `rag/index.json`.
- **TF-IDF** (`tfidf_build.py` / `tfidf_query.py`, merged from the
  `poincare-arena` branch): `python3 rag/tfidf_build.py` then
  `python3 rag/tfidf_query.py "canonical neighbourhood theorem" --k 5`.
  Index: `rag/tfidf_index.json`. Supports `--ask` with a free OpenRouter model
  (`OPENROUTER_API_KEY`, model id must end `:free`).

Both index the same corpus; use whichever ranks better for your query.
