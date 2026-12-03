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

## LLM answers over the corpus (optional)

`rag/ask.py` retrieves with the BM25 index and asks an OpenRouter model, refusing any
model id that does not end in `:free`:

```
OPENROUTER_API_KEY=... python3 rag/ask.py "your question" -k 8 --save resources/notes/answer.md
```

Default model: `nvidia/nemotron-3-ultra-550b-a55b:free` (verified working 2026-12-03;
`google/gemma-4-31b-it:free` returned HTTP 429 on this key). The retrieved chunks are
printed with the answer so citations can be audited. `resources/notes/rag_briefing.md`
is a sample briefing on the two external formalizations and the desk's import policy.
