# Transcripts (videos / lectures / seminars)

Status 2026-12-03: **no Perelman video transcript exists to collect** — Perelman gave no public
lectures or seminars on the Ricci-flow/Poincaré work (he declined the Fields Medal 2006 and the
Clay prize 2005, and his only written record is the 2002–2003 arXiv trilogy, collected in
`../papers/`). Producing new transcripts from third-party videos is not possible in this
sandbox (no audio tooling, 2 GB RAM), and no free OpenRouter model was found that accepts video.

What exists instead, in priority order for understanding the proof:

1. Perelman's trilogy (in `../papers/`, text extracted):
   - math/0211159 — "The entropy formula for the Ricci flow and its geometric applications"
   - math/0303109 — "Ricci flow with surgery on three-manifolds"
   - math/0307245 — "Finite extinction time for the solutions to the Ricci flow on certain three-manifolds"
2. Expository accounts cited by both formalization papers:
   - Morgan–Tian, *Ricci Flow and the Poincaré Conjecture* (book; the blueprint frenzymath
     followed) + its correction sheet;
   - Kleiner–Lott, "Notes on Perelman's papers";
   - Qin–Liao–Khaitan–Chow arXiv:2609.33842 (in `../papers/`) — §2 "Mathematical route" is a
     compact map of the formalized argument (DeTurck short-time existence, Hamilton–Ivey
     pinching, Perelman noncollapsing, canonical neighborhood theorem, neck surgery,
     least-area widths / positiveFreeContractibleClass, controlled finite-time extinction);
   - Zhang et al. arXiv:2610.08329 (in `../papers/`) — the AI-assisted Morgan–Tian-following
     formalization, 2.8M lines, with verification methodology.
3. Known recorded talks by others (for future transcript work, e.g. via yt-dlp + a real
   transcription model run on a bigger machine): Kleiner's and Morgan's lecture series on
   Perelman's proof, CMP/ICM invited talks 2006, various "Perelman's proof" seminar reconstructions.

To extend this corpus: add `.txt`/`.md`/`.pdf` here or in `../papers/`, then run
`python3 ../../rag/rag.py index` (see `../../rag/README` below) — the indexer picks up any text
file under `resources/`.