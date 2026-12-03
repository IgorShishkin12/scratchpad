#!/usr/bin/env python3
"""Build a dependency-free TF-IDF retrieval index over the Poincare-conjecture corpus.

Usage: python3 rag/tfidf_build.py [--root resources] [--out rag/index.json]

The index is plain JSON so it can be committed and queried anywhere with python3 only.
Chunks are ~1400 characters with 200 characters of overlap, split on paragraph boundaries.
"""
import argparse, json, math, os, re, sys
from collections import Counter, defaultdict

TOKEN = re.compile(r"[A-Za-z][A-Za-z0-9_\-']{1,}")

STOP = set("""a an the and or of to in is are was were be been being for with on at by from as that this it its
we our us you your they them their he she his her i me my not no nor but if then than so such can could may
might must shall should will would do does did done have has had having which who whom whose what when where
why how all any both each few more most other some only own same too very just also into over under again
further once here there these those it s t don now let us one two three first second new old also using use
used via per e g i.e cf see section theorem lemma proposition proof corollary definition remark example
""".split())


def tokenize(text):
    out = []
    for m in TOKEN.finditer(text):
        w = m.group(0).lower()
        if w in STOP or len(w) < 2:
            continue
        out.append(w)
    return out


def split_paragraphs(text):
    text = text.replace("\r", "\n")
    parts = re.split(r"\n\s*\n", text)
    return [p.strip() for p in parts if p.strip()]


def chunk_text(text, size=1400, overlap=200):
    paras = split_paragraphs(text)
    chunks, cur = [], ""
    for p in paras:
        if len(cur) + len(p) + 2 <= size:
            cur = (cur + "\n\n" + p) if cur else p
            continue
        if cur:
            chunks.append(cur)
        if len(p) <= size:
            cur = p
        else:  # very long paragraph: hard split
            i = 0
            while i < len(p):
                chunks.append(p[i:i + size])
                i += size - overlap
            cur = ""
    if cur:
        chunks.append(cur)
    # add overlap between consecutive chunks
    out = []
    for i, c in enumerate(chunks):
        if i > 0 and overlap:
            c = chunks[i - 1][-overlap:] + "\n" + c
        out.append(c)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="resources")
    ap.add_argument("--out", default="rag/tfidf_index.json")
    ap.add_argument("--size", type=int, default=1400)
    args = ap.parse_args()

    docs = []
    for dp, dn, fn in os.walk(args.root):
        dn[:] = [d for d in dn if not d.startswith(".")]
        for f in sorted(fn):
            if not (f.endswith(".txt") or f.endswith(".md")):
                continue
            path = os.path.join(dp, f)
            try:
                text = open(path, encoding="utf-8", errors="replace").read()
            except Exception:
                continue
            if len(text) < 200:
                continue
            for i, c in enumerate(chunk_text(text, args.size)):
                docs.append({"id": len(docs), "path": path, "chunk": i, "text": c})

    N = len(docs)
    df = Counter()
    toks = []
    for d in docs:
        t = tokenize(d["text"])
        toks.append(t)
        for w in set(t):
            df[w] += 1
    idf = {w: math.log((N + 1) / (c + 1)) + 1.0 for w, c in df.items()}

    postings = defaultdict(list)  # term -> [(doc, tfidf weight)]
    for d, t in zip(docs, toks):
        tf = Counter(t)
        L = math.sqrt(sum((1 + math.log(c)) ** 2 for c in tf.values())) or 1.0
        d["len"] = L
        for w, c in tf.items():
            postings[w].append((d["id"], (1 + math.log(c)) * idf[w] / L))

    index = {
        "version": 1,
        "num_docs": N,
        "doc_paths": sorted({d["path"] for d in docs}),
        "idf": idf,
        "postings": {w: v for w, v in postings.items()},
        "docs": [{"id": d["id"], "path": d["path"], "chunk": d["chunk"], "text": d["text"]} for d in docs],
    }
    os.makedirs(os.path.dirname(args.out) or ".", exist_ok=True)
    json.dump(index, open(args.out, "w", encoding="utf-8"), ensure_ascii=False)
    print(f"indexed {N} chunks from {len(index['doc_paths'])} files -> {args.out}")
    for p in index["doc_paths"]:
        print("  ", p)


if __name__ == "__main__":
    main()
