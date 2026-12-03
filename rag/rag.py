#!/usr/bin/env python3
"""Minimal dependency-free RAG over the workspace corpus (BM25).

Usage:
  python3 rag/rag.py index                 # (re)build index into rag/index.json
  python3 rag/rag.py search "query words" [-k 8]
  python3 rag/rag.py doc <path-substring>  # list corpus files + sizes + sha256

Corpus: every .txt/.md under resources/ (recursively). Chunks: paragraphs merged to
~900 chars with 200-char overlap. Pure stdlib; index is a small JSON file.
"""
import hashlib
import json
import math
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RES = os.path.join(ROOT, "resources")
INDEX = os.path.join(ROOT, "rag", "index.json")
TOKEN = re.compile(r"[a-z0-9_\\']+")


def texts():
    for base, _dirs, files in os.walk(RES):
        for f in sorted(files):
            if f.endswith((".txt", ".md")):
                p = os.path.join(base, f)
                try:
                    yield os.path.relpath(p, ROOT), open(p, encoding="utf-8", errors="replace").read()
                except OSError:
                    pass


def chunk(s, size=900, overlap=200):
    paras = [p.strip() for p in re.split(r"\n\s*\n", s) if p.strip()]
    out, buf = [], ""
    for p in paras:
        if len(buf) + len(p) + 2 <= size:
            buf = (buf + "\n\n" + p) if buf else p
        else:
            if buf:
                out.append(buf)
            while len(p) > size:
                out.append(p[:size])
                p = p[size - overlap:]
            buf = p
    if buf:
        out.append(buf)
    return out


def toks(s):
    return TOKEN.findall(s.lower())


def build():
    docs = []
    for name, text in texts():
        for i, c in enumerate(chunk(text)):
            t = toks(c)
            if not t:
                continue
            docs.append({"file": name, "i": i, "t": c, "tf": {}})
            for w in t:
                docs[-1]["tf"][w] = docs[-1]["tf"].get(w, 0) + 1
    df = {}
    for d in docs:
        for w in set(d["tf"]):
            df[w] = df.get(w, 0) + 1
    N = len(docs)
    avgdl = sum(sum(d["tf"].values()) for d in docs) / max(N, 1)
    idf = {w: math.log(1 + (N - n + 0.5) / (n + 0.5)) for w, n in df.items()}
    json.dump({"docs": docs, "idf": idf, "avgdl": avgdl, "N": N}, open(INDEX, "w"))
    print(f"indexed {N} chunks from {len(set(d['file'] for d in docs))} files -> {INDEX}")


def search(q, k=8):
    idx = json.load(open(INDEX))
    qtf = {}
    for w in toks(q):
        qtf[w] = qtf.get(w, 0) + 1
    k1, b = 1.5, 0.75
    scores = []
    for d in idx["docs"]:
        s = 0.0
        dl = sum(d["tf"].values())
        for w, f in qtf.items():
            n = d["tf"].get(w)
            if n:
                s += idx["idf"].get(w, 0.0) * f * (n * (k1 + 1)) / (n + k1 * (1 - b + b * dl / idx["avgdl"]))
        if s > 0:
            scores.append((s, d))
    scores.sort(key=lambda x: -x[0])
    for s, d in scores[:k]:
        print(f"\n=== {d['file']}#{d['i']}  (bm25={s:.2f}) ===")
        print(d["t"][:1200])


def manifest():
    for name, text in texts():
        p = os.path.join(ROOT, name)
        h = hashlib.sha256(open(p, "rb").read()).hexdigest()[:16]
        print(f"{os.path.getsize(p):>9}  {h}  {name}")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "manifest"
    if cmd == "index":
        build()
    elif cmd == "search":
        args = sys.argv[2:]
        k = 8
        if "-k" in args:
            i = args.index("-k")
            k = int(args[i + 1])
            args = args[:i] + args[i + 2:]
        search(" ".join(args), k)
    elif cmd == "manifest":
        manifest()
    else:
        print(__doc__)