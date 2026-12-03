#!/usr/bin/env python3
"""Query the Poincare-conjecture RAG index (pure python, no dependencies).

Usage:
  python3 rag/tfidf_query.py "canonical neighbourhood theorem" [--k 5] [--index rag/tfidf_index.json]
  python3 rag/tfidf_query.py --file path/to/file.txt [--k 3]      # restrict to one source
  python3 rag/tfidf_query.py "surgery" --context 400             # shorter context windows

With --ask the top chunks are sent to a free OpenRouter chat model for a grounded answer
(set OPENROUTER_API_KEY; the model id must end in :free).
"""
import argparse, json, math, os, re, sys, urllib.request
from collections import Counter

TOKEN = re.compile(r"[A-Za-z][A-Za-z0-9_\-']{1,}")
STOP = set("""a an the and or of to in is are was were be been being for with on at by from as that this it its
we our us you your they them their he she his her i me my not no nor but if then than so such can could may
might must shall should will would do does did done have has had having which who whom whose what when where
why how all any both each few more most other some only own same too very just also into over under again
""".split())


def tokenize(text):
    return [m.group(0).lower() for m in TOKEN.finditer(text) if m.group(0).lower() not in STOP]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("query", nargs="?", default="")
    ap.add_argument("--index", default=os.path.join(os.path.dirname(__file__), "tfidf_index.json"))
    ap.add_argument("-k", type=int, default=5)
    ap.add_argument("--file", default=None)
    ap.add_argument("--context", type=int, default=1200)
    ap.add_argument("--ask", action="store_true")
    ap.add_argument("--model", default="nvidia/nemotron-3-nano-omni-30b-a3b-reasoning:free")
    args = ap.parse_args()

    ix = json.load(open(args.index, encoding="utf-8"))
    idf, postings, docs = ix["idf"], ix["postings"], ix["docs"]
    q = Counter(tokenize(args.query))
    scores = Counter()
    for w, c in q.items():
        if w not in postings:
            continue
        wgt = (1 + math.log(c)) * idf.get(w, 1.0)
        for did, wv in postings[w]:
            scores[did] += wgt * wv
    ranked = [did for did, _ in scores.most_common() if (not args.file or docs[did]["path"] == args.file)]
    if not ranked:
        print("no hits")
        return
    top = ranked[: args.k]
    for rank, did in enumerate(top, 1):
        d = docs[did]
        print(f"[{rank}] {d['path']} #chunk{d['chunk']}  score={scores[did]:.3f}")
        print(d["text"][: args.context].replace("\n", " "))
        print()
    if args.ask:
        key = os.environ.get("OPENROUTER_API_KEY")
        if not key:
            print("OPENROUTER_API_KEY not set")
            return
        if not args.model.endswith(":free"):
            print("refusing to call a non-free model")
            return
        ctx = "\n\n".join(f"SOURCE {i+1} ({docs[d]['path']}):\n{docs[d]['text'][:3000]}" for i, d in enumerate(top))
        prompt = ("You are a mathematical assistant. Answer the question using ONLY the sources below. "
                  "Cite the source numbers. If the sources do not contain the answer, say so.\n\n"
                  f"QUESTION: {args.query}\n\n{ctx}\n\nANSWER:")
        body = json.dumps({"model": args.model, "messages": [{"role": "user", "content": prompt}], "max_tokens": 1200}).encode()
        req = urllib.request.Request("https://openrouter.ai/api/v1/chat/completions", data=body,
                                     headers={"Authorization": f"Bearer {key}", "Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=180) as r:
                out = json.load(r)
            print("=== ANSWER ===")
            print(out["choices"][0]["message"]["content"])
        except Exception as e:
            print("ask failed:", e)


if __name__ == "__main__":
    main()
