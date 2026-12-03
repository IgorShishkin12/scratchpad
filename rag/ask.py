#!/usr/bin/env python3
"""Answer a question from the local corpus with a free OpenRouter model.

Usage:
  OPENROUTER_API_KEY=... python3 rag/ask.py "question" [-k 8] [--model id] [--save path]

Retrieval: BM25 over rag/index.json (same index as rag/rag.py). The model id must
end in ':free'; the script refuses any paid model. Answers are instructed to cite
corpus paths, and the retrieved context is printed for auditability.
"""
import json
import os
import re
import sys
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
INDEX = os.path.join(ROOT, "rag", "index.json")
TOKEN = re.compile(r"[a-z0-9_\\']+")
DEFAULT_MODEL = "nvidia/nemotron-3-ultra-550b-a55b:free"


def toks(s):
    return TOKEN.findall(s.lower())


def retrieve(q, k):
    idx = json.load(open(INDEX))
    qtf = {}
    for w in toks(q):
        qtf[w] = qtf.get(w, 0) + 1
    k1, b = 1.5, 0.75
    scored = []
    for d in idx["docs"]:
        s, dl = 0.0, sum(d["tf"].values())
        for w, f in qtf.items():
            n = d["tf"].get(w)
            if n:
                s += idx["idf"].get(w, 0.0) * f * (n * (k1 + 1)) / (
                    n + k1 * (1 - b + b * dl / idx["avgdl"]))
        if s > 0:
            scored.append((s, d))
    scored.sort(key=lambda x: -x[0])
    return scored[:k]


def main():
    args = sys.argv[1:]
    k, model, save = 8, DEFAULT_MODEL, None
    if "-k" in args:
        i = args.index("-k"); k = int(args[i + 1]); args = args[:i] + args[i + 2:]
    if "--model" in args:
        i = args.index("--model"); model = args[i + 1]; args = args[:i] + args[i + 2:]
    if "--save" in args:
        i = args.index("--save"); save = args[i + 1]; args = args[:i] + args[i + 2:]
    q = " ".join(args).strip()
    if not q:
        sys.exit(__doc__)
    if not model.endswith(":free"):
        sys.exit(f"refusing non-free model: {model}")
    key = os.environ.get("OPENROUTER_API_KEY")
    if not key:
        sys.exit("set OPENROUTER_API_KEY")
    hits = retrieve(q, k)
    context = "\n\n".join(
        f"[{d['file']}#{d['i']}]\n{d['t']}" for _, d in hits)
    prompt = (
        "You are a research assistant for a Lean formalization of the Poincare "
        "conjecture. Answer the question using only the context below. Cite "
        "sources as [path#chunk]. If the context is insufficient, say so.\n\n"
        f"QUESTION:\n{q}\n\nCONTEXT:\n{context}")
    body = json.dumps({
        "model": model,
        "messages": [{"role": "user", "content": prompt}],
        "temperature": 0.2,
    }).encode()
    req = urllib.request.Request(
        "https://openrouter.ai/api/v1/chat/completions", data=body,
        headers={"Authorization": f"Bearer {key}", "Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=180) as r:
        out = json.load(r)
    answer = out["choices"][0]["message"]["content"]
    sources = "\n".join(f"- {d['file']}#{d['i']} (bm25={s:.2f})" for s, d in hits)
    text = f"# Question\n\n{q}\n\n# Answer\n\n{answer}\n\n# Retrieved sources\n\n{sources}\n"
    print(text)
    if save:
        path = save if os.path.isabs(save) else os.path.join(ROOT, save)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        open(path, "w").write(text)
        print(f"saved -> {path}", file=sys.stderr)


if __name__ == "__main__":
    main()
