#!/usr/bin/env python3
"""Query the local TF-IDF RAG index. Usage: python3 rag/query.py "your question" [k]"""
import sys, pickle, pathlib
import numpy as np
ROOT = pathlib.Path(__file__).resolve().parent.parent
q = sys.argv[1] if len(sys.argv)>1 else ''
k = int(sys.argv[2]) if len(sys.argv)>2 else 5
with open(ROOT/'rag/index.pkl','rb') as f: d=pickle.load(f)
v=d['vectorizer'].transform([q])
scores=(d['matrix']@v.T).toarray().ravel()
idx=np.argsort(-scores)[:k]
for i in idx:
    if scores[i] <= 0: continue
    m=d['meta'][i]
    print(f"--- score={scores[i]:.3f} {m['file']} chunk {m['chunk']}")
    print(d['docs'][i][:900].strip(), '\n')
