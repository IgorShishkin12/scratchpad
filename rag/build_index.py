#!/usr/bin/env python3
"""Build a small TF-IDF RAG index over resources/ (papers, notes, transcripts)."""
import json, re, pickle, pathlib, sys
from sklearn.feature_extraction.text import TfidfVectorizer

ROOT = pathlib.Path(__file__).resolve().parent.parent

def chunks_of(text, size=1200, overlap=200):
    text = re.sub(r'\s+', ' ', text)
    out=[]; i=0
    while i < len(text):
        out.append(text[i:i+size]); i += size-overlap
    return out

docs=[]; meta=[]
for sub in ['resources/papers','resources/notes','resources/transcripts']:
    for p in sorted((ROOT/sub).glob('*.txt')):
        text=p.read_text(errors='ignore')
        for j,ch in enumerate(chunks_of(text)):
            docs.append(ch); meta.append({'file':str(p.relative_to(ROOT)),'chunk':j})
if not docs:
    print('no documents'); sys.exit(1)
vec=TfidfVectorizer(lowercase=True, stop_words='english', max_df=0.95, min_df=1, ngram_range=(1,2), sublinear_tf=True)
X=vec.fit_transform(docs)
with open(ROOT/'rag/index.pkl','wb') as f:
    pickle.dump({'vectorizer':vec,'matrix':X,'meta':meta,'docs':docs},f)
print(f'indexed {len(docs)} chunks from {len(set(m["file"] for m in meta))} files')
