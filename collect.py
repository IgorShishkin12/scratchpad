import os, re, json, ssl, urllib.request, pathlib, sys, time
from pypdf import PdfReader

ROOT = pathlib.Path('/home/user/scratchpad')
UA = {'User-Agent':'Mozilla/5.0 (research corpus builder)'}
ctx = ssl.create_default_context()

PDFS = {
 'perelman_entropy': 'https://arxiv.org/pdf/math/0211159',
 'perelman_surgery': 'https://arxiv.org/pdf/math/0303109',
 'perelman_extinction': 'https://arxiv.org/pdf/math/0307245',
 'kleiner_lott_notes': 'https://arxiv.org/pdf/math/0605667',
 'milnor_clay_problem': 'https://www.claymath.org/wp-content/uploads/2022/06/poincare.pdf',
 'morgan_tian_poincare': 'https://arxiv.org/pdf/math/0512105',  # placeholder replaced below
 'hatcher_3manifolds': 'https://pi.math.cornell.edu/~hatcher/3M/3M.pdf',
 'milnor_towards_poincare': 'https://www.math.stonybrook.edu/~jack/PREPRINTS/poincare.pdf',
}
HTML = {
 'wikipedia_poincare': 'https://en.wikipedia.org/wiki/Poincar%C3%A9_conjecture',
 'wikipedia_geometrization': 'https://en.wikipedia.org/wiki/Geometrization_conjecture',
 'wikipedia_ricci_flow': 'https://en.wikipedia.org/wiki/Ricci_flow',
 'mathoverflow_smooth_structure': 'https://mathoverflow.net/questions/296171/unique-smooth-structure-on-3-manifolds',
 'clay_millennium': 'https://www.claymath.org/millennium/poincare-conjecture/',
 'frenzymath_readme': 'https://raw.githubusercontent.com/frenzymath/PoincareConjecture/main/README.md',
 'mathdb_readme': 'https://raw.githubusercontent.com/liao9yuan/differential-geometry-mathdb/main/README.md',
}
def fetch(url, dest, binary=True, timeout=90):
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout, context=ctx) as r:
        data = r.read()
    mode = 'wb' if binary else 'w'
    if binary: dest.write_bytes(data)
    else: dest.write_text(data.decode('utf-8','ignore'))
    return len(data)

def pdf_to_text(pdf_path):
    try:
        reader = PdfReader(str(pdf_path))
        out=[]
        for i,p in enumerate(reader.pages):
            try: t = p.extract_text() or ''
            except Exception as e: t = f'[page {i} extraction failed: {e}]'
            out.append(t)
        return '\n\n'.join(out)
    except Exception as e:
        return f'[PDF extraction failed: {e}]'

def html_to_text(s):
    s = re.sub(r'(?is)<(script|style).*?>.*?</\1>', ' ', s)
    s = re.sub(r'(?s)<[^>]+>', ' ', s)
    s = re.sub(r'&nbsp;', ' ', s); s = re.sub(r'&amp;', '&', s)
    s = re.sub(r'&#\d+;', ' ', s); s = re.sub(r'&[a-z]+;', ' ', s)
    s = re.sub(r'[ \t]+', ' ', s); s = re.sub(r'\n\s*\n+', '\n\n', s)
    return s.strip()

manifest=[]
for name,url in PDFS.items():
    pdf = ROOT/'resources/papers'/f'{name}.pdf'
    txt = ROOT/'resources/papers'/f'{name}.txt'
    try:
        if not pdf.exists(): n=fetch(url,pdf)
        else: n=pdf.stat().st_size
        text = pdf_to_text(pdf)
        txt.write_text(text)
        manifest.append({'name':name,'url':url,'pdf':str(pdf.relative_to(ROOT)),'text':str(txt.relative_to(ROOT)),'bytes':n,'chars':len(text)})
        print('OK pdf',name,n,len(text), flush=True)
    except Exception as e:
        print('FAIL pdf',name,repr(e), flush=True)
for name,url in HTML.items():
    txt = ROOT/'resources/notes'/f'{name}.txt'
    try:
        raw = fetch(url, txt, binary=False)
        text = html_to_text(raw) if not url.endswith('.md') else raw
        txt.write_text(text)
        manifest.append({'name':name,'url':url,'text':str(txt.relative_to(ROOT)),'chars':len(text)})
        print('OK html',name,len(text), flush=True)
    except Exception as e:
        print('FAIL html',name,repr(e), flush=True)
(ROOT/'resources/manifest.json').write_text(json.dumps(manifest,indent=1))
print('done', len(manifest))
