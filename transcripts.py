from youtube_transcript_api import YouTubeTranscriptApi
from pathlib import Path
import json, re
ROOT=Path('/home/user/scratchpad/resources/transcripts')
vids={
 'PwRl5W-whTs':'Poincare Conjecture and Ricci Flow - A Million Dollar Problem in Topology',
 'hwOCqA9Xw6A':'Ricci Flow - Numberphile',
 'GItmC9lxeco':'Poincare Conjecture - Numberphile',
 'aDRGEgqX50M':'Terence Tao on Grigori Perelman solving Poincare Conjecture',
 'lVdCRn5heN0':'Hamiltons Ricci flow - Yu Li',
 '_xvohI5bDRo':'Bruce Kleiner - Ricci flow after Perelman',
 '95ivVTtQkQQ':'MDLS 2022 - Ricci Flow and Geometrization - Gang Tian',
 'ImIQP9szMGs':'John Morgan - Introduction to Riemannian geometry curvature and Ricci flow',
}
api=YouTubeTranscriptApi()
out=[]
for vid,title in vids.items():
    try:
        tl=api.list(vid)
        try: t=tl.find_transcript(['en'])
        except Exception: t=next(iter(tl))
        data=t.fetch()
        text=' '.join(getattr(s,'text',None) or s['text'] for s in data)
        text=re.sub(r'\s+',' ',text)
        p=ROOT/f'{vid}.txt'
        p.write_text(f'# {title}\n# https://www.youtube.com/watch?v={vid}\n\n{text}\n')
        out.append({'id':vid,'title':title,'chars':len(text),'file':str(p.relative_to(ROOT.parent.parent))})
        print('OK',vid,len(text),flush=True)
    except Exception as e:
        print('FAIL',vid,type(e).__name__,str(e)[:200],flush=True)
(ROOT/'index.json').write_text(json.dumps(out,indent=1))
