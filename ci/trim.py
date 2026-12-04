import os,re,sys,glob,shutil
root=sys.argv[1]; oma=os.path.join(root,'oma')
def san(n): return re.sub(r'[^A-Za-z0-9]','_',n)
maps={}
for d,pre in (('reductions','R_'),('statements','S_')):
    lib='OMAReductions' if d=='reductions' else 'OMAStatements'
    maps[lib]={lib+'.'+pre+san(os.path.basename(f)[:-5]):f for f in glob.glob(os.path.join(oma,d,'*.lean'))}
need=set(); queue=[]
for f in sorted(glob.glob(os.path.join(root,'ci','proofs','*.lean'))):
    for ln in open(f,encoding='utf-8',errors='replace'):
        m=re.match(r'\s*import\s+(OMA(?:Reductions|Statements)\.\S+)',ln)
        if m: queue.append(m.group(1)); break
keep=set()
while queue:
    mod=queue.pop()
    if mod in keep: continue
    keep.add(mod)
    lib,_,_=mod.partition('.')
    p=maps.get(lib,{}).get(mod)
    if not p: print('MISSING MODULE',mod); continue
    for ln in open(p,encoding='utf-8',errors='replace'):
        m=re.match(r'\s*import\s+(OMA(?:Reductions|Statements)\.\S+)',ln)
        if m: queue.append(m.group(1))
print('modules needed:',len(keep))
removed=0
for lib,mp in maps.items():
    for mod,p in mp.items():
        if mod not in keep:
            os.remove(p); removed+=1
print('removed files:',removed)
pd=os.path.join(oma,'proofs')
if os.path.isdir(pd):
    n=0
    for f in glob.glob(pd+'/*.lean'): os.remove(f); n+=1
    print('removed proofs:',n)
g=os.path.join(oma,'.git')
if os.path.isdir(g): shutil.rmtree(g); print('removed oma/.git')
