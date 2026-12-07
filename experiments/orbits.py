from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from model import actions
group=list(actions())
assert len(set(group))==432
labels={}
for x in range(1,256):
    if x not in labels:
        labels.update(dict.fromkeys({g[x] for g in group},x))
seen=set()
planes=[]
for a in range(1,256):
    for b in range(a+1,256):
        if (a^b)<b or (a,b) in seen: continue
        orbit={tuple(sorted([g[a],g[b],g[a^b]]))[:2] for g in group}
        seen.update(orbit)
        planes.append([a,b,len(orbit),[labels[k] for k in (a,b,a^b)]])
assert len(seen)==10795
data=dict(hyperplanes={x:list(labels.values()).count(x) for x in sorted(set(labels.values()))},planes=planes)
Path('certificates/orbits.json').write_text(json.dumps(data,indent=1)+'\n')
print(len(planes),data['hyperplanes'])
