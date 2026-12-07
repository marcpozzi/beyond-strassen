"""Bounded first-gate restriction screen for H5; no bound14 claim."""
from pathlib import Path
from collections import Counter
import hashlib,json,subprocess,time

ROOT=Path(__file__).resolve().parents[1]

def mm(a,b):
 return sum((sum(((a>>(3*i+k))&1)*((b>>(3*k+j))&1) for k in range(3))%2)<<(3*i+j) for i in range(3) for j in range(3))

def rank(a):
 pivots={}
 for i in range(3):
  value=(a>>(3*i))&7
  while value:
   pivot=value.bit_length()-1
   if pivot in pivots:value^=pivots[pivot]
   else:pivots[pivot]=value;break
 return len(pivots)

def run():
 start=time.monotonic()
 cycle,invcycle,shear,ident=98,140,275,273
 assert mm(cycle,invcycle)==ident and mm(shear,shear)==ident
 right=[[mm(x,s) for x in range(512)] for s in [invcycle,shear]]
 left=[[mm(s,x) for x in range(512)] for s in [cycle,shear]]
 owner=[-1]*(1<<18);orbits=[]
 for rep in range(1,1<<18):
  if owner[rep]>=0:continue
  oid=len(orbits);queue=[rep];owner[rep]=oid
  for x in queue:
   a,b=x&511,x>>9
   for g in range(2):
    y=right[g][a]|(left[g][b]<<9)
    if owner[y]<0:owner[y]=oid;queue.append(y)
    else:assert owner[y]==oid
  orbits.append(dict(normal=rep,size=len(queue),rank_A=rank(rep&511),rank_B=rank(rep>>9)))
 assert sum(o['size'] for o in orbits)==(1<<18)-1
 print('inner_GL_orbits',len(orbits),flush=True)
 raw=subprocess.check_output(['/private/tmp/five-output-restrict'],input='\n'.join(str(o['normal']) for o in orbits)+'\n',text=True)
 lines=raw.splitlines();assert len(lines)==len(orbits)
 for o,line in zip(orbits,lines):
  fields=dict(item.split('=') for item in line.split())
  assert int(fields['normal'])==o['normal']
  o['lower']=int(fields['lower']);assert int(fields['spaces'])==374
 assert all((o['lower']==13)==((o['rank_A'],o['rank_B']) in [(1,0),(0,1)]) for o in orbits)
 hist=Counter()
 for o in orbits:hist[o['lower']]+=o['size']
 bounds=[0 if i<0 else orbits[i]['lower'] for i in owner]
 surviving=None
 for x in range(1,1<<18):
  if bounds[x]>=13:continue
  for y in range(1,x):
   if bounds[y]<13 and bounds[x^y]<13:surviving=[x,y,x^y];break
  if surviving:break
 sources=['experiments/five_output_elimination_restrict.cpp','experiments/five_output_elimination_hyperplanes.py']
 result=dict(basis=[12,53,66,151,259],input_symmetry='inner GL3: (C,D)->(C S^-1,S D)',
             orbits=orbits,histogram=dict(hist),surviving_first_operand_plane=surviving,
             source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
             seconds=time.monotonic()-start,proof_status='exploratory exhaustive recurrence; no independent kernel certificate',
             proves_unrestricted_14=False)
 (ROOT/'certificates/five-output-elimination-hyperplanes.json').write_text(json.dumps(result,indent=2)+'\n')
 print('histogram',dict(hist),'surviving_operand_plane',surviving,'seconds',result['seconds'],flush=True)

if __name__=='__main__':
 if not __debug__:raise RuntimeError('Assertions are required; do not run Python -O.')
 run()
