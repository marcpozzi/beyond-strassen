"""Classify input hyperplanes of the trace projection and test the polar DP.

This does not claim circuit impossibility from a DP failure. The DP and orbit
census are exploratory and have no independent certificate yet.
"""
import json,subprocess,time
from collections import deque,Counter
from pathlib import Path

def mm(a,b):
 return sum((sum(((a>>(3*i+k))&1)*((b>>(3*k+j))&1) for k in range(3))%2)<<(3*i+j) for i in range(3) for j in range(3))
def tr(a):return sum(((a>>(3*i+j))&1)<<(3*j+i) for i in range(3) for j in range(3))
def rank(a):
 rows=[]
 for i in range(3):
  x=(a>>(3*i))&7
  for y in rows:x=min(x,x^y)
  if x:rows.append(x);rows.sort(reverse=True)
 return len(rows)
def orbits():
 ident=273; cycle=98; invcycle=140; shear=275
 assert mm(cycle,invcycle)==ident and mm(shear,shear)==ident
 ls=[[mm(s,x) for x in range(512)] for s in [cycle,shear]]
 rs=[[mm(x,s) for x in range(512)] for s in [invcycle,shear]]
 trans=[tr(x) for x in range(512)]
 owner=[-1]*(1<<18); out=[]
 for rep in range(1,1<<18):
  if owner[rep]>=0:continue
  oid=len(out);owner[rep]=oid;queue=[rep]
  for x in queue:
   a,b=x&511,x>>9
   images=[ls[g][a]|(rs[g][b]<<9) for g in range(2)]+[rs[g][a]|(ls[g][b]<<9) for g in range(2)]+[trans[b]|(trans[a]<<9)]
   for y in images:
    if owner[y]<0:owner[y]=oid;queue.append(y)
    else:assert owner[y]==oid
  out.append(dict(normal=rep,size=len(queue),rank_A=rank(rep&511),rank_B=rank(rep>>9)))
 return out,owner
if __name__=='__main__':
 t=time.monotonic();out,owner=orbits();print('orbits',len(out),flush=True)
 for r in out:
  line=subprocess.check_output(['/private/tmp/bs-three18-restrict',str(r['normal'])],text=True).strip()
  r['lower']=int(line.split('lower=')[1].split()[0]);r['raw']=line
  print(r,flush=True)
 hist=Counter();
 for r in out:hist[r['lower']]+=r['size']
 # A first AND can have a 2-dimensional affine operand span. A plane all of
 # whose normals have DP bound15 survives this necessary-condition screen.
 bounds=[0 if x<0 else out[x]['lower'] for x in owner]
 bad_plane=None
 for x in range(1,1<<18):
  if bounds[x]>=16:continue
  for y in range(1,x):
   if bounds[y]<16 and bounds[x^y]<16:bad_plane=[x,y,x^y];break
  if bad_plane:break
 result=dict(orbits=out,histogram=dict(hist),surviving_operand_plane=bad_plane,seconds=time.monotonic()-t,proof_status='exploratory, no independent certificate')
 Path('certificates/three-by-three-18-first-gate.json').write_text(json.dumps(result,indent=2)+'\n')
 print(result['histogram'],bad_plane,flush=True)
