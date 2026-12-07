"""Normalized (2,1,2,1) scalar charts and exact decoder-specific trees.

Normalization uses final quadratic derivatives and equivalences preserving the
complete affine signal family. This finite six-variable result is not a
classification of arbitrary nine-gate prefixes.
"""
from pathlib import Path
import json
from functools import lru_cache
ROOT=Path(__file__).resolve().parents[1]
N=6;ALL=(1<<64)-1
X=[sum(((x>>i)&1)<<x for x in range(64)) for i in range(N)]
LINEAR=[0]*64
for m in range(64):
 for i in range(N):
  if m>>i&1:LINEAR[m]^=X[i]
HIGH=sum(1<<m for m in range(64) if m.bit_count()>2)
MASK=[sum(1<<m for m in range(64) if m>>i&1) for i in range(N)]

def anf(v):
 for i in range(N):v^=(v<<(1<<i))&MASK[i]
 return v

def rank(rows):
 basis={}
 for x in rows:
  while x:
   p=x.bit_length()-1
   if p in basis:x^=basis[p]
   else:basis[p]=x;break
 return len(basis)

def prank(p,n=6):
 rows=[0]*n
 for i in range(n):
  for j in range(i+1,n):
   if p>>((1<<i)|(1<<j))&1:rows[i]^=1<<j;rows[j]^=1<<i
 return rank(rows)

def xor_select(xs,m):
 z=0
 for i,x in enumerate(xs):
  if m>>i&1:z^=x
 return z

def enumerate_charts():
 results=[];counts={1:0,2:0};candidates=0
 a,b,c,d,e,f=X
 for kind in (1,2):
  g0=a&b;g1=(a&c) if kind==1 else (a&b&c)
  old=[0,g0,g1,g0^g1]
  for lm in range(4):
   for rm in range(4):
    g2=(d^old[lm])&(e^old[rm]);gs=[g0,g1,g2]
    paid=[xor_select(gs,m) for m in range(8)]
    for last in range(8):
     for partner in range(1,32):
      g3=(f^paid[last])&LINEAR[partner]
      for gamma in range(8):
       candidates+=1;q=g3^paid[gamma];p=anf(q)
       if p&HIGH or prank(p)!=6:continue
       counts[kind]+=1
       results.append(dict(kind=kind,left=lm,right=rm,last=last,partner=partner,gamma=gamma,
                           q=q,wires=gs+[g3]))
 return candidates,counts,results

if __name__=='__main__':
 candidates,counts,charts=enumerate_charts()
 out=dict(candidates=candidates,counts_by_first_deficient_type=counts,
          accepted=len(charts),charts=charts,unrestricted_matrix_lower18_proved=False)
 (ROOT/'experiments/nonadjacent_decoders_small.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({k:v for k,v in out.items() if k!='charts'}))
