"""Search for a 12-product bilinear circuit on a hyperplane of q123,q174.
A success would obstruct proving pair>=14 by separately lower-bounding
single input hyperplane restrictions. It would NOT compute the full pair.
"""
from itertools import combinations
import json,time
from pathlib import Path

def span(b):
 out=[0]
 for x in b:out += [v^x for v in out]
 return out

def action(m,a):
 out=0
 for i in range(3):
  for j in range(3):
   if m>>(3*i+j)&1:
    for k in range(3):
     if a>>(3*i+k)&1:out^=1<<(3*k+j)
 return out

def canonical(xs):
 rows={}
 for x in xs:
  for p in sorted(rows,reverse=True):
   if x>>p&1:x^=rows[p]
  if x:
   p=x.bit_length()-1
   for q in rows:
    if rows[q]>>p&1:rows[q]^=x
   rows[p]=x
 return tuple(rows[p] for p in sorted(rows))

def subspaces(n,d):
 for piv in combinations(range(n),d):
  cells=[(i,j) for i,p in enumerate(piv) for j in range(p) if j not in piv]
  for mask in range(1<<len(cells)):
   rows=[1<<p for p in piv]
   for z,(i,j) in enumerate(cells):
    if mask>>z&1:rows[i]|=1<<j
   yield rows

def main():
 F=[action(123,1<<a) for a in range(1,9)]
 G=[action(174,1<<a) for a in range(1,9)]
 spanF,spanG=span(F),span(G)
 invF={v:i for i,v in enumerate(spanF)};invG={v:i for i,v in enumerate(spanG)}
 assert len(invF)==len(invG)==256
 inter=canonical(set(spanF)&set(spanG));assert len(inter)==7
 ins=span(inter);t=time.monotonic();tested=0
 for us in subspaces(7,4):
  tested+=1;R=[ins[x] for x in us];D=[invF[x] for x in R];E=[invG[x] for x in R]
  images={sum(((x&r).bit_count()%2)<<j for j,r in enumerate(D+E)):x for x in range(256)}
  target=[(1<<i)|(1<<(4+i)) for i in range(4)]
  if not all(v in images for v in target):continue
  K=[images[v] for v in target]
  W=[0]*8
  for i in range(8):
   for k,r in zip(K,R):
    if k>>i&1:W[i]^=r
  U=[x^y for x,y in zip(F,W)];V=[x^y for x,y in zip(G,W)]
  assert all(len(canonical(T))==4 for T in [U,V,W])
  result=dict(status='found',restricted_input='A00=0',F=F,G=G,U=U,V=V,W=W,tested=tested,seconds=time.monotonic()-t)
  break
 else:result=dict(status='not found',tested=tested,seconds=time.monotonic()-t)
 Path('certificates/pair-inequality-restriction-search.json').write_text(json.dumps(result,indent=2)+'\n')
 print(result)
if __name__=='__main__':main()
