"""Probe a stronger universal oracle-rank claim; not a lower-bound proof."""
from pathlib import Path
import json,random
from compatible_specific_ports import basis, target_polar, parity, linear
from first_target11_quotient_check import outer,add
ROOT=Path(__file__).resolve().parents[1]
def reduce(x,bs):
 for p in sorted(bs,reverse=True):
  if x>>(p.bit_length()-1)&1:x^=p
 return x
def intersection(A,B):
 aa=basis(A);bb=basis(B);tab={};out=[]
 for a in aa:
  x=reduce(a,bb);orig=a
  while x:
   p=x.bit_length()-1
   if p in tab:x^=tab[p][0];orig^=tab[p][1]
   else:tab[p]=(x,orig);break
  if x==0 and orig:out.append(orig)
 return basis(out)
def solve(A,u):
 rows=[r|((u>>i&1)<<18) for i,r in enumerate(A)];j=0;piv=[]
 for c in range(18):
  hit=next((i for i in range(j,18) if rows[i]>>c&1),None)
  if hit is None:continue
  rows[j],rows[hit]=rows[hit],rows[j]
  for i in range(18):
   if i!=j and rows[i]>>c&1:rows[i]^=rows[j]
  piv.append(c);j+=1
 assert all(r&((1<<18)-1) or r>>18==0 for r in rows)
 x=sum(((rows[i]>>18)&1)<<c for i,c in enumerate(piv))
 assert sum(parity(r&x)<<i for i,r in enumerate(A))==u
 return x
rng=random.Random(20261205)
F,G=map(target_polar,(123,174))
cases=json.loads((ROOT/'certificates/pair-promise13-restriction-orbits.json').read_text())['cases']
found=[];counts={}
for oi,case in enumerate(cases):
 P=outer(*case['normal_pair']);C=add(F,P)
 if len(basis(C))!=16:continue
 attempts=complete=0
 for tr in range(1000):
  attempts+=1;A=C[:];B=G[:];products=[]
  for stage in range(4):
   U=intersection(A,B)
   good=None
   for _ in range(40):
    u=linear(rng.randrange(1<<len(U)),U)
    if not u:continue
    ac,bc=solve(A,u),solve(B,u)
    for _ in range(20):
     v=linear(rng.randrange(1<<len(U)),U)
     if parity(ac&v) and parity(bc&v):good=(u,v);break
    if good:break
   if good is None:break
   u,v=good;H=outer(u,v);A=add(A,H);B=add(B,H);products.append(good)
   assert len(basis(A))==14-2*stage and len(basis(B))==16-2*stage
  if len(products)!=4:continue
  complete+=1
  r=len(basis(add(B,P)));counts[(oi,r)]=counts.get((oi,r),0)+1
  if r==10:
   found.append(dict(orbit=oi,promise=case['normal_pair'],shared_products=products,remaining_C=A,remaining_G=B,residual_ranks=[10,r]));break
 print(oi,attempts,complete,counts,flush=True)
 if found:break
out=dict(scope='Random common-helper rank search; no unrestricted lower-bound claim',found=found,counts={str(k):v for k,v in counts.items()})
(ROOT/'experiments/rank16_structure_reference_probe.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
