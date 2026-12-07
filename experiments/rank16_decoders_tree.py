"""Exact affine decision-tree bound for one active six-input scalar core.

All 16 core decoders (and hence all 512 decoders after five disjoint padding
products) are considered. This is a sufficient correlation certificate for
this specified family, not a classification of every nine-gate prefix.
"""
from pathlib import Path
from functools import lru_cache
import json,hashlib
ROOT=Path(__file__).resolve().parents[1]
N=6
FULL=(1<<64)-1

def par(x):return x.bit_count()&1
LIN=[sum(par(a&x)<<x for x in range(64)) for a in range(64)]

def run(x):
 a,b,c,d,e,f=[x>>i&1 for i in range(6)]
 w0=a*b;w1=c*w0;w2=d*(e^w1);w3=(a^c^d)*(f^w1)
 return [w0,w1,w2,w3]
W=[sum(run(x)[i]<<x for x in range(64)) for i in range(4)]
Q=W[0]^W[2]^W[3]

def rank(rows):
 piv={}
 for v in rows:
  while v:
   b=v.bit_length()-1
   if b in piv:v^=piv[b]
   else:piv[b]=v;break
 return len(piv)

def coordinates(state):
 pts=[i for i in range(64) if state>>i&1]
 o=pts[0];base=[]
 for p in pts[1:]:
  v=p^o
  if rank(base+[v])>len(base):base.append(v)
 xs=[o]
 for v in base:xs += [x^v for x in xs]
 assert len(xs)==len(pts) and set(xs)==set(pts)
 return xs,base

def poly(table,xs):
 a=[table>>x&1 for x in xs]
 dim=(len(xs)-1).bit_length()
 for i in range(dim):
  for j in range(len(xs)):
   if j>>i&1:a[j]^=a[j^(1<<i)]
 return sum(t<<i for i,t in enumerate(a))

def prank(p,dim):
 rows=[0]*dim
 for m in range(1<<dim):
  if p>>m&1 and m.bit_count()==2:
   i=(m&-m).bit_length()-1;j=(m^(1<<i)).bit_length()-1
   rows[i]^=1<<j;rows[j]^=1<<i
 return rank(rows)

POLICY={};STATS={'states':0,'quadratic_leaves':0}
@lru_cache(None)
def solve(state):
 STATS['states']+=1
 xs,base=coordinates(state);dim=len(base);d=6-dim
 polys=[poly(w,xs) for w in W]
 qp=polys[0]^polys[2]^polys[3]
 highmask=sum(1<<m for m in range(1<<dim) if m.bit_count()>2)
 vals=[];policies=[]
 for dec in range(16):
  hp=0
  for i,p in enumerate(polys):
   if dec>>i&1:hp^=p
  if hp&highmask:
   vals.append(10**9);policies.append(None);continue
  r1=prank(hp,dim);r2=prank(hp^qp,dim)
  b=5+(r1+r2)//2
  need=max(0,17-2*d-b)
  residual=need+(need&1)
  assert residual<=12
  bound=len(xs)*(1<<(6-residual//2))
  vals.append(bound);policies.append({'stop':True,'codim':d,'ranks':[r1,r2], 'reference_products':b,'residual_rank_lower':residual})
  STATS['quadratic_leaves']+=1
 if dim:
  partitions={}
  for a in range(1,64):
   left=state&LIN[a]
   if not left or left==state:continue
   right=state^left
   key=min(left,right)
   partitions.setdefault(key,(a,left,right))
  for a,left,right in partitions.values():
   lv=solve(left);rv=solve(right)
   for dec in range(16):
    cost=lv[dec]+rv[dec]
    if cost<vals[dec]:
     vals[dec]=cost;policies[dec]={'normal':a,'one':left,'zero':right}
 POLICY[state]=policies
 return tuple(vals)

def tree(state,dec):
 p=POLICY[state][dec]
 if p.get('stop'):return p
 return {'normal':p['normal'],'zero':tree(p['zero'],dec),'one':tree(p['one'],dec)}

def main():
 costs=solve(FULL)
 data={'scope':__doc__,'cost_unit_denominator':4096,'strict_success_threshold':384,'decoder_costs':list(costs),'maximum_cost':max(costs),'strictly_excluded_by_this_tree_bound':max(costs)<384,'stats':STATS,'trees':[tree(FULL,i) for i in range(16)],'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'matrix_lower18_proved':False}
 (ROOT/'experiments/rank16_decoders_tree.json').write_text(json.dumps(data,indent=2)+'\n')
 print(json.dumps({k:data[k] for k in ['decoder_costs','maximum_cost','strict_success_threshold','strictly_excluded_by_this_tree_bound','stats']}))
if __name__=='__main__':main()
