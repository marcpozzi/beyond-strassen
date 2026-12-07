"""Exact full-XOR reference certificates for normalized nonadjacent small charts."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json
import nonadjacent_decoders_small as C
ROOT=C.ROOT;ALL=C.ALL
LOW=sum(1<<m for m in range(64) if m.bit_count()<=1)
BUDGET={0:4,1:3,2:1}

def point_list(mask):
 out=[]
 while mask:
  bit=mask&-mask;out.append(bit.bit_length()-1);mask^=bit
 return out

@lru_cache(None)
def chart(mask):
 points=point_list(mask);origin=points[0];basis=[]
 for x in points[1:]:
  v=x^origin
  if C.rank(basis+[v])>len(basis):basis.append(v)
 xs=[origin]
 for b in basis:xs += [x^b for x in xs]
 assert set(xs)==set(points)
 dual=[]
 for i in range(len(basis)):
  dual.append(next(a for a in range(64) if all(((a&b).bit_count()&1)==int(i==j) for j,b in enumerate(basis))))
 return xs,basis,origin,dual

@lru_cache(None)
def restricted(table,mask):
 xs,basis,_,_=chart(mask);n=len(basis)
 vals=[table>>x&1 for x in xs]
 for i in range(n):
  for m in range(1<<n):
   if m>>i&1:vals[m]^=vals[m^(1<<i)]
 p=sum(v<<m for m,v in enumerate(vals))
 if any(v and m.bit_count()>2 for m,v in enumerate(vals)):return p,None
 return p,C.prank(p,n)

@lru_cache(None)
def leaf_possible(q,h,mask,depth):
 hp,r1=restricted(h,mask)
 if r1 is None:return False
 qp,_=restricted(q,mask)
 r2=C.prank(hp^qp,6-depth)
 return (r1+r2)//2<=BUDGET[depth]

@lru_cache(None)
def half_policy(q,h,mask):
 if leaf_possible(q,h,mask,1):return {'leaf':mask,'depth':1}
 seen=set()
 for a in QUERY_ORDER:
  left=mask&C.LINEAR[a];right=mask^left
  if not left or not right:continue
  key=min(left,right)
  if key in seen:continue
  seen.add(key)
  if leaf_possible(q,h,left,2) and leaf_possible(q,h,right,2):
   return {'query':a,'zero':{'leaf':right,'depth':2},'one':{'leaf':left,'depth':2}}
 return None

QUERY_ORDER=list(dict.fromkeys([1,2,4,8,16,32]+list(range(1,8))+list(range(1,64))))
def policy(q,h):
 if leaf_possible(q,h,ALL,0):return {'leaf':ALL,'depth':0}
 for a in QUERY_ORDER:
  left=C.LINEAR[a];right=ALL^left
  l=half_policy(q,h,right)
  if l is None:continue
  r=half_policy(q,h,left)
  if r is not None:return {'query':a,'zero':l,'one':r}
 return None

def local_anf(vals,n):
 vals=vals[:]
 for i in range(n):
  for x in range(1<<n):
   if x>>i&1:vals[x]^=vals[x^(1<<i)]
 return sum(v<<i for i,v in enumerate(vals))

def factor(p,n):
 result=[]
 while True:
  pair=next(((i,j) for i in range(n) for j in range(i+1,n) if p>>((1<<i)|(1<<j))&1),None)
  if pair is None:return result,p
  i,j=pair
  a=sum(((p>>((1<<i)|(1<<k)))&1)<<k for k in range(n) if k!=i)
  b=sum(((p>>((1<<j)|(1<<k)))&1)<<k for k in range(n) if k!=j)
  vals=[((a&x).bit_count()&1)*((b&x).bit_count()&1) for x in range(1<<n)]
  p^=local_anf(vals,n);result.append((a,b))

def ambient(linear,constant,mask):
 _,basis,origin,dual=chart(mask);a=0
 for i,d in enumerate(dual):
  if linear>>i&1:a^=d
 return a|((constant^((a&origin).bit_count()&1))<<6)

def affine_poly(p,mask):
 n=len(chart(mask)[1]);assert all(not(p>>i&1) or i.bit_count()<=1 for i in range(1<<n))
 return ambient(sum(((p>>(1<<i))&1)<<i for i in range(n)),p&1,mask)

def affine_table(a):return C.LINEAR[a&63]^(ALL if a>>6 else 0)

def enrich(tree,q,h):
 if 'leaf' not in tree:
  enrich(tree['zero'],q,h);enrich(tree['one'],q,h);return
 mask=tree['leaf'];depth=tree['depth'];n=6-depth
 hp,_=restricted(h,mask);qp,_=restricted(q,mask)
 first,ha=factor(hp,n);second,qa=factor(hp^qp,n)
 refs=[(ambient(a,0,mask),ambient(b,0,mask)) for a,b in first+second]
 tree.update(references=refs,decoder_prefix=len(first),scalar_affine=affine_poly(ha^qa,mask),decoder_affine=affine_poly(ha,mask))
 assert len(refs)<=BUDGET[depth]
 tables=[affine_table(a)&affine_table(b) for a,b in refs]
 assert (q^C.xor_select(tables,(1<<len(tables))-1)^affine_table(tree['scalar_affine']))&mask==0
 assert (h^C.xor_select(tables,(1<<len(first))-1)^affine_table(tree['decoder_affine']))&mask==0

def main():
 _,_,circuits=C.enumerate_charts();pairs={}
 for c in circuits:
  qp=C.anf(c['q'])&~LOW
  for dec in range(16):
   hp=C.anf(C.xor_select(c['wires'],dec))&~LOW
   pairs.setdefault((qp,hp),[]).append((c['kind'],c['left'],c['right'],c['last'],c['partner'],c['gamma'],dec))
 results=[];fails=[];counts=Counter()
 for (qp,hp),instances in pairs.items():
  q=C.anf(qp);h=C.anf(hp);tree=policy(q,h)
  if tree is None:fails.append({'q_polynomial':qp,'decoder_polynomial':hp,'instances':instances});continue
  enrich(tree,q,h)
  def walk(t):
   if 'leaf' in t:counts[t['depth']]+=1
   else:walk(t['zero']);walk(t['one'])
  walk(tree);results.append({'q_polynomial':qp,'decoder_polynomial':hp,'tree':tree,'instances':instances})
 out=dict(normalized_scalar_charts=len(circuits),scalar_decoder_instances=len(circuits)*16,unique_pairs=len(pairs),certified_pairs=len(results),failed_pairs=len(fails),leaf_counts=dict(counts),certificates=results,failures=fails,universal_nonadjacent_classification_proved=False,matrix_lower18_proved=False)
 (ROOT/'experiments/nonadjacent_decoders_trees.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({k:v for k,v in out.items() if k not in ('certificates','failures')}))
if __name__=='__main__':main()
