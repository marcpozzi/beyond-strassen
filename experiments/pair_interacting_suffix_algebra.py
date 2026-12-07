"""Exact checks of fixed-prefix algebra; no unrestricted12-gate exclusion."""
import collections,itertools,json,time
from pathlib import Path
from pair_promise13_restriction_suffix import data
from pair_inequality_restriction_search import canonical
from pair_promise13_restriction_orbits import polar,inverse,matrix_apply
ROOT=Path(__file__).resolve().parents[1]

def nullspace(rows,n):
 rr=canonical(rows);piv=[r.bit_length()-1 for r in rr];out=[]
 for j in range(n):
  if j in piv:continue
  v=1<<j
  for p,r in zip(piv,rr):
   if(r&v).bit_count()&1:v^=1<<p
  assert all((r&v).bit_count()%2==0 for r in rows)
  out.append(v)
 return out

def prefix_flats():
 old,promise,preidx,_=data();G=polar(174)
 factors=[x for i in preidx for x in old['gates'][i]]
 assert len(canonical(factors))==16
 counts=collections.Counter()
 for choice in itertools.product(range(3),repeat=8):
  normals=[old['gates'][i][c] if c<2 else old['gates'][i][0]^old['gates'][i][1] for i,c in zip(preidx,choice)]
  basis=nullspace(normals,18);assert len(basis)==10
  restricted=[sum(((a&matrix_apply(G,b)).bit_count()&1)<<j for j,b in enumerate(basis)) for a in basis]
  counts[len(canonical(restricted))]+=1
 # A structural explanation: after eliminating the nondegenerate radical
 # 2-plane, the eight prefix factor pairs split into components of5 and3.
 coords=factors+promise;S=inverse(coords)
 columns=[sum(((r>>j)&1)<<i for i,r in enumerate(S)) for j in range(18)]
 P=[sum(((a&matrix_apply(G,b)).bit_count()&1)<<j for j,b in enumerate(columns)) for a in columns]
 assert (P[16]>>16)==2 and (P[17]>>16)==1
 Q=[P[i]&65535 for i in range(16)]
 for i in range(16):
  for j in range(16):
   Q[i]^=((((P[i]>>16)&1)&((P[j]>>17)&1))^(((P[i]>>17)&1)&((P[j]>>16)&1)))<<j
 groups=[[0,1,3,5,6],[2,4,7]]
 assert all(((Q[2*a+s]>>(2*b+t))&1)==0 for a in groups[0] for b in groups[1] for s in range(2) for t in range(2))
 assert counts=={8:4550,6:1839,4:168,2:4}
 return dict(prefix_gate_indices=preidx,prefix_factor_rank=16,flat_count=sum(counts.values()),target_polar_rank_histogram=dict(sorted(counts.items())),basis_rows=coords,target_polar_in_basis=P,schur_complement=Q,schur_component_pair_indices=groups,scope='Every affine flat making all8 prefix products affine leaves target polar rank at most8; scalar-rank restriction cannot prove5 suffix gates.')

def reduce_by(x,basis):
 for r in reversed(basis):
  if(x>>(r.bit_length()-1))&1:x^=r
 return x

def oracle_gate_audit(r):
 n=2*r+2;domain=[z for z in range(1<<n) if not (((z>>(n-2))&3)==3)]
 one=(1<<len(domain))-1
 raw=[sum(((z>>i)&1)<<j for j,z in enumerate(domain)) for i in range(n)]
 oracle=[raw[2*i]&raw[2*i+1] for i in range(r)]
 free=canonical([one]+raw+oracle)
 quad=canonical([one]+raw+[raw[i]&raw[j] for i in range(n) for j in range(i)])
 rawsignals=[0]
 for f in raw:rawsignals += [x^f for x in rawsignals]
 raw_products={0}
 for a in range(1,1<<n):
  for b in range(a+1,1<<n):
   if(a^b)>b:raw_products.add(reduce_by(rawsignals[a]&rawsignals[b],free))
 sig=rawsignals[:]
 for f in oracle:sig += [x^f for x in sig]
 total=quadratic=oracle_reuse=0;start=time.monotonic()
 for a in range(1,len(sig)):
  for b in range(a+1,len(sig)):
   if(a^b)<=b:continue
   total+=1;product=sig[a]&sig[b]
   if reduce_by(product,quad):continue
   quadratic+=1
   ca,cb=a>>n,b>>n
   assert ca==0 or cb==0 or ca==cb
   if ca or cb:
    oracle_reuse+=1
    effective_raw=(a^b)&((1<<n)-1) if ca==cb else (a if ca==0 else b)&((1<<n)-1)
    selected=ca|cb
    for i in range(r):
     if(selected>>i)&1:assert effective_raw&~(3<<(2*i))==0
   assert reduce_by(product,free) in raw_products
 return dict(disjoint_oracles=r,raw_inputs=n,promise_points=len(domain),operand_planes=total,quadratic_products=quadratic,quadratic_products_using_oracles=oracle_reuse,violations=0,seconds=time.monotonic()-start)

def main():
 result=dict(scope='Exact algebraic audits, not an exclusion of4 interacting suffix gates',prefix_flat_obstruction=prefix_flats(),one_gate_audits=[oracle_gate_audit(2),oracle_gate_audit(3)])
 p=ROOT/'certificates/pair-interacting-suffix-algebra.json';p.write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result,indent=2))
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Assertions required')
 main()
