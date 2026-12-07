"""Nine affine first-product orbits and depth-one promised upper witnesses.
No unrestricted promised lower bound is asserted.
"""
import collections,hashlib,json,random
from pathlib import Path
from pair_inequality_restriction_search import action,canonical,span
from pair_inequality_restriction_verify import lin
ROOT=Path(__file__).resolve().parents[1]

def matrix_apply(rows,x):
 return sum(((x&r).bit_count()&1)<<i for i,r in enumerate(rows))

def inverse(rows):
 n=len(rows);aug=[r|(1<<(n+i)) for i,r in enumerate(rows)]
 for j in range(n):
  k=next(i for i in range(j,n) if(aug[i]>>j)&1);aug[j],aug[k]=aug[k],aug[j]
  for i in range(n):
   if i!=j and(aug[i]>>j)&1:aug[i]^=aug[j]
 return [r>>n for r in aug]

def polar(mask):
 out=[0]*18
 for i in range(9):
  r=action(mask,1<<i);out[i]=r<<9
  for j in range(9):
   if(r>>j)&1:out[9+j]^=1<<i
 return out

def rank_decomposition(P,Q):
 """Find P=U+W,Q=V+W with ranks4,5,4 when ranks(P,Q,P+Q)=8,9,9."""
 assert [len(canonical(M)) for M in [P,Q,[p^q for p,q in zip(P,Q)]]]==[8,9,9]
 pvals,qvals=span(P),span(Q)
 pinv={v:i for i,v in enumerate(pvals)};qinv={v:i for i,v in enumerate(qvals)}
 ker=next(i for i,v in enumerate(pvals) if i and v==0)
 rowspace=canonical(P);rng=random.Random(130014)
 for attempt in range(1,10001):
  rs=canonical(rng.sample(range(1,256),4))
  if len(rs)!=4:continue
  R=[lin(r,rowspace) for r in rs]
  constraints=[pinv[r] for r in R]+[qinv[r] for r in R]+[ker]
  lookup={matrix_apply(constraints,k):k for k in range(512)}
  targets=[(1<<i)|(1<<(i+4)) for i in range(4)]
  if not all(t in lookup for t in targets):continue
  K=[lookup[t] for t in targets]
  W=[lin(sum(((k>>i)&1)<<j for j,k in enumerate(K)),R) for i in range(9)]
  U=[p^w for p,w in zip(P,W)];V=[q^w for q,w in zip(Q,W)]
  if [len(canonical(M)) for M in [U,V,W]]==[4,5,4]:return U,V,W,attempt
 raise RuntimeError('No rank decomposition found within stated search bound')

def factor(U,V,W):
 gates=[];outputs=[0,0]
 for M,outmask in [(U,1),(V,2),(W,3)]:
  rows=canonical(M);lookup={v:i for i,v in enumerate(span(rows))}
  for j,r in enumerate(rows):
   a=sum(((lookup[row]>>j)&1)<<i for i,row in enumerate(M))
   ix=len(gates);gates.append([a,r<<9])
   for o in range(2):
    if(outmask>>o)&1:outputs[o]|=1<<ix
 return gates,outputs

def main():
 F=[action(123,1<<i) for i in range(9)]
 G=[action(174,1<<i) for i in range(9)]
 H=[f^g for f,g in zip(F,G)]
 invpolars=[inverse(polar(m)) for m in [123,174,213]]
 def flags(a,b):return sum(((a&matrix_apply(M,b)).bit_count()&1)<<j for j,M in enumerate(invpolars))
 # Dual E-line through input normal A00. Dual field operator is B1*B0^{-1}.
 def dualT(a):return matrix_apply(polar(174),matrix_apply(invpolars[0],a))
 aa,bb,cc=1,dualT(1),dualT(dualT(1))
 assert len(canonical([aa,bb,cc]))==3
 eline=set(span([aa,bb,cc]))
 assert 8 in eline and 2 not in eline
 assert flags(1,8)==flags(1,2)==0
 # Every affine GL2 rebasing fixing excluded point11 preserves uv literally.
 gl2=[(a,b) for a in range(1,4) for b in range(1,4) if a!=b]
 for a,b in gl2:
  for t in range(4):
   z=t^3
   new=(1^((a&z).bit_count()&1)) | ((1^((b&z).bit_count()&1))<<1)
   assert (t==3)==(new==3)
 # Efficient literal truth tables on all18 input bits.
 nbytes=(1<<18)//8
 values=[int.from_bytes(bytes([v])*nbytes,'little') for v in [0xAA,0xCC,0xF0]]
 for j in range(3,18):
  run=1<<(j-3);values.append(int.from_bytes((bytes(run)+bytes([255])*run)*(nbytes//(2*run)),'little'))
 target=[0,0]
 for o,M in enumerate([F,G]):
  for i,row in enumerate(M):target[o]^=values[i]&lin(row,values[9:])
 whole=(1<<(1<<18))-1
 # Existing full14 circuit supplies13 on four nonzero flag orbits by deletion.
 old=json.loads((ROOT/'certificates/pair-inequality-full-circuit14.json').read_text())
 cases=[]
 for label,a,b in [('E-dependent',1,8),('E-independent-isotropic',1,2)]:
  cases.append(dict(orbit=label,normal_pair=[a,b],rank_drop_flags=0,depth_one_lower=14,depth_one_upper=14,upper_source='full14 restricted'))
 assert {flags(1,v<<9) for v in range(1,8)}==set(range(1,8))
 for v in range(1,8):
  a,b=1,v<<9;fl=flags(a,b)
  if fl.bit_count()==1:
   if v==2:P,Q=F.copy(),G;transform=(1,2)
   elif v==1:P,Q=G.copy(),F;transform=(2,1)
   elif v==7:P,Q=H.copy(),F;transform=(2,3)
   else:raise AssertionError(v)
   P[0]^=v
   U,V,W,trials=rank_decomposition(P,Q)
   gates,outs=factor(U,V,W)
   outputs=[lin(t,outs) for t in transform]
   source='explicit rank4+5+4 completion';normal=[a,b]
  else:
   idx=next(i for i,(u,w) in enumerate(old['gates']) if flags(u,w)==fl)
   normal=old['gates'][idx]
   gates=old['gates'][:idx]+old['gates'][idx+1:]
   def remove(mask):return (mask&((1<<idx)-1))|((mask>>(idx+1))<<idx)
   outputs=list(map(remove,old['outputs']));trials=0
   source='delete a vanishing gate from full14'
  domain=whole^(lin(normal[0],values)&lin(normal[1],values))
  gvals=[lin(u,values)&lin(w,values) for u,w in gates]
  assert len(gates)==13 and domain.bit_count()==3*(1<<16)
  assert all(((lin(outputs[o],gvals)^target[o])&domain)==0 for o in range(2))
  cases.append(dict(orbit='E-independent-h-nonzero',canonical_normal_pair=[a,b],normal_pair=normal,rank_drop_flags=fl,depth_one_lower=13,depth_one_upper=13,gates=gates,outputs=outputs,upper_source=source,search_trials=trials,promise_assignments=domain.bit_count()))
 # Literal rank check of all four coherent quadratic completions for each representative.
 for case in cases:
  a,b=case['normal_pair'];update=[(b if (a>>i)&1 else 0)^(a if (b>>i)&1 else 0) for i in range(18)]
  profiles=[]
  for e in range(2):
   for h in range(2):
    profile=[]
    for mask,change in [(123,e),(174,h),(213,e^h)]:
     M=polar(mask)
     if change:M=[r^w for r,w in zip(M,update)]
     profile.append(len(canonical(M))//2)
    profiles.append(profile)
  case['coherent_completion_half_rank_profiles']=profiles
  case['minimum_half_rank_sum']=min(map(sum,profiles))
  assert (case['minimum_half_rank_sum']+1)//2==case['depth_one_lower']
 N=(1<<18)-1
 counts=dict(E_dependent=N,E_independent_h0=N*((8**5)-8)//6,E_independent_each_h_nonzero=N*(8**5)//6)
 assert counts['E_dependent']+counts['E_independent_h0']+7*counts['E_independent_each_h_nonzero']==N*(N-1)//6
 result=dict(scope='Nine affine first-product orbits; exact depth-one promised costs only. No unrestricted lower13.',dual_E_line=sorted(eline),plane_orbit_counts=counts,affine_GL2_rebasings_checked=6,cases=cases)
 p=ROOT/'certificates/pair-promise13-restriction-orbits.json';p.write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps({k:result[k] for k in ['scope','dual_E_line','plane_orbit_counts']},indent=2))
 print('Nine orbit classes; exact depth-one cost14 on2, cost13 on7; all13-gate representatives checked on196608 points.')
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Assertions required')
 main()
