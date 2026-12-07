"""Independent exhaustive check of the depth-one full-oracle five-gate screen."""
import itertools,json,time
from pathlib import Path

def outer(a,b):
 return sum(((a>>i)&1)*((b>>j)&1) << (3*i+j) for i in range(3) for j in range(3))
def rank(vectors):
 pivots={}
 for v in vectors:
  while v:
   p=v.bit_length()-1
   if p in pivots:v^=pivots[p]
   else:pivots[p]=v;break
 return len(pivots)
terms=[]
for w in range(1,8):
 for t in range(1,8):
  plane=[v for v in range(1,8) if (v&t).bit_count()%2==0]
  assert len(plane)==3 and rank(plane)==2
  terms.append((outer(w,t),[outer(w,u) for u in plane]))
start=time.monotonic();data=[]
for q in range(6):
 count=cancel=maximum=0
 for ids in itertools.combinations_with_replacement(range(49),q):
  count+=1;total=0
  for i in ids:total^=terms[i][0]
  if total:continue
  cancel+=1
  maximum=max(maximum,rank([v for i in ids for v in terms[i][1]]))
 data.append(dict(q=q,multisets=count,cancelling=cancel,max_rank=maximum if cancel else None,cap_with_5_minus_q_gates=maximum+5-q if cancel else None))
assert [(r['cancelling'],r['max_rank']) for r in data]==[(1,0),(0,None),(49,2),(98,4),(1764,6),(8183,7)]
assert all(r['cap_with_5_minus_q_gates']<9 for r in data if r['cancelling'])
positive=[(3,4),(5,2),(6,1),(1,6),(2,5),(4,3)]
total=0
for w,t in positive:total^=outer(w,t)
assert total==0
assert rank([outer(w,u) for w,t in positive for u in range(1,8) if not (u&t).bit_count()%2])==9
result=dict(six_gate_positive_control=positive,rows=data,elapsed_seconds=time.monotonic()-start,conclusion='at least six depth-one gates, even with a full A-only oracle',unrestricted_depth_lower_bound=False)
print(json.dumps(result,indent=2))
