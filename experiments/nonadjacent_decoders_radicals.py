"""Independent exact matrix audit of radical independence for the actual pair."""
from pathlib import Path
import json,hashlib
ROOT=Path(__file__).resolve().parents[1]
N=18

def polar(mask):
 rows=[0]*N
 for row in range(3):
  for col in range(3):
   if mask>>(3*row+col)&1:
    for t in range(3):
     a=3*row+t;b=9+3*t+col;rows[a]^=1<<b;rows[b]^=1<<a
 return rows

def add(a,b):return [x^y for x,y in zip(a,b)]
def row_sum(mask,rows):
 out=0
 for i,row in enumerate(rows):
  if mask>>i&1:out^=row
 return out

def compose(a,b):return [row_sum(row,b) for row in a]
def apply(a,v):return sum(((row&v).bit_count()&1)<<i for i,row in enumerate(a))
def rank(a):
 piv={}
 for row in a:
  while row:
   i=row.bit_length()-1
   if i in piv:row^=piv[i]
   else:piv[i]=row;break
 return len(piv)

def inverse(a):
 work=[row|(1<<(N+i)) for i,row in enumerate(a)]
 for col in range(N):
  pivot=next(i for i in range(col,N) if work[i]>>col&1)
  work[col],work[pivot]=work[pivot],work[col]
  for i in range(N):
   if i!=col and work[i]>>col&1:work[i]^=work[col]
 assert all((row&((1<<N)-1))==1<<i for i,row in enumerate(work))
 return [row>>N for row in work]

def main():
 mats=[polar(m) for m in [123,174,213]];ident=[1<<i for i in range(N)]
 assert mats[2]==add(mats[0],mats[1]);assert all(rank(a)==N for a in mats)
 inv=[inverse(a) for a in mats]
 for a,b in zip(mats,inv):
  assert compose(a,b)==ident and compose(b,a)==ident
  assert all(not(b[i]>>i&1) for i in range(N))
  assert all((b[i]>>j&1)==(b[j]>>i&1) for i in range(N) for j in range(N))
 inverse_sums=[]
 for mask in range(1,8):
  total=[0]*N
  for i in range(3):
   if mask>>i&1:total=add(total,inv[i])
  assert rank(total)==N
  inverse_sums.append(dict(mask=mask,rows=total,rank=N))
 op=compose(inv[0],mats[1]);square=compose(op,op);cube=compose(op,square)
 assert add(add(cube,op),ident)==[0]*N
 # Every nonzero degree <=2 polynomial in T is invertible.
 polynomial_ranks=[]
 for mask in range(1,8):
  total=[0]*N
  for i,a in enumerate([ident,op,square]):
   if mask>>i&1:total=add(total,a)
  assert rank(total)==N;polynomial_ranks.append(dict(mask=mask,rank=N))
 result=dict(target_masks=[123,174,213],ambient_ranks=[18,18,18],inverse_forms_alternating=True,all_nonzero_inverse_sums=inverse_sums,operator_polynomial='T^3+T+I=0',degree_at_most_two_polynomial_ranks=polynomial_ranks,conclusion='For every nonzero hyperplane normal n, the vectors F_i^{-1}n lie in the hyperplane and are linearly independent; no nonzero binary combination can vanish because its coefficient matrix is invertible.',universal_radical_independence_exact_matrix_certificate=True,lean_geometry_proof=False,matrix_lower18_proved=False,source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
 (ROOT/'experiments/nonadjacent_decoders_radicals.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps({k:result[k] for k in ['target_masks','ambient_ranks','inverse_forms_alternating','universal_radical_independence_exact_matrix_certificate','lean_geometry_proof']}))
if __name__=='__main__':main()
