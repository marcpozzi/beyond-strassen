"""Literal audit of two active nine-gate scalar prefixes and their trees."""
from pathlib import Path
import json,hashlib
ROOT=Path(__file__).resolve().parents[1]
N=16;SIZE=1<<N;ALL=(1<<SIZE)-1
X=[int(''.join('1' if x>>i&1 else '0' for x in range(SIZE-1,-1,-1)),2) for i in range(N)]
PAD=[X[i]&X[i+1] for i in range(6,16,2)]

def bxor(xs):
 y=0
 for x in xs:y^=x
 return y

def rank(rows):
 b={}
 for x in rows:
  while x:
   p=x.bit_length()-1
   if p in b:x^=b[p]
   else:b[p]=x;break
 return len(b)

def qrank(vals,n=6):
 rows=[];zero=vals[0]
 for i in range(n):
  rows.append(sum((vals[(1<<i)^(1<<j)]^vals[1<<i]^vals[1<<j]^zero)<<j for j in range(n)))
 return rank(rows)

def main():
 cases=[];checks=0
 a,b,c,d,e,f=X[:6]
 for kind in (1,2):
  if kind==1:
   w=a&b;h=c&w;u=d&(e^h);v=(a^c^d)&(f^h)
   q=w^u^v;L=a^c
   leaves=[{'mask':L,'d':1,'refs':[w,d&e,(a^c^d)&f]+PAD,'signals':[w,0,d&e,(a^c^d)&f]+PAD,'affq':0},
           {'mask':(ALL^L)&(ALL^d),'d':2,'refs':[w]+PAD,'signals':[w,w,0,0]+PAD,'affq':0},
           {'mask':(ALL^L)&d,'d':2,'refs':[w]+PAD,'signals':[w,w,e^w,f^w]+PAD,'affq':e^f}]
  else:
   w=a&b;h=(a^w)&(c^w);u=(d^h)&(e^h);v=(f^h)&(a^b^c^d^e^f^h)
   q=w^u^v;L=a^b^c;K=d^e^ALL
   leaves=[{'mask':L,'d':1,'refs':[w,d&e,f&(a^b^c^d^e^f)]+PAD,'signals':[w,0,d&e,f&(a^b^c^d^e^f)]+PAD,'affq':0},
           {'mask':(ALL^L)&(ALL^K),'d':2,'refs':[w]+PAD,'signals':[w,a^w,0,0]+PAD,'affq':0},
           {'mask':(ALL^L)&K,'d':2,'refs':[w]+PAD,'signals':[w,a^w,d^a^w,f^a^w]+PAD,'affq':d^f}]
  actual=[w,h,u,v]+PAD;Q=q^bxor(PAD)
  assert qrank([q>>i&1 for i in range(64)])==6
  assert qrank([Q>>i&1 for i in range(SIZE)],N)==16
  # Literal first-target check: no affine decoder of any shorter prefix
  # computes Q. All raw inputs and the constant are free in this check.
  first_target=[]
  for paid in range(10):
   available=[ALL]+X+actual[:paid]
   first_target.append(rank(available+[Q])==rank(available))
  assert first_target==[False]*9+[True]
  assert bxor([lf['mask'] for lf in leaves])==ALL
  assert sum(lf['mask'].bit_count() for lf in leaves)==SIZE
  for lf in leaves:
   mask=lf['mask'];refs=lf['refs'];expected=lf['signals']
   assert mask.bit_count()==1<<(N-lf['d'])
   assert (Q^bxor(refs)^lf['affq'])&mask==0
   assert len(refs)==10-2*lf['d']
   for i in range(9):assert (actual[i]^expected[i])&mask==0
   for dec in range(512):
    av=bxor(actual[i] for i in range(9) if dec>>i&1)
    ev=bxor(expected[i] for i in range(9) if dec>>i&1)
    assert (av^ev)&mask==0;checks+=1
  # Separate point-by-point circuit evaluation does not use the vector formulas.
  for x in range(SIZE):
   A,B,C,D,E,F=[x>>i&1 for i in range(6)]
   W=A*B
   if kind==1:
    H=C*W;U=D*(E^H);V=(A^C^D)*(F^H)
   else:
    H=(A^W)*(C^W);U=(D^H)*(E^H);V=(F^H)*(A^B^C^D^E^F^H)
   assert [W,H,U,V]==[z>>x&1 for z in actual[:4]]
  cases.append({'core':kind,'assignments':SIZE,'target_polar_rank':16,'paid_decoders':512,'first_target_gate':9,'target_available_by_prefix':first_target,'leaves':[{'codim':lf['d'],'reference_products':len(lf['refs']),'raw_points':lf['mask'].bit_count()} for lf in leaves]})
 out={'scope':__doc__,'cases':cases,'decoder_leaf_checks':checks,'written_promised_correlation_bound':16384,'three_suffix_upper':131072,'required_target_correlation':196608,'unrestricted_three_suffix_excluded_for_these_families':True,'complete_raw_rank16_classification':False,'matrix_lower18_proved':False,'files':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),ROOT/'experiments/rank16_decoders_core_exclusion.txt',ROOT/'lean/Rank16ActiveTrees.lean']}}
 (ROOT/'experiments/rank16_decoders_core_check.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({k:out[k] for k in ['decoder_leaf_checks','written_promised_correlation_bound','unrestricted_three_suffix_excluded_for_these_families','complete_raw_rank16_classification']}))
if __name__=='__main__':main()
