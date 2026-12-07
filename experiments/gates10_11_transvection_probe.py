"""Search pair-preserving nonlinear transvections of the known 12-gate slice.
Only this explicit circuit family is searched; no lower bound is asserted.
"""
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parents[1]
def parity(x): return x.bit_count()&1
def linear(mask, values):
 out=0
 while mask:
  i=(mask&-mask).bit_length()-1;mask&=mask-1;out^=values[i]
 return out

def quad_polars(gates,mask,n):
 out=[0]*n
 for i,(a,b) in enumerate(gates):
  if mask>>i&1:
   out=[r^(((a>>j)&1)*b)^(((b>>j)&1)*a) for j,r in enumerate(out)]
 return out

def main():
 d=json.loads((ROOT/'certificates/pair-inequality-restriction-circuit12.json').read_text())
 gates=d['gates'];fmask,gmask=d['outputs'];n=17
 F,G=[quad_polars(gates,m,n) for m in (fmask,gmask)]
 h=768;l=1536 # q and g derivatives in the missing A00 coordinate.
 candidates=[];hits=[]
 fe=ge=0;olde=0
 for j in range(1<<n):
  e=j^(j>>1)
  if j:
   bit=(e^olde).bit_length()-1;fe^=F[bit];ge^=G[bit]
  olde=e
  if not e:continue
  for center,(a,b) in enumerate(gates):
   span={0,a,b,a^b}
   if fe not in span or ge not in span:continue
   # A tight rank-sum decomposition forces all other gate operands to
   # annihilate e; assert this separately before trying a last operand.
   assert all(not parity(c&e) and not parity(d&e)
              for i,(c,d) in enumerate(gates) if i!=center)
   # H=ab+alpha*a+beta*b+constant is computable from the central gate.
   # Fe,Ge in span(a,b) is the necessary derivative condition for
   # a shear by this gate to preserve the pair modulo the central signal.
   for alpha in range(2):
    for beta in range(2):
     for constant in range(2):
      # Need last operand v(z)+v(e) H(z) to equal l(z) on h=0.
      for last,(u,v) in enumerate(gates):
       if last==center or fmask>>last&1 or not(gmask>>last&1):continue
       for v in (u,v):
        if not parity(v&e):continue
        # Quadratic vanishing on h=0 means (v+l+H)=h*(affine).
        # Audit all assignments of the span of relevant five linear forms;
        # direct full cube with early exit is small for these candidates.
        ok=True
        for x in range(1<<n):
         if parity(h&x):continue
         H=(parity(a&x)&parity(b&x))^(alpha&parity(a&x))^(beta&parity(b&x))^constant
         if parity((v^l)&x)^H:
          ok=False;break
        if ok:hits.append(dict(center=center,last=last,operand=v,direction=e,H_affine=[alpha,beta,constant]))
   candidates.append(dict(center=center,direction=e,F_derivative=fe,G_derivative=ge))
 out=dict(scope='Only nonlinear transvections supported by a gate of the known 12-product hyperplane circuit; all e in F2^17 and all central affine shifts.',candidate_center_directions=candidates,promise_h=h,target_derivative=l,hits=hits,unrestricted_lower13_proved=False)
 p=ROOT/'experiments/gates10_11_transvection_probe.json';p.write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({'candidate_count':len(candidates),'hits':hits,'unrestricted_lower13_proved':False}))
if __name__=='__main__':main()
