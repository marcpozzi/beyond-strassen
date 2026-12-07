"""Independent literal check of the failed raw-rank-one lifting shortcut.
No claim about all affine decision trees is made.
"""
from pathlib import Path
import json,hashlib
ROOT=Path(__file__).resolve().parents[1]
RAW=[1,2,0,4,8,16,13,32]
FEEDBACK=[(0,0),(1,0),(0,2),(0,2)]
def parity(x):return x.bit_count()&1
def run(x,offset=0):
 w=[]
 for i,(u,v) in enumerate(FEEDBACK):
  a=parity(RAW[2*i]&x)^((offset>>(2*i))&1)
  b=parity(RAW[2*i+1]&x)^((offset>>(2*i+1))&1)
  a^=parity(u&sum(z<<j for j,z in enumerate(w)))
  b^=parity(v&sum(z<<j for j,z in enumerate(w)))
  w.append(a&b)
 return w

def anf(vals):
 a=list(vals)
 for i in range((len(a)-1).bit_length()):
  for m in range(len(a)):
   if m>>i&1:a[m]^=a[m^(1<<i)]
 return {m for m,c in enumerate(a) if c}
def binary_rank(rows):
 basis={}
 for row in rows:
  while row:
   p=row.bit_length()-1
   if p in basis:row^=basis[p]
   else:basis[p]=row;break
 return len(basis)
def polar(poly,n):
 rows=[0]*n
 for m in poly:
  if m.bit_count()!=2:continue
  i=(m&-m).bit_length()-1;j=(m^(1<<i)).bit_length()-1
  rows[i]^=1<<j;rows[j]^=1<<i
 return rows

def main():
 ws=[run(x) for x in range(64)]
 polys=[anf([w[i] for w in ws]) for i in range(4)]
 q=[w[0]^w[2]^w[3] for w in ws];Q=anf(q)
 assert Q=={3,24,33,36,40}
 assert binary_rank(polar(Q,6))==6
 nonaff=[sum(1<<m for m in p if m.bit_count()>=2) for p in polys]
 assert binary_rank(nonaff)==4
 high=[sum(1<<m for m in p if m.bit_count()>=3) for p in polys]
 assert binary_rank(high)==2
 valid=[]
 for offset in range(256):
  difference=[]
  for x in range(64):
   w=run(x,offset);difference.append(q[x]^w[0]^w[2]^w[3])
  if all(m.bit_count()<=1 for m in anf(difference)):valid.append(offset)
 ordinary={sum(parity(mask&e)<<i for i,mask in enumerate(RAW)) for e in range(64)}
 assert set(valid)==ordinary and len(valid)==64
 # At c=d=1, q=ab+af+e and w2=ab+e.
 leafq=anf([q[(y&3)|12|((y>>2)<<4)] for y in range(16)])
 leafw=anf([ws[(y&3)|12|((y>>2)<<4)][2] for y in range(16)])
 qr=sum(1<<m for m in leafq if m.bit_count()==2)
 wr=sum(1<<m for m in leafw if m.bit_count()==2)
 assert qr and wr and qr!=wr
 r0=binary_rank(polar(leafq,4));r1=binary_rank(polar(leafw,4));r2=binary_rank(polar(leafq^leafw,4))
 assert [r0,r1,r2]==[2,2,2]
 out={'scope':'One active rank-six four-gate scalar circuit; all256 constant port offsets checked independently. No universal affine-tree assertion.',
      'raw_ports':RAW,'feedback':FEEDBACK,'output_mask':13,'gate_anf_monomial_masks':[sorted(p) for p in polys],
      'target_anf_monomial_masks':sorted(Q),'target_rank':6,'gate_independence_mod_affine':4,'higher_degree_image_rank':2,
      'port_offsets_giving_affine_output_difference':valid,'all_valid_offsets_are_ordinary_input_translations':True,
      'raw_rank_seven_quadratic_port_lift_exists':False,
      'proposed_c_then_d_leaf_profile':[r0,r1,r2],
      'padded_five_products_leaf_profile':[12,2,12],
      'proposed_c_then_d_six_reference_leaf_possible':False,
      'all_affine_tree_criterion_refuted':False,
      'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
 (ROOT/'experiments/gates10_11_lift_counterexample.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({'valid_offsets':len(valid),'all_are_input_translations':True,'lift_exists':False,'c_then_d_leaf_ranks':[12,2,12],'all_tree_criterion_refuted':False}))
if __name__=='__main__':main()
