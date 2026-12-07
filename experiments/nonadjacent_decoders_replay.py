"""Independent literal replay of the small nonadjacent reference certificates."""
from pathlib import Path
import json,hashlib
ROOT=Path(__file__).resolve().parents[1]
FULL=(1<<64)-1
RAW=[sum(((x>>i)&1)<<x for x in range(64)) for i in range(6)]

def affine(mask):
 return sum((((mask&63&x).bit_count()+(mask>>6))&1)<<x for x in range(64))

def poly(p):
 terms=[m for m in range(64) if p>>m&1]
 return sum((sum((x&m)==m for m in terms)&1)<<x for x in range(64))

def is_affine(t):
 c=t&1;coeff=sum((((t>>(1<<i))&1)^c)<<i for i in range(6))
 return affine(coeff|(c<<6))==t

def polar_rank(q):
 rows=[]
 for i in range(6):rows.append(sum((((q>>((1<<i)^(1<<j)))^(q>>(1<<i))^(q>>(1<<j))^q)&1)<<j for j in range(6)))
 basis={}
 for row in rows:
  while row:
   pivot=row.bit_length()-1
   if pivot in basis:row^=basis[pivot]
   else:basis[pivot]=row;break
 return len(basis)

def circuit(params):
 kind,left,right,last,partner,gamma=params
 values=[]
 for x in range(64):
  a,b,c,d,e,f=[x>>i&1 for i in range(6)]
  w0=a*b;w1=a*c if kind==1 else a*b*c
  old=[0,w0,w1,w0^w1]
  w2=(d^old[left])*(e^old[right]);paid=[w0,w1,w2]
  helper=sum(paid[i] for i in range(3) if last>>i&1)&1
  w3=(f^helper)*((partner&x).bit_count()&1)
  q=w3^(sum(paid[i] for i in range(3) if gamma>>i&1)&1)
  values.append((paid+[w3],q))
 return [sum(row[0][i]<<x for x,row in enumerate(values)) for i in range(4)],sum(row[1]<<x for x,row in enumerate(values))

LEAVES=0

def check_tree(t,mask,q,h,depth=0):
 global LEAVES
 if 'query' in t:
  query=t['query'];assert 0<query<64 and depth<2
  cut=affine(query);assert mask&cut and mask&~cut
  check_tree(t['zero'],mask&~cut,q,h,depth+1)
  check_tree(t['one'],mask&cut,q,h,depth+1);return
 assert t['leaf']==mask and t['depth']==depth
 assert mask.bit_count()==64>>depth
 refs=t['references'];prefix=t['decoder_prefix'];assert 0<=prefix<=len(refs)
 assert len(refs)+5<={0:9,1:8,2:6}[depth]
 qv=affine(t['scalar_affine']);hv=affine(t['decoder_affine'])
 for i,(a,b) in enumerate(refs):
  assert 0<=a<128 and 0<=b<128
  product=affine(a)&affine(b);qv^=product
  if i<prefix:hv^=product
 assert ((q^qv)&mask)==0
 assert ((h^hv)&mask)==0
 LEAVES+=1

def main():
 source=ROOT/'experiments/nonadjacent_decoders_trees.json';data=json.loads(source.read_text())
 assert not data['failures'];seen=set();circuits={}
 for item in data['certificates']:
  qp=item['q_polynomial'];hp=item['decoder_polynomial']
  assert all(not(qp>>m&1) or m.bit_count()==2 for m in range(64))
  q=poly(qp);h=poly(hp);assert polar_rank(q)==6
  check_tree(item['tree'],FULL,q,h)
  for instance in item['instances']:
   params=tuple(instance[:6]);dec=instance[6];key=params+(dec,)
   assert key not in seen;seen.add(key)
   if params not in circuits:circuits[params]=circuit(params)
   ws,actualq=circuits[params];actualh=0
   for i in range(4):
    if dec>>i&1:actualh^=ws[i]
   assert is_affine(actualq^q) and is_affine(actualh^h)
 assert len(circuits)==160 and len(seen)==2560
 for params in circuits:assert all(params+(d,) in seen for d in range(16))
 # Coverage against the separately generated exhaustive normalized chart list.
 chartlist=json.loads((ROOT/'experiments/nonadjacent_decoders_small.json').read_text())
 expected={(x['kind'],x['left'],x['right'],x['last'],x['partner'],x['gamma']) for x in chartlist['charts']}
 assert set(circuits)==expected
 files=[Path(__file__),source,ROOT/'experiments/nonadjacent_decoders_small.py',ROOT/'experiments/nonadjacent_decoders_small.json',ROOT/'experiments/nonadjacent_decoders_trees.py']
 result=dict(independent_literal_certificate_replay=True,normalized_charts=len(circuits),paid_decoder_instances=len(seen),explicit_reference_leaves=LEAVES,all_full_xor_identities=True,all_decoder_subset_identities=True,all_padded_9_8_6_budgets=True,complete_raw16_classification=False,matrix_lower18_proved=False,files={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
 (ROOT/'experiments/nonadjacent_decoders_replay.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps({k:v for k,v in result.items() if k!='files'}))
if __name__=='__main__':main()
