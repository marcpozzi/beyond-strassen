"""Read only JSON. Check all supplied gates as linear-form products on both cosets."""
import json
from pathlib import Path
root=Path(__file__).resolve().parents[1]
ds=json.loads((root/'certificates/synthesis-flat-all.json').read_text())
def F(x):
    a,b,c,d,e,f,g,h=map(int,format(x,'08b')[::-1])
    return [a*e^b*g,a*f^b*h,c*e^d*g,c*f^d*h]
def parity(x):return x.bit_count()&1
for n in range(1,256):
    record=ds[str(n)]
    ops,outs=record['gates'],record['output_masks']
    assert len(ops)==6 and len(outs)==4
    pivot=n.bit_length()-1
    for x in range(256):
        # Translate x on an odd coset by the known vector with dot(n,v)=1.
        v=(1<<pivot) if parity(n&x) else 0
        y=x^v
        z=(y&((1<<pivot)-1))|((y>>(pivot+1))<<pivot)
        sig=[parity(z&u)*parity(z&w) for u,w in ops]
        bits=[parity(z&a)^parity(m&sum(q<<i for i,q in enumerate(sig))) for m,a in outs]
        # F(y+v)+F(y) is affine in y. Evaluate from its eight unit coefficients.
        const=F(v)
        correction=const.copy()
        for j in range(8):
            if y>>j&1:
                unit=1<<j
                correction=[c^b^d^e for c,b,d,e in zip(correction,F(unit),F(unit^v),const)]
        assert [a^b for a,b in zip(bits,correction)]==F(x)
print('Verified six products plus affine postprocessing on 510 affine hyperplanes (65,280 rows).')
