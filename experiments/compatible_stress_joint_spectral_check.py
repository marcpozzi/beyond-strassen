"""Literal Walsh check of a two-gate obstruction to a joint norm potential.

The latter two outputs are cubic. This refutes the unrestricted all-output
norm inequality, not the compatible-completion quadratic-pair inequality.
"""
from fractions import Fraction
from pathlib import Path
import hashlib,json

ROOT=Path(__file__).resolve().parents[1]

def anf(values):
    coeffs=values[:]
    for i in range(4):
        for m in range(16):
            if m>>i&1:coeffs[m]^=coeffs[m^(1<<i)]
    return [m for m,z in enumerate(coeffs) if z]

def walsh_l1(values):
    # Direct character sum, independent of the searcher's Walsh transform.
    spectrum=[sum(1 if values[x]^((x&s).bit_count()&1)==0 else -1
                  for x in range(16)) for s in range(16)]
    return spectrum,Fraction(sum(abs(v) for v in spectrum),16)

def check():
    tables=[[],[],[]];quadratic_control=[[],[],[]]
    for x in range(16):
        a,b,c,d=[x>>i&1 for i in range(4)]
        f=a&b;g=c&(d^f)
        for i,z in enumerate([f,g,f^g]):tables[i].append(z)
        for i,z in enumerate([f,c&d,f^(c&d)]):quadratic_control[i].append(z)
    spectra=[];norms=[];anfs=[]
    for table in tables:
        spectrum,norm=walsh_l1(table);spectra.append(spectrum);norms.append(norm);anfs.append(anf(table))
    assert norms==[2,3,3]
    assert anfs==[[3],[7,12],[3,7,12]]
    product=norms[0]*norms[1]*norms[2]
    assert product==18 and product>4**2
    control=[walsh_l1(table)[1] for table in quadratic_control]
    assert control==[2,2,4] and control[0]*control[1]*control[2]==4**2
    sources=['experiments/compatible_stress_joint_spectral.cpp',
             'experiments/compatible_stress_joint_spectral_check.py']
    result={'scope':'Counterexample to the joint Walsh-L1 product bound for arbitrary outputs',
        'n':4,'gate_count':2,'gates':['F=a*b','G=c*(d+F)'],
        'output_anf_masks':anfs,'output_degrees':[2,3,3],
        'walsh_spectra':spectra,'walsh_l1_norms':[str(z) for z in norms],
        'norm_product':str(product),'proposed_bound':16,
        'quadratic_control_norms':[str(z) for z in control],
        'refutes_quadratic_pair_inequality':False,
        'source_sha256':{p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in sources}}
    (ROOT/'certificates/compatible-stress-joint-spectral.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['gates','walsh_l1_norms','norm_product','proposed_bound','output_degrees']},indent=2))

if __name__=='__main__':check()
