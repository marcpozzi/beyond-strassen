"""Generate checkable inverse witnesses for the 512 bilinear completions."""
import argparse
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]

def combine(a, rows):
    z=0
    for i,r in enumerate(rows):
        if a>>i&1:z^=r
    return z

def inverse(rows):
    n=len(rows); w=[r|(1<<(n+i)) for i,r in enumerate(rows)]
    for j in range(n):
        i=next(i for i in range(j,n) if w[i]>>j&1)
        w[i],w[j]=w[j],w[i]
        for i in range(n):
            if i!=j and w[i]>>j&1:w[i]^=w[j]
    assert [r&511 for r in w]==[1<<i for i in range(n)]
    result=[r>>n for r in w]
    assert [combine(r,result) for r in rows]==[1<<i for i in range(n)]
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true',
                        help='check the generated Lean source without modifying it')
    args = parser.parse_args()
    data=json.loads((ROOT/'certificates/compatible-specific-scalar-suffix.json').read_text())
    operations=[data['promise_operands']]+data['prefix_gate_operands']
    base=data['entries'][0]['bilinear_rows']
    rows=[]
    for i in range(9):
        terms=[str(base[i])]
        for j,(a,b) in enumerate(operations):
            if a>>i&1:terms.append(f'(if t.getLsbD {j} then {b>>9} else 0)')
        rows.append(' ^^^ '.join(terms))
    certificates=[]
    for entry in data['entries']:
        M=entry['bilinear_rows']; selected=entry['minor5']['B_indices']
        free=[i for i in range(9) if i not in entry['minor5']['A_indices']]
        P=[sum((j==i)*(1<<k) for k,j in enumerate(selected)) for i in range(9)]
        K=[combine(M[i],P)^sum((j==i)*(1<<(5+k)) for k,j in enumerate(free)) for i in range(9)]
        D=inverse(K)
        assert [r&31 for r in K]==[combine(r,P) for r in M]
        certificates.append('('+','.join('['+','.join(map(str,r))+']' for r in [K,D,P])+')')
    source="""import CompatibleLinearCertificates

/-! The actual512 quadratic completions of the fixed eight-product prefix.
Each small inverse witness embeds its kernel in four bits. The kernel
checks all row identities; the certificate generator is not trusted.
Bit zero selects the promise product; bits one through eight select the
fixed prefix products in their recorded order. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000
namespace BeyondStrassen.CompatibleFixedPrefixMatrices
open CompatibleBilinearCorrelation CompatibleLinearCertificates

def matrices (t : V) : List V :=
  ["""+',\n   '.join(rows)+"""]

private def witnesses : Array (List V × List V × List V) := #[
  """+',\n  '.join(certificates)+"""]

private def witness (t : V) : List V × List V × List V := witnesses[t.toNat]!

private theorem checked_inverse : ∀ t : V,
    (witness t).1.map (matApply (witness t).2.1) = unitRows ∧
    (witness t).1.map (fun v => v &&& 31#9) = (matrices t).map (matApply (witness t).2.2) := by
  decide

theorem matrices_length (t : V) : (matrices t).length = 9 := by rfl

theorem kernel_size_bound (t : V) : kernelSize (matrices t) ≤ 16 :=
  kernelSize_le_of_inverse _ _ _ _ (checked_inverse t).1 (checked_inverse t).2

#print axioms kernel_size_bound
end BeyondStrassen.CompatibleFixedPrefixMatrices
"""
    target = ROOT/'lean/CompatibleFixedPrefixMatrices.lean'
    if args.check:
        if target.read_text() != source:
            raise SystemExit('Generated certificate does not match the checked Lean source.')
        print('All 512 inverse witnesses reproduce the checked Lean source exactly.')
    else:
        target.write_text(source)
        print('Generated 512 inverse witnesses for actual bilinear completion matrices.')

if __name__=='__main__': main()
