"""Truth-table audit of the lambda=1 raw-rank17 decoderwise normalization.
A finite audit of identities, not a proof of universal circuit classification.
"""
import random,json,hashlib
from pathlib import Path
from gate9_lowrank_identity_check import inputs,total,select


def main():
    rng=random.Random(170905);r=8;n=17;x=inputs(n);one=(1<<(1<<n))-1
    audits=0;leaf_count=0;families=[]
    for count in range(8):
        prior=1+count%6
        aa=[x[2*i]^(one if rng.randrange(2) else 0) for i in range(r)]
        bb=[x[2*i+1]^(one if rng.randrange(2) else 0) for i in range(r)]
        Q=[a&b for a,b in zip(aa,bb)];q0=total(Q)
        raw_affine=select(x[:16],rng.randrange(1<<16))^(one if rng.randrange(2) else 0)
        u=raw_affine^select(Q[:prior],rng.randrange(1<<prior))
        tau=x[16]^u
        ab=[0]*prior+[rng.randrange(4) for _ in range(prior,r)]
        if not any(ab):ab[-1]=1
        Ks=[];Ms=[]
        for i,c in enumerate(ab):
            alpha=c&1;beta=c>>1
            Ks.append((bb[i] if alpha else 0)^(aa[i] if beta else 0)^(one if alpha&beta else 0))
            Ms.append(aa[i] if alpha else bb[i])
            if c:assert Q[i]==Ks[-1]&Ms[-1]
        kappa=rng.randrange(2);nu=rng.randrange(2)
        L=total(Ks)^(one if nu else 0)
        zeta=tau&(L^(one if kappa else 0));w=tau&L
        actual=[]
        for i,c in enumerate(ab):
            actual.append((aa[i]^(zeta if c&1 else 0))&(bb[i]^(zeta if c&2 else 0)))
            assert actual[-1]==Q[i]^(zeta&Ks[i])
        gamma=nu^kappa^1;rho=kappa&nu
        assert total(actual)^(w if gamma else 0)^(tau if rho else 0)==q0
        # All selected original paid wires, plus both possible free-t coefficients.
        for mask in range(1<<(r+1)):
            eta=(mask>>r)&1;I=[i for i in range(prior,r) if mask>>i&1]
            J=[i for i in range(prior,r) if not mask>>i&1]
            KI=total(Ks[i] for i in I);KJ=total(Ks[i] for i in J)
            for free_t in range(2):
                a=select(actual,mask)^(w if eta else 0)^(x[16] if free_t else 0)
                A=select(Q,mask)^(u if free_t else 0)
                domain0=L if kappa else one^L
                coeff=free_t^(eta&kappa)
                expected=A^(tau if coeff else 0)
                assert not ((a^expected)&domain0)
                leaf_count+=1
                domain1=one^domain0
                activeI=[i for i in I if ab[i]];activeJ=[i for i in J if ab[i]]
                if not activeI or not activeJ:
                    kval=0 if not activeI else (kappa^1^nu)
                    assert not ((KI^(one if kval else 0))&domain1)
                    coeff=free_t^(eta&(kappa^1))^kval
                    expected=A^(tau if coeff else 0)
                    assert not ((a^expected)&domain1)
                    leaf_count+=1
                else:
                    pi=activeI[0];pj=activeJ[0]
                    def group_ref(group,pivot):
                        return [Ks[i]&(Ms[i]^Ms[pivot]) if ab[i] else Q[i] for i in group if i!=pivot]
                    refI=group_ref(I,pi);refJ=group_ref(J,pj)
                    refs=Q[:prior]+refI+refJ
                    assert len(refs)==6
                    for kval in range(2):
                        other=kappa^1^nu^kval
                        domain=domain1&(KI if kval else one^KI)
                        assert domain.bit_count()==1<<(n-2)
                        aff=(Ms[pi] if kval else 0)^(Ms[pj] if other else 0)
                        assert not ((q0^total(refs)^aff)&domain)
                        selected=total(refI)^(Ms[pi] if kval else 0)
                        assert not ((select(Q,mask)^select(Q[:prior],mask)^selected)&domain)
                        coeff=free_t^(eta&(kappa^1))^kval
                        expected=select(Q[:prior],mask)^selected^(u if free_t^coeff else 0)^(x[16] if coeff else 0)
                        assert not ((a^expected)&domain)
                        leaf_count+=1
                audits+=1
        families.append(dict(prior=prior,active_coefficients=ab,kappa=kappa,nu=nu))
    result=dict(scope='Literal lambda=1 normalization identities on17rawinputs; not a universal circuit enumeration or Lean endpoint',assignments_per_family=1<<n,families=families,decoders_checked=audits,tree_leaves_checked=leaf_count,lower18_proved=False)
    sources=['experiments/gate9_lowrank_rank17_check.py','experiments/gate9_lowrank_rank17_proof.txt']
    result['source_sha256']={p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in sources}
    Path('certificates/gate9-lowrank-rank17-identities.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ['families','source_sha256']}))

if __name__=='__main__':main()
