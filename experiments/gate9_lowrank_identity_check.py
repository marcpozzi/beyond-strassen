"""Independent literal truth-table audit of the new surplus-one identities.
This checks normalization identities, not all nine-gate circuits or lower18.
"""
from pathlib import Path
import json
import hashlib


def inputs(n):
    out=[]
    for i in range(n):
        block='0'*(1<<i)+'1'*(1<<i)
        # Big-integer bit order is immaterial provided all coordinates agree.
        out.append(int((block*(1<<(n-i-1)))[::-1],2))
    return out


def total(seq):
    out=0
    for x in seq: out ^=x
    return out


def select(seq,mask):
    return total(x for i,x in enumerate(seq) if mask>>i&1)


def main():
    r=8;n=16;x=inputs(n);one=(1<<(1<<n))-1
    cases=0;leaves=0;patterns=[]
    for t in range(1,7):
        m=r-t-1
        hs=[x[2*j]&x[2*j+1] for j in range(t)]
        H=total(hs);c=x[2*t];f=x[2*t+1]
        ds=[x[2*t+2+2*i] for i in range(m)]
        es=[x[2*t+3+2*i] for i in range(m)]
        D=total(ds);z=c&H
        vs=[d&(e^z) for d,e in zip(ds,es)]
        w=(c^D)&(f^z)
        wires=hs+[z]+vs+[w]
        q0=H^total(d&(e^f) for d,e in zip(ds,es))^(c&f)
        assert total(wires)==q0
        count0=count1=0
        for mask in range(1<<(r+1)):
            a=select(wires,mask)
            A=select(hs,mask);alpha=(mask>>t)&1;beta=(mask>>r)&1
            I=(mask>>(t+1))&((1<<m)-1)
            old_subset=total(ds[i]&es[i] for i in range(m) if I>>i&1)
            expect0=A^old_subset^((D&f) if beta else 0)
            assert not ((a^expect0)&(one^c))
            qref0=hs+[ds[i]&es[i] for i in range(m)]+[D&f]
            assert len(qref0)==8
            assert not ((q0^total(qref0))&(one^c))
            leaves+=1
            K=I^(((1<<m)-1) if beta else 0)
            L=select(ds,K)
            us=[d&(e^f) for d,e in zip(ds,es)]
            expect1=A^select(us,I)^((f if beta else 0)^(L&f))^((H if alpha^beta else 0)^(L&H))
            assert not ((a^expect1)&c)
            if not K:
                expect=A^select(us,I)^(f if beta else 0)^(H if alpha^beta else 0)
                assert not ((a^expect)&c)
                assert not ((q0^H^total(us)^f)&c)
                assert len(hs)+len(us)==7
                leaves+=1;count0+=1
            else:
                j=(K&-K).bit_length()-1
                refs1=[ds[i]&(es[i]^es[j]) for i in range(m) if i!=j and K>>i&1]
                refs2=[us[i] for i in range(m) if not K>>i&1]
                refs=hs+refs1+refs2
                assert len(refs)==6
                for delta in [0,1]:
                    domain=c&(L if delta else one^L)
                    assert domain.bit_count()==1<<(n-2)
                    q_aff=f^((es[j]^f) if delta else 0)
                    assert not ((q0^total(refs)^q_aff)&domain)
                    sub=total(refs1)^((es[j]^f) if delta else 0) if not beta else total(refs2)
                    assert not ((select(us,I)^sub)&domain)
                    expect=A^sub^(f if beta^delta else 0)^(H if alpha^beta^delta else 0)
                    assert not ((a^expect)&domain)
                    leaves+=1
                count1+=1
            cases+=1
        patterns.append(dict(centers=t,leaves=m,decoders_constant_second_switch=count0,decoders_nonconstant_second_switch=count1))
    result=dict(scope='Literal truth tables for generalized active-quartic identities and all paid-wire decoders; no unrestricted classification claim',input_bits=n,assignments=1<<n,decoders_checked=cases,decision_tree_leaves_checked=leaves,families=patterns,lower18_proved=False)
    sources=['experiments/gate9_lowrank_identity_check.py','experiments/gate9_lowrank_reduction.txt','experiments/gate9_lowrank_full_chart.cpp']
    result['source_sha256']={p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in sources}
    Path('certificates/gate9-lowrank-identities.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ['source_sha256','families']}))

if __name__=='__main__':main()
