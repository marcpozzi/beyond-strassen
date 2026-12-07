"""Exact finite algebra audits for the nine-gate local normal forms.

These checks validate polynomial identities and local singularity claims;
the general normalization/exclusion is proved in the accompanying text.
"""
from pathlib import Path
import json
import first_target9_nonflat_probe as alg
ROOT=Path(__file__).resolve().parents[1]


def setup(n):
    alg.N=n
    alg.MONS=[m for m in range(1<<n) if m.bit_count()<=2]
    alg.POINT_ROWS=[sum(int(x&m==m)<<i for i,m in enumerate(alg.MONS)) for x in range(1<<n)]
    return [1<<(1<<i) for i in range(n)]


def mul(*ps):
    out=1
    for p in ps:out=alg.pmul(out,p)
    return out


def one_case(name,n,build,plane):
    xs=setup(n)
    out=build(xs)
    u,v=(1<<i for i in plane)
    results=[]
    for cu in range(2):
        for cv in range(2):
            q=alg.fit_quad(out,u,cu,v,cv)
            if q is None:
                results.append({"constants":[cu,cv],"quadratic_completion":False})
                continue
            p=mul(alg.linear_poly(u,cu),alg.linear_poly(v,cv))
            ranks=[alg.polar_rank(q),alg.polar_rank(q^p)]
            assert max(ranks)<n
            results.append({"constants":[cu,cv],"quadratic_completion":True,
                            "completion_ranks":ranks})
    return {"name":name,"variables":n,"promise_plane_indices":plane,"cases":results}


def normal_forms():
    xs=setup(6);a,b,c,d,e,f=xs
    Q=mul(c,d)^mul(e,f)
    C=Q^mul(a,b)^mul(a,b,c)
    checks=[]
    for lam in range(2):
        for mu in range(2):
            q=Q^mul(a,b)^(mul(a,c) if mu else 0)^(mul(b,c) if lam else 0)^(c if lam and mu else 0)
            assert alg.polar_rank(q)==6
            for eta in range(2):
                for theta in range(2):
                    p=mul(a^(c if lam^eta else 0)^eta,b^(c if mu^theta else 0)^theta)
                    assert alg.polar_rank(q^p)==4
                    assert mul(C^q,1^p)==0
                    case={"lambda":lam,"mu":mu,"eta":eta,"theta":theta}
                    if lam^eta:
                        Cr=alg.restriction(C,1,eta);qr=alg.restriction(q,1,eta);pr=alg.restriction(p,1,eta)
                        assert alg.degree(Cr)<=2 and Cr^qr==pr
                        assert alg.polar_rank(Cr)==alg.polar_rank(qr)==4
                        case["restriction"]="a=eta"
                    elif mu^theta:
                        Cr=alg.restriction(C,2,theta);qr=alg.restriction(q,2,theta);pr=alg.restriction(p,2,theta)
                        assert alg.degree(Cr)<=2 and Cr^qr==pr
                        assert alg.polar_rank(Cr)==alg.polar_rank(qr)==4
                        case["restriction"]="b=theta"
                    else:case["restriction"]="three full private fibers"
                    checks.append(case)
    return checks


def main():
    cases=[]
    cases.append(one_case("full-output incoming star",6,
        lambda x:mul(x[4],x[5])^mul(x[0],x[1])^mul(x[2],x[3]^mul(x[0],x[1]),1^x[4]),[2,4]))
    cases.append(one_case("omitted gate, no parent, one feedback source",6,
        lambda x:mul(x[0],x[1])^mul(x[4],x[5])^mul(x[2],x[3]^mul(x[0],x[1]),x[4]),[2,4]))
    cases.append(one_case("omitted gate, same parent and feedback source",6,
        lambda x:mul(x[0],x[1])^mul(x[4],x[5])^mul(mul(x[2],x[3]^mul(x[0],x[1]))^mul(x[0],x[1]),x[4]),[2,4]))
    cases.append(one_case("omitted gate, rank-four feedback combination",8,
        lambda x:mul(x[0],x[1])^mul(x[2],x[3])^mul(x[6],x[7])^mul(mul(x[4],x[5]^mul(x[0],x[1])^mul(x[2],x[3]))^mul(x[0],x[1]),x[6]),[4,6]))
    cases.append(one_case("two later labels, no earlier parent",6,
        lambda x:mul(x[4],x[5])^mul(x[0],x[1],x[4])^mul(x[2],x[3]^mul(x[0],x[1]),1^x[4]),[2,4]))
    cases.append(one_case("two later labels, earlier parent present",8,
        lambda x:mul(x[4],x[5])^mul(x[6],x[7])^mul(x[0],x[1],x[6])^mul(x[2],x[3]^mul(x[0],x[1])^mul(x[4],x[5]),1^x[6]),[2,6]))
    result={"scope":"Finite audits of local normal-form identities; not a substitute for the written general proof",
            "forward_star_affine_normal_forms":normal_forms(),"impossible_local_patterns":cases,
            "matrix_lower18_proved":False}
    (ROOT/'certificates/first-target9-local-checks.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({"normal_forms":len(result['forward_star_affine_normal_forms']),
                      "local_patterns":len(cases),"promise_cases":sum(len(c['cases']) for c in cases),
                      "all_checked":True}))

if __name__=='__main__':main()
