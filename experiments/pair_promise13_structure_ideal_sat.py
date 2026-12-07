"""Find/check a counterexample to the zero-cell ideal relaxation, not a circuit.

The four products are independent homogeneous input-linear products. The
requirement is only that their common zero set is contained in the common
zero set of a nonsingular quadratic pencil. This discards the other circuit
cells and is deliberately a stronger, potentially false relaxation.
"""
import hashlib
import json
from pathlib import Path
import subprocess
from pair_theorem_sat_audit import CNF

if not __debug__:
    raise RuntimeError("Assertions are required")

def parity(x):
    return x.bit_count() & 1

def target(x):
    a, b, c, d, e, f = [(x >> i) & 1 for i in range(6)]
    return ((a*d) ^ (b*e) ^ (c*f), (a*f) ^ (b*d) ^ (b*f) ^ (c*e))

def main():
    cnf = CNF()
    products = [([cnf.var() for _ in range(6)], [cnf.var() for _ in range(6)]) for _ in range(4)]
    for u, v in products:
        cnf.clauses += [u[:], v[:], [cnf.XOR(a,b) for a,b in zip(u,v)]]
        cnf.order(u,v)
    bad = [x for x in range(64) if any(target(x))]
    for x in bad:
        terms = []
        for u, v in products:
            a = cnf.parity([u[i] for i in range(6) if x >> i & 1])
            b = cnf.parity([v[i] for i in range(6) if x >> i & 1])
            terms.append(cnf.AND(a,b))
        cnf.clauses.append(terms)
    prefix = Path('/private/tmp/pair-promise-ideal-counterexample')
    cnf.write(prefix.with_suffix('.cnf'))
    solver = '/Users/marcospozzi/.elan/toolchains/leanprover--lean4---v4.36.0/bin/cadical'
    proc = subprocess.run([solver, '-q', '-t', '30', str(prefix.with_suffix('.cnf'))],
                          capture_output=True, text=True, timeout=40)
    text = proc.stdout + proc.stderr
    result = {'status': 'SAT' if proc.returncode == 10 else 'UNSAT' if proc.returncode == 20 else 'UNKNOWN',
              'scope': 'zero-cell ideal relaxation only, not an XOR/AND circuit',
              'bad_points': len(bad), 'primary_variables': 48,
              'variables': cnf.n, 'clauses': len(cnf.clauses)}
    if proc.returncode == 10:
        model = {}
        for line in text.splitlines():
            if line.startswith('v '):
                for i in map(int, line[2:].split()):
                    if i: model[abs(i)] = i > 0
        witness = [(sum(int(model[a]) << i for i,a in enumerate(u)),
                    sum(int(model[a]) << i for i,a in enumerate(v))) for u,v in products]
        assert all(a and b and a != b for a,b in witness)
        zeros = []
        for x in range(64):
            if not any(parity(x&a) & parity(x&b) for a,b in witness):
                zeros.append(x)
                assert target(x) == (0,0)
        result.update(products=witness, common_zeros=zeros, independently_checked_assignments=64)
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    out = Path(__file__).with_name('pair_promise13_structure_ideal_sat_results.json')
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__ == '__main__':
    main()
