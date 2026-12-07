"""Small exact probe of the proposed surplus-one scalar dichotomy.

This is exploratory. A is tested by a necessary rank-two-generator
condition; B is tested exactly in dimension four.
"""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]


def span(gs):
    out = [0]
    for g in gs:
        if g not in out:
            out += [x ^ g for x in out]
    return out


def basis(gs):
    out = {}
    for g in gs:
        while g:
            p = g.bit_length() - 1
            if p in out:
                g ^= out[p]
            else:
                out[p] = g
                break
    return out


def reduce(g, bs):
    for p in sorted(bs, reverse=True):
        if g >> p & 1:
            g ^= bs[p]
    return g


def coeffs(f, n):
    out = [(f >> i) & 1 for i in range(1 << n)]
    for i in range(n):
        for x in range(1 << n):
            if x >> i & 1:
                out[x] ^= out[x ^ (1 << i)]
    return out


def quadratic(f, n):
    cs = coeffs(f, n)
    return all(not c or m.bit_count() <= 2 for m, c in enumerate(cs))


def polar_rank(f, n):
    rows = [0] * n
    for m, c in enumerate(coeffs(f, n)):
        if c and m.bit_count() == 2:
            i = (m & -m).bit_length() - 1
            j = (m ^ (1 << i)).bit_length() - 1
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    return len(basis(rows))


def table(fun, n):
    return sum(fun(x) << x for x in range(1 << n))


def restrict(f, n, u, c):
    pivot = (u & -u).bit_length() - 1
    indices = [i for i in range(n) if i != pivot]
    out = 0
    for y in range(1 << (n - 1)):
        x = sum(((y >> j) & 1) << i for j, i in enumerate(indices))
        x |= (c ^ ((x & u).bit_count() & 1)) << pivot
        out |= ((f >> x) & 1) << y
    return out


def main():
    n = 4
    affine_gens = [(1 << (1 << n)) - 1] + [table(lambda x, i=i: (x >> i) & 1, n) for i in range(n)]
    affine = span(affine_gens)
    affine_basis = basis(affine_gens)
    f = table(lambda x: ((x & 1) & ((x >> 1) & 1)) ^
              (((x >> 2) & 1) & ((x >> 3) & 1)), n)
    # All distinct first products modulo free affine corrections.
    firsts = {reduce(a & b, affine_basis) for a in affine for b in affine}
    firsts.discard(0)
    affine3 = basis([(1 << 8) - 1] + [table(lambda x, i=i: (x >> i) & 1, 3) for i in range(3)])
    stats = dict(first_products=len(firsts), second_products=0, successful_prefixes=0,
                 failed_A_necessary=0, failed_both=0)
    witness = None
    for w1 in sorted(firsts):
        old = span(affine_gens + [w1])
        old_basis = basis(old)
        seconds = {reduce(a & b, old_basis) for a in old for b in old}
        seconds.discard(0)
        for w2 in sorted(seconds):
            stats['second_products'] += 1
            old2 = span(affine_gens + [w1, w2])
            bs2 = basis(old2)
            target = reduce(f, bs2)
            if target == 0:
                continue
            last = next(((a, b) for a in old2 for b in old2 if reduce(a & b, bs2) == target), None)
            if last is None:
                continue
            stats['successful_prefixes'] += 1
            ws = [w1, w2, f]
            quadratics = [g for g in span(ws) if quadratic(g, n)]
            ranktwo = [g for g in quadratics if polar_rank(g, n) == 2]
            if len(basis(ranktwo)) >= 2:
                continue
            stats['failed_A_necessary'] += 1
            good = []
            for u in range(1, 1 << n):
                for c in (0, 1):
                    cuts = [restrict(w, n, u, c) for w in ws]
                    if all(quadratic(w, n - 1) for w in cuts):
                        reduced = [reduce(w, affine3) for w in cuts]
                        if len(basis(reduced)) <= 1:
                            good.append((u, c))
            if not good:
                stats['failed_both'] += 1
                witness = dict(w1=w1, w2=w2, target=f, last_operands=last,
                               anf_wires=[[m for m,c in enumerate(coeffs(w,n)) if c] for w in ws])
                break
        if witness:
            break
    result = dict(scope='n=4,k=3, all gate functions modulo preceding affine closure',
                  A_only_necessary_condition_checked=True, statistics=stats,
                  counterexample=witness, general_dichotomy_proved=False)
    path = ROOT / 'experiments/gate_lowrank_formal_surplus_probe.json'
    path.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
