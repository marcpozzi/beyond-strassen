"""Audit a candidate expected reverse-activity bound for quadratic outputs.

This is a falsification experiment, not a proof of a lower bound.
The circuit generators are independent modulo original affine inputs.
"""
import argparse
import json
import random


class Basis:
    def __init__(self):
        self.p = {}

    def reduce(self, value):
        for bit in sorted(self.p, reverse=True):
            if value >> bit & 1:
                value ^= self.p[bit]
        return value

    def add(self, value):
        value = self.reduce(value)
        if value:
            self.p[value.bit_length()-1] = value
        return bool(value)


def xor_select(values, mask):
    result = 0
    while mask:
        bit = (mask & -mask).bit_length()-1
        result ^= values[bit]
        mask &= mask-1
    return result


def truth_inputs(n):
    return [sum(((x >> i) & 1) << x for x in range(1 << n)) for i in range(n)]


def polar_rank(table, n):
    basis = Basis()
    at = lambda x: table >> x & 1
    for i in range(n):
        basis.add(sum((at((1 << i) ^ (1 << j)) ^ at(1 << i) ^ at(1 << j) ^ at(0)) << j
                      for j in range(n)))
    return len(basis.p)


def quadratic_readouts(gates, quad):
    piv = {}
    kernel = []
    for i, gate in enumerate(gates):
        high = quad.reduce(gate)
        label = 1 << i
        while high:
            bit = high.bit_length()-1
            if bit not in piv:
                piv[bit] = (high, label)
                break
            v, lab = piv[bit]
            high ^= v
            label ^= lab
        if not high:
            kernel.append(label)
    out = [0]
    for lab in kernel:
        out += [old ^ lab for old in out]
    return out[1:]


def expected_activity(n, gates, output, seeds):
    k = len(gates)
    one = (1 << (1 << (2*k)))-1
    active = [0]*k
    multipliers = [0]*(2*k)
    for i in range(k-1, -1, -1):
        wi = one if output >> i & 1 else 0
        for j in range(i+1, k):
            for side in range(2):
                if gates[j][side] >> (n+i) & 1:
                    wi ^= multipliers[2*j+side]
        active[i] = wi
        multipliers[2*i] = wi & seeds[2*i]
        multipliers[2*i+1] = wi & seeds[2*i+1]
    return sum(a.bit_count() for a in active), 1 << (2*k)


def audit(n, k, count, seed):
    rng = random.Random(seed)
    original = truth_inputs(n)
    quad = Basis()
    quad.add((1 << (1 << n))-1)
    for t in original:
        quad.add(t)
    for i in range(n):
        for j in range(i):
            quad.add(original[i] & original[j])
    seeds = truth_inputs(2*k)
    tested = 0
    for iteration in range(count):
        values = original.copy()
        independent = Basis()
        independent.add((1 << (1 << n))-1)
        for v in values:
            independent.add(v)
        gates = []
        for i in range(k):
            for attempt in range(1000):
                limit = 1 << (n+i)
                a = rng.randrange(1, limit)
                b = rng.randrange(1, limit)
                # Mixed sparse/full feedback encourages higher-degree returns.
                if rng.randrange(3) == 0:
                    a &= (1 << n)-1
                if rng.randrange(3) == 0:
                    b &= (1 << n)-1
                gate = xor_select(values, a) & xor_select(values, b)
                if independent.add(gate):
                    gates.append((a, b))
                    values.append(gate)
                    break
            else:
                raise RuntimeError('Could not find independent gate')
        paid = values[n:]
        for out in quadratic_readouts(paid, quad):
            tested += 1
            table = xor_select(paid, out)
            rank = polar_rank(table, n)
            total, denom = expected_activity(n, gates, out, seeds)
            if rank*denom > 2*total:
                result = dict(found=True, n=n, k=k, gates=gates, output=out,
                              polar_rank=rank, expected_active_numerator=total,
                              expected_active_denominator=denom,
                              independent_gates=True, iteration=iteration,
                              quadratic_readouts_checked=tested, seed=seed)
                print(json.dumps(result, indent=2))
                return result
    result = dict(found=False, n=n, k=k, circuits=count,
                  quadratic_readouts_checked=tested, seed=seed)
    print(json.dumps(result, indent=2))
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--n', type=int, default=6)
    parser.add_argument('--k', type=int, default=6)
    parser.add_argument('--count', type=int, default=10000)
    parser.add_argument('--seed', type=int, default=37)
    args = parser.parse_args()
    audit(args.n, args.k, args.count, args.seed)
