"""Independently verify a counterexample to a local correlation update.

This refutes only the proposed factor-four update of the coherent potential,
not the global circuit inequality or any requested gate lower bound.
"""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def parity(x):
    return x.bit_count() & 1


def values(n, gates, mask):
    result = []
    for x in range(1 << n):
        available = x
        for i, (a, b) in enumerate(gates):
            available |= (parity(a & available) * parity(b & available)) << (n + i)
        result.append(parity(mask & available))
    return result


def coherent(n, gates, f, g):
    N = 1 << n
    decoders = [values(n, gates, m) for m in range(1 << (n + len(gates)))]
    targets = [f, g, [a ^ b for a, b in zip(f, g)]]
    correlations = [[abs(sum(1 - 2 * (a ^ b) for a, b in zip(t, d)))
                     for d in decoders] for t in targets]
    return max((correlations[0][a] * correlations[1][b] * correlations[2][a ^ b], a, b)
               for a in range(len(decoders)) for b in range(len(decoders)))


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    n = 6
    f = [((x >> 0 & 1) * (x >> 3 & 1)) ^
         ((x >> 1 & 1) * (x >> 4 & 1)) ^
         ((x >> 2 & 1) * (x >> 5 & 1)) for x in range(64)]
    g = [((x >> 0 & 1) * (x >> 5 & 1)) ^
         ((x >> 1 & 1) * (x >> 3 & 1)) ^
         ((x >> 1 & 1) * (x >> 5 & 1)) ^
         ((x >> 2 & 1) * (x >> 4 & 1)) for x in range(64)]
    prefix = [(17, 6), (33, 31)]
    last = (57, 246)
    initial = coherent(n, [], f, g)
    before = coherent(n, prefix, f, g)
    after = coherent(n, prefix + [last], f, g)
    assert initial[0] == 512 and before[0] == 2048 and after[0] == 9216
    assert after[0] > 4 * before[0]
    assert after[0] < 4**3 * initial[0]
    result = dict(
        scope='Counterexample to a local coherent-correlation factor-four update only.',
        inputs=n, prefix_gates=prefix, last_gate=last,
        initial_potential=initial[0], before_potential=before[0], after_potential=after[0],
        before_maximizing_masks=before[1:], after_maximizing_masks=after[1:],
        includes_all_affine_shifts=True,
        constant_shifts_omitted_because_absolute_values_are_unchanged=True,
        local_factor_four_rule_refuted=True, global_inequality_refuted=False,
        source_sha256={str(Path(__file__).relative_to(ROOT)):
                       hashlib.sha256(Path(__file__).read_bytes()).hexdigest()})
    out = ROOT / 'certificates/first-target-coherent-local-counterexample.json'
    out.write_text(json.dumps(result, indent=2) + '\n')
    print('Exact local counterexample: 9216 > 4*2048; the global inequality is not refuted.')


if __name__ == '__main__':
    main()
