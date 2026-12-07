"""Export and exhaustively verify the known 21-AND symmetric-pair circuit.

All 2^18 inputs are evaluated simultaneously as Python integer truth tables.
Only standard-library modules are used. This is an upper-bound verification,
not a claim of a new 21-gate algorithm.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def circuit():
    gates, names = [], []
    def add(name, left, right):
        i = len(gates)
        gates.append([left, right])
        names.append(name)
        return 1 << i
    def a(i, j): return 1 << (3*i+j)
    def b(i, j): return 1 << (9+3*i+j)
    pregates = {(i, j): add(f'H{i}{j}', a(i, j), a(j, i))
                for i in range(3) for j in range(i+1, 3)}
    outputs = [0]*9
    for c in range(3):
        pairs = {(i, j): add(f'G{i}{j}_{c}', a(i, j) ^ b(i, c), a(j, i) ^ b(j, c))
                 for i in range(3) for j in range(i+1, 3)}
        for i in range(3):
            linear = a(i, i)
            for j in range(3):
                if i != j:
                    linear ^= a(j, i) ^ b(j, c)
            output = add(f'D{i}_{c}', linear, b(i, c))
            for j in range(3):
                if i != j:
                    p = tuple(sorted((i, j)))
                    output ^= pairs[p] ^ pregates[p]
            outputs[3*i+c] = output
    return dict(inputs=18, gates=gates, gate_names=names, outputs=outputs,
                output_affine_masks=[0]*9, multiplicative_depth=1)


def xor_selected(mask, values):
    value = 0
    for i, x in enumerate(values):
        if (mask >> i) & 1:
            value ^= x
    return value


def verify(c):
    nbytes = (1 << 18)//8
    inputs = [int.from_bytes(bytes([v])*nbytes, 'little') for v in [0xAA, 0xCC, 0xF0]]
    for j in range(3, 18):
        run = 1 << (j-3)
        inputs.append(int.from_bytes((bytes(run)+bytes([255])*run)*(nbytes//(2*run)), 'little'))
    assert len(c['gates']) == 21
    assert all(0 < u < 1 << 18 and 0 < v < 1 << 18 for u, v in c['gates'])
    gates = [xor_selected(u, inputs) & xor_selected(v, inputs) for u, v in c['gates']]
    for i in range(3):
        for j in range(3):
            expected = 0
            for k in range(3):
                expected ^= inputs[3*i+k] & inputs[9+3*k+j]
            actual = xor_selected(c['outputs'][3*i+j], gates)
            assert actual == expected, (i, j, (actual ^ expected).bit_count())
    return dict(and_gates=21, multiplicative_depth=1, input_assignments=1 << 18,
                scalar_output_checks=9*(1 << 18), verified=True,
                novelty_claim=False)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    c = circuit()
    (ROOT/'certificates/three-by-three-upper-21.json').write_text(json.dumps(c, indent=2)+'\n')
    print(json.dumps(verify(c), indent=2))
