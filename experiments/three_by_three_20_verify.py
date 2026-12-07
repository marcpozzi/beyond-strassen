"""Independent exhaustive verifier for depth-one search receipts, with affine terms."""
import argparse
import json
from pathlib import Path


def verify(data):
    nbytes = (1 << 18)//8
    inputs = [int.from_bytes(bytes([v])*nbytes, 'little') for v in [0xAA, 0xCC, 0xF0]]
    for j in range(3, 18):
        run = 1 << (j-3)
        inputs.append(int.from_bytes((bytes(run)+bytes([255])*run)*(nbytes//(2*run)), 'little'))
    def xor(mask):
        ans = 0
        for i, x in enumerate(inputs):
            if (mask >> i) & 1:
                ans ^= x
        return ans
    outputs = [xor(a) for a in data['output_affine_masks']]
    for u, v, w in data['gates']:
        assert 0 < u < 1 << 18 and 0 < v < 1 << 18 and 0 < w < 512
        product = xor(u) & xor(v)
        for j in range(9):
            if (w >> j) & 1:
                outputs[j] ^= product
    expected = []
    for i in range(3):
        for j in range(3):
            correct = 0
            for k in range(3):
                correct ^= inputs[3*i+k] & inputs[9+3*k+j]
            expected.append(correct)
    if data.get('projection'):
        expected = [expected[j] for j in [1,2,3,5,6,7]] + [expected[0]^expected[4], expected[4]^expected[8], 0]
    assert outputs == expected
    assert len(data['gates']) == data['best_gate_count']
    return dict(verified=True, and_gates=len(data['gates']), multiplicative_depth=1,
                assignments=1 << 18, output_bit_checks=9*(1 << 18))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    p = argparse.ArgumentParser()
    p.add_argument('receipts', type=Path, nargs='+')
    args = p.parse_args()
    for path in args.receipts:
        print(json.dumps(dict(path=str(path), **verify(json.loads(path.read_text())))))
