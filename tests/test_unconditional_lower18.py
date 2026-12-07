"""Independent mathematical, topological, and pure-kernel hygiene tests for
the unconditional 18-AND lower bound on binary 3x3 matrix multiplication:
    18 <= MC_AND(<3,3,3>) <= 21.
"""
import itertools
import json
import pathlib
import re
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'experiments'))

from three_by_three_certificate import (
    MOVES, canonical, elements, elimination_gain, hyperplanes, polar,
)


def gf2_rank(rows):
    basis = []
    for r in rows:
        v = r
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    return len(basis)


def mat3_rows(mask):
    return [(mask >> (3 * i)) & 7 for i in range(3)]


def apply_word(basis, word):
    cur = list(basis)
    for g in word:
        table = MOVES[g]
        cur = [table[m] for m in cur]
    return canonical(cur)


def strip_lean_comments(text):
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if text[i:i + 2] == '/-':
            depth += 1
            i += 2
        elif depth > 0 and text[i:i + 2] == '-/':
            depth -= 1
            i += 2
        elif depth == 0 and text[i:i + 2] == '--':
            while i < n and text[i] != '\n':
                i += 1
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == '\n':
                out.append('\n')
            i += 1
    return ''.join(out)


def verify_certificate(data, old17_map):
    records = data['records']
    root = data['root']
    if data.get('pair_premise') != [123, 174]:
        raise ValueError('unexpected pair_premise')
    if data.get('pair_lower') != 11:
        raise ValueError('expected pair_lower == 11')
    if records[root]['basis'] != [1 << i for i in range(9)]:
        raise ValueError('root is not full 3x3 basis')
    if records[root]['bound'] != 18:
        raise ValueError(f'root bound is {records[root]["bound"]}, expected 18')

    verified_bounds = {}
    for idx, rec in enumerate(records):
        basis = tuple(rec['basis'])
        bound = rec['bound']
        rule = rec['rule']
        if canonical(basis) != basis:
            raise ValueError(f'node {idx} basis not canonical')
        if rule == 'existing17':
            if basis not in old17_map:
                raise ValueError(f'node {idx} not in compact lean17 table')
            node_id, old_bound = old17_map[basis]
            if rec.get('lean17_node') != node_id or bound > old_bound:
                raise ValueError(f'node {idx} mismatched existing17 bound')
        elif rule == 'pair11':
            if bound > 11:
                raise ValueError(f'pair11 node {idx} claims bound {bound} > 11')
            if apply_word(canonical([123, 174]), rec['word']) != basis:
                raise ValueError(f'pair11 node {idx} word mismatch')
            if len(basis) != 2 or not all(gf2_rank(mat3_rows(m)) == 3 for m in elements(basis)[1:]):
                raise ValueError(f'pair11 node {idx} not full-rank nonsingular pair')
        elif rule == 'eliminate':
            if len(rec['branches']) != 1:
                raise ValueError(f'eliminate node {idx} must have 1 branch')
            br = rec['branches'][0]
            child = br['child']
            if child >= idx:
                raise ValueError(f'non-DAG edge {idx} -> {child}')
            h = tuple(br['basis'])
            if h not in set(hyperplanes(basis)):
                raise ValueError(f'eliminate node {idx} branch not a hyperplane')
            if apply_word(records[child]['basis'], br['word']) != h:
                raise ValueError(f'eliminate node {idx} word mismatch')
            gain = elimination_gain(basis, h)
            if bound > verified_bounds[child] + gain:
                raise ValueError(f'eliminate node {idx} bound {bound} exceeds {verified_bounds[child]} + {gain}')
            if gain > 0:
                extra = next(x for x in basis if x not in elements(h))
                cands = [j for j in range(18) if all(polar(m)[j] == 0 for m in h)]
                found_witness = any(
                    len(canonical([polar(extra)[j] for j in ws])) == gain
                    and not any((polar(extra)[j] >> k) & 1 for j in ws for k in ws)
                    and all(polar(extra)[j] != 0 and (polar(extra)[j] & (polar(extra)[j] - 1)) == 0 for j in ws)
                    for ws in itertools.combinations(cands, gain)
                )
                if not found_witness:
                    raise ValueError(f'eliminate node {idx} missing singleton-column private-var witness')
        elif rule == 'cut':
            expected_hps = list(hyperplanes(basis))
            if len(rec['branches']) != len(expected_hps):
                raise ValueError(f'cut node {idx} hyperplane count mismatch')
            min_child = None
            for br, expected_h in zip(rec['branches'], expected_hps):
                child = br['child']
                if child >= idx:
                    raise ValueError(f'non-DAG edge {idx} -> {child}')
                h = tuple(br['basis'])
                if h != expected_h:
                    raise ValueError(f'cut node {idx} hyperplane mismatch')
                if apply_word(records[child]['basis'], br['word']) != h:
                    raise ValueError(f'cut node {idx} word mismatch')
                cb = verified_bounds[child]
                min_child = cb if min_child is None else min(min_child, cb)
            if bound > min_child + 1:
                raise ValueError(f'cut node {idx} bound {bound} exceeds min_child + 1 = {min_child + 1}')
        else:
            raise ValueError(f'unknown rule {rule!r}')
        verified_bounds[idx] = bound
    return verified_bounds


class UnconditionalLower18Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cert = json.loads((ROOT / 'certificates/three-by-three-unconditional18-cert.json').read_text())
        old17 = json.loads((ROOT / 'certificates/three-by-three-lower-compact.json').read_text())['records'][:18]
        cls.old17_map = {tuple(r['basis']): (i, r['bound']) for i, r in enumerate(old17)}

    def test_nonsingular_pair_algebra(self):
        # 123, 174, and 123 ^ 174 = 213 are all invertible 3x3 matrices over F_2,
        # hence all three quadratic forms have full polar rank 18 on F_2^18.
        self.assertEqual(123 ^ 174, 213)
        for m in (123, 174, 213):
            self.assertEqual(gf2_rank(mat3_rows(m)), 3)
            self.assertEqual(gf2_rank(polar(m)), 18)

        # General r >= 3 contradiction threshold: 2^(4r) > 4 * 2^(3r) = 2^(3r + 2).
        self.assertFalse(2 ** (4 * 2) > 2 ** (3 * 2 + 2))
        for r in range(3, 13):
            self.assertGreater(2 ** (4 * r), 2 ** (3 * r + 2))

        # Concrete r = 3 check over F_2^6 (64 inputs):
        # f(x) = x0 x1 ^ x2 x3 ^ x4 x5 (nondegenerate, polar rank 6)
        # g(x) = x0 x2 ^ x1 x4 ^ x3 x5 ^ x0 x3 ^ x1 x2 ^ x2 x4 ^ x3 x5? Pick explicit invertible
        # 6x6 skew-symmetric pair (B_f, B_g) with det(B_f) = det(B_g) = det(B_f ^ B_g) = 1 over F_2.
        # On 3 blocks of 2 variables, take M_1 = I_3, M_2 = companion(t^3 + t + 1) on (x_even, x_odd):
        # f(u, v) = u^T I v, g(u, v) = u^T C v where C = [[0,0,1],[1,0,1],[0,1,0]] has
        # det(I) = det(C) = det(I + C) = 1 over F_2!
        def eval_f(x):
            u = [(x >> (2 * i)) & 1 for i in range(3)]
            v = [(x >> (2 * i + 1)) & 1 for i in range(3)]
            return (u[0] & v[0]) ^ (u[1] & v[1]) ^ (u[2] & v[2])

        def eval_g(x):
            u = [(x >> (2 * i)) & 1 for i in range(3)]
            v = [(x >> (2 * i + 1)) & 1 for i in range(3)]
            return (u[0] & v[2]) ^ (u[1] & (v[0] ^ v[2])) ^ (u[2] & v[1])

        # Verify all 3 polar forms have rank 6
        for fn in (eval_f, eval_g, lambda x: eval_f(x) ^ eval_g(x)):
            rows = []
            for a in range(6):
                row = 0
                for b in range(6):
                    p = fn(0) ^ fn(1 << a) ^ fn(1 << b) ^ fn((1 << a) ^ (1 << b))
                    row |= p << b
                rows.append(row)
            self.assertEqual(gf2_rank(rows), 6)

        # Check every prefix decoder a = sum_{i in S} u_i v_i ^ <w, x> satisfies Corr(g, a)^2 <= 2^(3*3) = 512.
        max_corr_sq = 0
        for S in range(8):
            for w in range(64):
                corr = 0
                for x in range(64):
                    a = 0
                    for i in range(3):
                        if (S >> i) & 1:
                            a ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
                    a ^= (w & x).bit_count() & 1
                    corr += 1 if (eval_g(x) ^ a) == 0 else -1
                max_corr_sq = max(max_corr_sq, corr * corr)
        self.assertLessEqual(max_corr_sq, 2 ** (3 * 3))
        # Confirm 4 * max_corr_sq < (2^6)^2 = 4096, ruling out a 4th gate!
        self.assertLess(4 * max_corr_sq, (2 ** 6) ** 2)

    def test_certificate_topological_replay(self):
        records = self.cert['records']
        self.assertEqual(len(records), 177)
        self.assertEqual(sum(len(r['branches']) for r in records), 1872)
        rule_counts = {}
        for r in records:
            rule_counts[r['rule']] = rule_counts.get(r['rule'], 0) + 1
        self.assertEqual(rule_counts, {'existing17': 16, 'pair11': 1, 'eliminate': 140, 'cut': 20})

        verified = verify_certificate(self.cert, self.old17_map)
        self.assertEqual(verified[self.cert['root']], 18)

    def test_certificate_corruption_negative_controls(self):
        # 1. Inflating the pair11 seed to 12 must fail verification.
        bad1 = json.loads(json.dumps(self.cert))
        pair_idx = next(i for i, r in enumerate(bad1['records']) if r['rule'] == 'pair11')
        bad1['records'][pair_idx]['bound'] = 12
        with self.assertRaises(ValueError):
            verify_certificate(bad1, self.old17_map)

        # 2. Corrupting a group word must fail verification.
        bad2 = json.loads(json.dumps(self.cert))
        bad2['records'][pair_idx]['word'] = []
        with self.assertRaises(ValueError):
            verify_certificate(bad2, self.old17_map)

        # 3. Dropping a hyperplane from a cut node must fail verification.
        bad3 = json.loads(json.dumps(self.cert))
        cut_idx = next(i for i, r in enumerate(bad3['records']) if r['rule'] == 'cut')
        bad3['records'][cut_idx]['branches'].pop()
        with self.assertRaises(ValueError):
            verify_certificate(bad3, self.old17_map)

        # 4. Inflating an eliminate node bound by +1 must fail verification.
        bad4 = json.loads(json.dumps(self.cert))
        elim_idx = next(i for i, r in enumerate(bad4['records']) if r['rule'] == 'eliminate')
        bad4['records'][elim_idx]['bound'] += 1
        with self.assertRaises(ValueError):
            verify_certificate(bad4, self.old17_map)

    def test_lean_files_pure_kernel_hygiene(self):
        new_files = [
            'OptimalQuadraticPairLower.lean',
            'ThreeByThreeUnconditional18Elimination.lean',
            'ThreeByThreeUnconditional18Cert.lean',
            'ThreeByThreeUnconditional18.lean',
        ]
        forbidden = [
            r'\bsorry\b',
            r'\badmit\b',
            r'\bnative_decide\b',
            r'\bofReduceBool\b',
            r'^\s*(?:private\s+|protected\s+)?axiom\b',
            r'@\[[^\]]*implemented_by',
            r'@\[[^\]]*extern\b',
            r'\bunsafe\s+(?:def|theorem|partial|inductive)\b',
        ]
        for fname in new_files:
            path = ROOT / 'lean' / fname
            self.assertTrue(path.exists(), f'Missing {path}')
            clean = strip_lean_comments(path.read_text())
            for pat in forbidden:
                self.assertIsNone(
                    re.search(pat, clean, flags=re.MULTILINE),
                    f'Forbidden token {pat!r} found in {fname}',
                )
        endpoint = (ROOT / 'lean/ThreeByThreeUnconditional18.lean').read_text()
        for sym in (
            'theorem three_by_three_unconditional_lower18_bits',
            'theorem three_by_three_unconditional_lower18',
            'theorem three_by_three_unconditional_bounds',
            '#print axioms three_by_three_unconditional_lower18',
        ):
            self.assertIn(sym, endpoint)


if __name__ == '__main__':
    unittest.main()
