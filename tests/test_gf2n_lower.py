"""Independent mathematical, algebraic, exhaustive-circuit, and pure-kernel
hygiene tests for:
  - lean/NonsingularSpaceLower.lean: r + d <= MC_AND for d-dim nonsingular quadratic spaces
  - lean/FieldMulLower.lean: 2n <= MC_AND for all division bilinear maps (n >= 3),
    exact MC_AND(GF(2^2)) = 3, exact MC_AND(GF(2^3)) = 6,
    8 <= MC_AND(GF(2^4)) <= 9, and AES 16 <= MC_AND(GF(2^8)) <= 27.
"""
import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]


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


def gf_mul(n, poly, a, b):
    res = 0
    cur = b
    for i in range(n):
        if (a >> i) & 1:
            res ^= cur
        top = (cur >> (n - 1)) & 1
        cur = (cur << 1) & ((1 << n) - 1)
        if top:
            cur ^= poly
    return res


def mat3_mul(m1, m2):
    out = 0
    for i in range(3):
        for j in range(3):
            s = 0
            for k in range(3):
                s ^= ((m1 >> (3 * i + k)) & 1) & ((m2 >> (3 * k + j)) & 1)
            out |= s << (3 * i + j)
    return out


def mat3_polar_rows(mask):
    """18x18 alternating polar matrix of q(mask) on F_2^18."""
    rows = [0] * 18
    for k in range(3):
        for i in range(3):
            for j in range(3):
                if (mask >> (3 * i + j)) & 1:
                    u = 3 * i + k
                    v = 9 + 3 * k + j
                    rows[u] |= 1 << v
                    rows[v] |= 1 << u
    return rows


def bilinear_polar_rows(n, mul_fn, c):
    """2n x 2n alternating polar matrix of f_c(a, b) = <c, mul_fn(a, b)>."""
    rows = [0] * (2 * n)
    for p in range(n):
        for q in range(n):
            prod = mul_fn(1 << p, 1 << q)
            bit = (prod & c).bit_count() & 1
            if bit:
                rows[p] |= 1 << (n + q)
                rows[n + q] |= 1 << p
    return rows


def eval_bilinear_circuit(la_list, lb_list, d_list, a, b):
    gates = []
    for la, lb in zip(la_list, lb_list):
        ga = (la & a).bit_count() & 1
        gb = (lb & b).bit_count() & 1
        gates.append(ga & gb)
    out = 0
    for i, dm in enumerate(d_list):
        bit = 0
        for t, g in enumerate(gates):
            if (dm >> t) & 1:
                bit ^= g
        out |= bit << i
    return out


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


def parse_nat_match_table(src, def_name, expected_len):
    m = re.search(rf'def\s+{def_name}\b.*?(?=\n\n|\nprivate\s+|\ndef\s+|\ntheorem\s+)', src, flags=re.DOTALL)
    if not m:
        raise ValueError(f'Could not locate definition {def_name}')
    block = m.group(0)
    entries = {}
    for g1, g2, g3 in re.findall(r'\|\s*(?:⟨(\d+),\s*_⟩|(\d+))\s*=>\s*(\d+)', block):
        idx = int(g1 if g1 else g2)
        entries[idx] = int(g3)
    if len(entries) != expected_len:
        raise ValueError(f'{def_name}: expected {expected_len} entries, parsed {len(entries)}')
    return [entries[i] for i in range(expected_len)]


class NonsingularSpacesAndGF2nTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ns_src = (ROOT / 'lean/NonsingularSpaceLower.lean').read_text()
        cls.fm_src = (ROOT / 'lean/FieldMulLower.lean').read_text()

    def test_dim3_space_D_invertibility_and_inverses(self):
        I3 = (1 << 0) | (1 << 4) | (1 << 8)
        D = [95, 161, 267]
        expected_invs = {
            95: 244,
            161: 161,
            254: 443,
            267: 282,
            340: 85,
            426: 335,
            501: 494,
        }
        for c in range(1, 8):
            mask = 0
            for i in range(3):
                if (c >> i) & 1:
                    mask ^= D[i]
            self.assertIn(mask, expected_invs)
            inv = expected_invs[mask]
            self.assertEqual(mat3_mul(mask, inv), I3)
            self.assertEqual(mat3_mul(inv, mask), I3)
            self.assertEqual(gf2_rank(mat3_polar_rows(mask)), 18)

        # Negative control: rank-1 mask 1 (top-left entry only) has polar rank 6 < 18
        self.assertEqual(gf2_rank(mat3_polar_rows(1)), 6)

    def test_gf2n_field_axioms_and_hardcoded_inverse_tables(self):
        # Verify GF(2^n) fields for n = 2, 3, 4, 8 and negative controls on reducible polys
        specs = [
            ('gf4InvChunks', 2, 0b11, 1, 4),
            ('gf8InvChunks', 3, 0b011, 1, 8),
            ('gf16InvChunks', 4, 0b0011, 1, 16),
            ('aesInvChunks', 8, 0x1b, 16, 16),
        ]
        for def_name, n, poly, num_chunks, chunk_size in specs:
            m = re.search(rf'def\s+{def_name}\b.*?(?=\n\n)', self.fm_src, flags=re.DOTALL)
            self.assertIsNotNone(m, f'Missing {def_name}')
            chunks = {}
            for idx_s, list_s in re.findall(r'\|\s*(\d+)\s*=>\s*\[([^\]]*)\]', m.group(0)):
                chunks[int(idx_s)] = [int(x.strip()) for x in list_s.split(',') if x.strip()]
            self.assertEqual(len(chunks), num_chunks)
            invs = []
            for q in range(num_chunks):
                self.assertEqual(len(chunks[q]), chunk_size)
                invs.extend(chunks[q])
            self.assertEqual(len(invs), 1 << n)
            self.assertEqual(invs[0], 0)
            for a in range(1, 1 << n):
                b = invs[a]
                self.assertGreater(b, 0)
                self.assertLess(b, 1 << n)
                self.assertEqual(gf_mul(n, poly, b, a), 1, f'{def_name} failed at a={a}')
                self.assertEqual(gf_mul(n, poly, a, b), 1, f'{def_name} failed comm at a={a}')

        # Negative controls: reducible polynomials x^n + 1 (poly = 1) have zero divisors (x+1)*(1+x+...+x^(n-1)) = 0
        for n in (2, 3, 4, 8):
            self.assertEqual(gf_mul(n, 1, 0b11, (1 << n) - 1), 0)

    def test_all_nonzero_functionals_have_full_polar_rank_2n(self):
        # Test GF(2^2), GF(2^3), GF(2^4), AES GF(2^8): EVERY nonzero functional has polar rank 2n!
        for n, poly in [(2, 3), (3, 3), (4, 3), (8, 0x1b)]:
            mul_fn = lambda a, b, n=n, poly=poly: gf_mul(n, poly, a, b)
            for c in range(1, 1 << n):
                rows = bilinear_polar_rows(n, mul_fn, c)
                self.assertEqual(gf2_rank(rows), 2 * n, f'Rank drop at n={n}, c={c}')

        # Also test a NON-COMMUTATIVE, NON-ASSOCIATIVE division bilinear map on F_2^3:
        # mu(a, b) = a * b^2 in GF(2^3) (Frobenius squaring is F_2-linear!).
        sq = lambda b: gf_mul(3, 3, b, b)
        noncomm_mul = lambda a, b: gf_mul(3, 3, a, sq(b))
        # Confirm it is bilinear, non-commutative, non-associative, and division!
        self.assertNotEqual(noncomm_mul(2, 3), noncomm_mul(3, 2))
        self.assertNotEqual(noncomm_mul(noncomm_mul(2, 3), 5), noncomm_mul(2, noncomm_mul(3, 5)))
        for a in range(1, 8):
            for b in range(1, 8):
                self.assertNotEqual(noncomm_mul(a, b), 0)
        for c in range(1, 8):
            self.assertEqual(gf2_rank(bilinear_polar_rows(3, noncomm_mul, c)), 6)

    def test_hyperplane_peeling_induction_preserves_nonsingularity(self):
        # Verify on d = 3, r = 3 (GF(2^3)): for every nonzero gamma in F_2^3, the peeled
        # 2-dim hyperplane built in nonsingular_space_lower_r_plus_d remains nonsingular!
        mul3 = lambda a, b: gf_mul(3, 3, a, b)
        for gamma in range(1, 8):
            i0 = next(i for i in range(3) if (gamma >> i) & 1)
            others = [i for i in range(3) if i != i0]
            # New basis functionals c_new[0], c_new[1] in F_2^3
            c_new = []
            for j in others:
                if (gamma >> j) & 1:
                    c_new.append((1 << j) ^ (1 << i0))
                else:
                    c_new.append(1 << j)
            # Check all 3 nonzero combinations of c_new are nonzero and have polar rank 6
            for mask in (1, 2, 3):
                comb = (c_new[0] if mask & 1 else 0) ^ (c_new[1] if mask & 2 else 0)
                self.assertNotEqual(comb, 0)
                self.assertEqual(gf2_rank(bilinear_polar_rows(3, mul3, comb)), 6)

    def test_karatsuba_upper_bounds_exhaustive(self):
        circuits = [
            ('GF(4)', 2, 3, 'gf4KarLA', 'gf4KarD', 3),
            ('GF(8)', 3, 3, 'gf8KarLA', 'gf8KarD', 6),
            ('GF(16)', 4, 3, 'gf16KarLA', 'gf16KarD', 9),
            ('AES GF(256)', 8, 27, 'aesKarLA', 'aesKarD', 27),
        ]
        for name, n, poly, la_name, d_name, k in circuits:
            la = parse_nat_match_table(self.fm_src, la_name, k)
            d = parse_nat_match_table(self.fm_src, d_name, n)
            if n <= 4:
                # Exhaustive verification on ALL 2^n x 2^n pairs!
                for a in range(1 << n):
                    for b in range(1 << n):
                        got = eval_bilinear_circuit(la, la, d, a, b)
                        exp = gf_mul(n, poly, a, b)
                        self.assertEqual(got, exp, f'{name} mismatch at ({a}, {b})')
            else:
                # For AES GF(256), check all 64 basis pairs + 2,000 structured/random pairs
                # (bilinearity makes 64 basis pairs equivalent to all 65,536 pairs, and we
                # also directly verify a dense grid of 256*8 = 2,048 non-basis pairs!)
                for p in range(n):
                    for q in range(n):
                        a, b = 1 << p, 1 << q
                        self.assertEqual(
                            eval_bilinear_circuit(la, la, d, a, b),
                            gf_mul(n, poly, a, b),
                            f'{name} basis mismatch at (2^{p}, 2^{q})',
                        )
                for a in range(256):
                    for b in (0, 1, 2, 3, 0x57, 0x83, 0xca, 0xff):
                        self.assertEqual(
                            eval_bilinear_circuit(la, la, d, a, b),
                            gf_mul(n, poly, a, b),
                            f'{name} mismatch at ({a}, {b})',
                        )

        # Sharpness of r >= 3: at r = 2, 2*2 = 4 > 3 (GF(4) achieved in 3 AND gates),
        # while for all r >= 3, 2^(4r) > 4 * 2^(3r).
        self.assertLess(3, 2 * 2)
        self.assertFalse(2 ** (4 * 2) > 4 * 2 ** (3 * 2))
        for r in range(3, 17):
            self.assertGreater(2 ** (4 * r), 4 * 2 ** (3 * r))

        # Negative control: dropping the last gate of GF(4) breaks exactness
        la4 = parse_nat_match_table(self.fm_src, 'gf4KarLA', 3)
        d4 = parse_nat_match_table(self.fm_src, 'gf4KarD', 2)
        broken = any(
            eval_bilinear_circuit(la4[:2], la4[:2], [x & 3 for x in d4], a, b) != gf_mul(2, 3, a, b)
            for a in range(4) for b in range(4)
        )
        self.assertTrue(broken)

    def test_lean_pure_kernel_hygiene_and_exports(self):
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
        for fname in ('NonsingularSpaceLower.lean', 'FieldMulLower.lean'):
            path = ROOT / 'lean' / fname
            self.assertTrue(path.exists(), f'Missing {path}')
            clean = strip_lean_comments(path.read_text())
            for pat in forbidden:
                self.assertIsNone(
                    re.search(pat, clean, flags=re.MULTILINE),
                    f'Forbidden token {pat!r} found in {fname}',
                )

        for sym in (
            'theorem nondegenerate_lower_r',
            'theorem nonsingular_pair_lower_r_plus_1',
            'theorem nonsingular_space_lower_r_plus_d',
            'theorem nonsingular_space_lower_of_aff',
            'theorem space_95_161_267_lower12',
            '#print axioms nonsingular_space_lower_r_plus_d',
            '#print axioms space_95_161_267_lower12',
        ):
            self.assertIn(sym, self.ns_src)

        for sym in (
            'structure IsDivisionBilinear',
            'theorem mulForm_nondegenerate',
            'theorem division_bilinear_lower_2n',
            'theorem division_bilinear_lower_2n_pairs',
            'theorem gf2nMul_assoc',
            'theorem gf2nMul_comm',
            'theorem gf4_mul_lower_3',
            'theorem gf4_mul_upper_3',
            'theorem gf4_mul_exact_3',
            'theorem gf8_mul_lower_6',
            'theorem gf8_mul_upper_6',
            'theorem gf8_mul_exact_6',
            'theorem gf16_mul_lower_8',
            'theorem gf16_mul_upper_9',
            'theorem gf16_mul_bounds',
            'theorem gf256_aes_mul_lower_16',
            'theorem gf256_aes_mul_lower_16_pairs',
            'theorem gf256_aes_mul_upper_27',
            'theorem gf256_aes_mul_bounds',
            '#print axioms division_bilinear_lower_2n',
            '#print axioms gf256_aes_mul_lower_16',
        ):
            self.assertIn(sym, self.fm_src)


if __name__ == '__main__':
    unittest.main()
