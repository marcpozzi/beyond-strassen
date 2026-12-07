"""Independent unit tests for GeneralNRank2DirectSum and OracleA67Dichotomy."""
import pathlib
import random
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]


def mat2_mul(A: int, B: int) -> int:
    a0, a1, a2, a3 = (A >> 0) & 1, (A >> 1) & 1, (A >> 2) & 1, (A >> 3) & 1
    b0, b1, b2, b3 = (B >> 0) & 1, (B >> 1) & 1, (B >> 2) & 1, (B >> 3) & 1
    c0 = (a0 & b0) ^ (a1 & b2)
    c1 = (a0 & b1) ^ (a1 & b3)
    c2 = (a2 & b0) ^ (a3 & b2)
    c3 = (a2 & b1) ^ (a3 & b3)
    return c0 | (c1 << 1) | (c2 << 2) | (c3 << 3)


def mat2_det(A: int) -> int:
    a0, a1, a2, a3 = (A >> 0) & 1, (A >> 1) & 1, (A >> 2) & 1, (A >> 3) & 1
    return (a0 & a3) ^ (a1 & a2)


def mat3_rank(bits: int) -> int:
    rows = [(bits >> (3 * r)) & 7 for r in range(3)]
    r = 0
    for col in range(3):
        piv = None
        for i in range(r, 3):
            if (rows[i] >> col) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(3):
            if i != r and ((rows[i] >> col) & 1):
                rows[i] ^= rows[r]
        r += 1
    return r


def mat3_det(bits: int) -> int:
    m = [[(bits >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
    return (
        (m[0][0] & ((m[1][1] & m[2][2]) ^ (m[1][2] & m[2][1])))
        ^ (m[0][1] & ((m[1][0] & m[2][2]) ^ (m[1][2] & m[2][0])))
        ^ (m[0][2] & ((m[1][0] & m[2][1]) ^ (m[1][1] & m[2][0])))
    )


def enumerate_67_subspaces() -> list[frozenset[int]]:
    subs: set[frozenset[int]] = {frozenset([0])}
    # 1D
    for v in range(1, 16):
        subs.add(frozenset([0, v]))
    # 2D
    for u in range(1, 16):
        for v in range(u + 1, 16):
            subs.add(frozenset([0, u, v, u ^ v]))
    # 3D
    for u in range(1, 16):
        for v in range(u + 1, 16):
            for w in range(v + 1, 16):
                span = {0, u, v, w, u ^ v, u ^ w, v ^ w, u ^ v ^ w}
                if len(span) == 8:
                    subs.add(frozenset(span))
    # 4D
    subs.add(frozenset(range(16)))
    return sorted(subs, key=lambda s: (len(s), sorted(s)))


class TestGeneralNAndOracleA(unittest.TestCase):
    def test_3x3_rank_partition_343_of_511_singular_hyperplanes(self):
        """Verify M_3(F_2) rank census: 1 + 49 + 294 + 168 = 512 and 343/511 singular."""
        counts = {0: 0, 1: 0, 2: 0, 3: 0}
        singular_nonzero = 0
        for bits in range(512):
            rk = mat3_rank(bits)
            det = mat3_det(bits)
            counts[rk] += 1
            self.assertEqual(det, 1 if rk == 3 else 0)
            if bits != 0 and det == 0:
                singular_nonzero += 1
        self.assertEqual(counts, {0: 1, 1: 49, 2: 294, 3: 168})
        self.assertEqual(sum(counts.values()), 512)
        self.assertEqual(singular_nonzero, 343)
        self.assertEqual(counts[1] + counts[2], 343)
        self.assertEqual(343 + counts[3], 511)

    def test_67_subspaces_oracleA_34_vs_33_split(self):
        """Verify the exact 34 off-diagonal-conjugate vs 33 obstructed split over all 67 spaces."""
        gl2 = [A for A in range(16) if mat2_det(A) == 1]
        self.assertEqual(len(gl2), 6)
        off_diag = frozenset([0, 2, 4, 6])  # {a=0, d=0}: bits 1 (b) and 2 (c)
        o06_orbit = {
            frozenset(mat2_mul(mat2_mul(P, X), Q) for X in off_diag)
            for P in gl2
            for Q in gl2
        }
        self.assertEqual(len(o06_orbit), 18)

        subs = enumerate_67_subspaces()
        self.assertEqual(len(subs), 67)
        offdiag_conj = [L for L in subs if any(L.issubset(P) for P in o06_orbit)]
        obstructed = [L for L in subs if not any(L.issubset(P) for P in o06_orbit)]
        self.assertEqual(len(offdiag_conj), 34)
        self.assertEqual(len(obstructed), 33)

        # Verify exact dimension breakdown of both classes
        self.assertEqual(
            [sum(1 for L in offdiag_conj if len(L) == 2**d) for d in range(5)],
            [1, 15, 18, 0, 0],
        )
        self.assertEqual(
            [sum(1 for L in obstructed if len(L) == 2**d) for d in range(5)],
            [0, 0, 17, 15, 1],
        )

    def test_oracleA_o06_explicit_3_gate_circuit_and_negative_control(self):
        """Exhaustively verify the 3-gate oracle(A) circuit on O06 over all 256 inputs + negative control."""
        neg_failures = 0
        for a in (0, 1):
            for b in (0, 1):
                for c in (0, 1):
                    for d in (0, 1):
                        for db in (0, 1):
                            for dc in (0, 1):
                                for y0 in (0, 1):
                                    for y1 in (0, 1):
                                        # Target: (A ⊕ Δ) y for Δ = [[0, db], [dc, 0]]
                                        t0 = (a & y0) ^ ((b ^ db) & y1)
                                        t1 = ((c ^ dc) & y0) ^ (d & y1)
                                        # Explicit 3-gate circuit with free oracle bit H = a & d
                                        H = a & d
                                        g0 = (a ^ y1) & (d ^ y0)
                                        g1 = (b ^ db ^ d ^ y0) & y1
                                        g2 = (c ^ dc ^ a ^ y1) & y0
                                        o0 = g0 ^ g1 ^ H
                                        o1 = g0 ^ g2 ^ H
                                        self.assertEqual((o0, o1), (t0, t1))
                                        # Negative control: omitting oracle bit H = a & d fails whenever a = d = 1
                                        if (g0 ^ g1, g0 ^ g2) != (t0, t1):
                                            neg_failures += 1
        self.assertEqual(neg_failures, 64)

    def test_o07_and_o05_pure_algebra_determinant_invariants(self):
        """Verify the master bilinear determinant invariants powering O07 and O05 oracle-A proofs."""
        # O07 (F_4): det(Φ_Δ, Ψ_Δ) = u^2 ⊕ u*v ⊕ v^2 = 1 for all nonzero (u, v) in F_2^2
        for u in (0, 1):
            for v in (0, 1):
                det_o07 = u ^ (u & v) ^ v
                if (u, v) != (0, 0):
                    self.assertEqual(det_o07, 1)
                else:
                    self.assertEqual(det_o07, 0)
        # Verify the exact F_4 plane M(α, β) = [[α, β], [β, α ⊕ β]] has 3 invertible nonzero matrices
        inv_o07 = sum(
            1
            for alpha in (0, 1)
            for beta in (0, 1)
            if (alpha, beta) != (0, 0) and ((alpha & (alpha ^ beta)) ^ (beta & beta)) == 1
        )
        self.assertEqual(inv_o07, 3)
        # Verify O05 plane M(α, β) = [[α, β], [0, α]] has 2 invertible nonzero matrices
        inv_o05 = sum(
            1
            for alpha in (0, 1)
            for beta in (0, 1)
            if (alpha, beta) != (0, 0) and (alpha & alpha) == 1
        )
        self.assertEqual(inv_o05, 2)

    def test_embedded_2x2_n3_upper_17_circuit(self):
        """Verify the (n^2 - 1)s + 1 = 17-gate circuit for n=3, s=2 on O06-embedded top-left 2x2."""
        rng = random.Random(20261206)
        for _ in range(200):
            # Shared diagonal entries a00, a11 in top-left 2x2 across s=2 matrices
            a00 = rng.randint(0, 1)
            a11 = rng.randint(0, 1)
            mats = []
            xs = []
            for _s in range(2):
                M = [[rng.randint(0, 1) for _ in range(3)] for _ in range(3)]
                M[0][0] = a00
                M[1][1] = a11
                x = [rng.randint(0, 1) for _ in range(3)]
                mats.append(M)
                xs.append(x)

            gates = 0
            H = a00 & a11
            gates += 1
            for M, x in zip(mats, xs):
                # 3 gates for top-left 2x2 block using shared H = a00 & a11
                g0 = (M[0][0] ^ x[1]) & (M[1][1] ^ x[0])
                g1 = (M[0][1] ^ M[1][1] ^ x[0]) & x[1]
                g2 = (M[1][0] ^ M[0][0] ^ x[1]) & x[0]
                gates += 3
                r0_2 = g0 ^ g1 ^ H
                r1_2 = g0 ^ g2 ^ H
                # 5 outer-frame gates: M[0][2]*x[2], M[1][2]*x[2], M[2][0]*x[0], M[2][1]*x[1], M[2][2]*x[2]
                r0 = r0_2 ^ (M[0][2] & x[2])
                r1 = r1_2 ^ (M[1][2] & x[2])
                r2 = (M[2][0] & x[0]) ^ (M[2][1] & x[1]) ^ (M[2][2] & x[2])
                gates += 5
                expected = [
                    (M[i][0] & x[0]) ^ (M[i][1] & x[1]) ^ (M[i][2] & x[2])
                    for i in range(3)
                ]
                self.assertEqual([r0, r1, r2], expected)
            self.assertEqual(gates, 17)

    def test_new_lean_modules_wired_hygienic_and_traceable(self):
        """Verify GeneralNRank2DirectSum and OracleA67Dichotomy are wired, clean, and match manuscript names."""
        verify_text = (ROOT / "verify.sh").read_text()
        expected_theorems = {
            "GeneralNRank2DirectSum": [
                "peel_outer_frame",
                "peel_to_subblock",
                "peel_rank1_block_n",
                "peel_rank2_block_n",
                "rank1_outer_equiv_diag1",
                "rank2_outer_equiv_diag2",
                "general_rank_le_2_hyperplane_exact",
                "general_rank1_outer_hyperplane_exact",
                "general_rank2_outer_hyperplane_exact",
                "general_rank_le_2_hybrid_lower",
                "embedded_2x2_all_n_67_classification",
                "count3_rank1",
                "count3_rank2",
                "count3_rank3",
                "three_by_three_343_of_511_hyperplanes_exact",
            ],
            "OracleA67Dichotomy": [
                "oracleA_offDiag_upper_3",
                "oracleA_block_lower_3",
                "two_gate_oracle_range_le_4",
                "two_gate_single_bit_factorization",
                "o03_oracleA_lower_4",
                "o04_oracleA_lower_4",
                "o05_oracleA_lower_4",
                "o07_oracleA_lower_4",
                "o09_oracleA_lower_4",
                "complete_67_oracleA_dichotomy",
            ],
        }
        for mod, thms in expected_theorems.items():
            self.assertIn(mod, verify_text)
            src = (ROOT / "lean" / f"{mod}.lean").read_text()
            code = re.sub(r"/-.*?-/", "", src, flags=re.S)
            code = re.sub(r"--[^\n]*", "", code)
            self.assertNotIn("sorry", code)
            self.assertNotIn("native_decide", code)
            self.assertNotIn("ofReduceBool", code)
            for thm in thms:
                self.assertRegex(
                    src,
                    re.compile(rf"^theorem\s+{re.escape(thm)}\b", re.M),
                    f"Missing theorem {thm} in {mod}.lean",
                )
                self.assertRegex(
                    src,
                    re.compile(rf"^#print axioms\s+{re.escape(thm)}\b", re.M),
                    f"Missing #print axioms for {thm} in {mod}.lean",
                )


if __name__ == "__main__":
    unittest.main()
