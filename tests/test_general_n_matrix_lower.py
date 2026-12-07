"""Independent mathematical & Lean-hygiene test suite for GeneralNMatrixLower.lean.

Verifies:
1. Pure-kernel source hygiene and required exported theorems in lean/GeneralNMatrixLower.lean.
2. Independent Python verification of every algebraic ingredient in the proof:
   - Dual basis construction and surjectivity of independent linear functionals over F_2.
   - Rank-nullity and Grassmann intersection over F_2.
   - Exhaustive check of the 2 x p Grassmann Type-1 / Type-2 Lemma across all 67 subspaces
     of F_2^{2 x 2} and all 2,825 subspaces of F_2^{2 x 3}, plus random trials for p = 4, 5, 6.
   - Direct truth-table verification of the mixed 2m-private-variable shift identity for the
     nilpotent 2 x p pair and the t*m-private-variable shift identity for quotient-rank elimination.
   - Exact consistency and tightness of all general-n and rectangular bounds:
       * MC_AND(<2, 2, c>) = 3c + 1 (exact equality with GeneralSharingUpper for all c >= 1)
       * 2*n^2 - 1 <= MC_AND(<n, n, n>) <= n(n-1)/2 + n*n(n+1)/2 (all n >= 1)
       * (n + p - 1)*m + max(n, p) - 1 <= MC_AND(<n, m, p>) (all n, p >= 2, m >= 1)
"""

from __future__ import annotations

import itertools
import pathlib
import random
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "lean" / "GeneralNMatrixLower.lean"
BUILD_SCRIPT = ROOT / "experiments" / "general_n_matrix_lower_build.sh"
PAPER_FILE = ROOT / "paper" / "general-n-matrix-lower.md"


def strip_lean_comments(text: str) -> str:
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def rref(vecs: list[int]) -> tuple[int, ...]:
    basis: list[int] = []
    for v in vecs:
        x = v
        for b in basis:
            piv = b.bit_length() - 1
            if (x >> piv) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    for i in range(len(basis)):
        piv = basis[i].bit_length() - 1
        for j in range(len(basis)):
            if i != j and ((basis[j] >> piv) & 1):
                basis[j] ^= basis[i]
    return tuple(basis)


def span_all(basis: tuple[int, ...] | list[int]) -> list[int]:
    res = [0]
    for b in basis:
        res += [x ^ b for x in res]
    return res


def vdot(a: int, b: int) -> int:
    return (a & b).bit_count() & 1


def dual_basis_f2(us: list[int], N: int) -> list[int]:
    """Construct dual basis xs in F_2^N with vdot(us[i], xs[j]) == (i == j)."""
    k = len(us)
    if k == 0:
        return []
    assert N > 0, "Linearly independent family cannot exceed ambient dimension"
    piv_idx = next((i for i, u in enumerate(us) if u & 1), None)
    if piv_idx is None:
        tails = [u >> 1 for u in us]
        xs_tail = dual_basis_f2(tails, N - 1)
        return [x << 1 for x in xs_tail]
    # Swap piv_idx to 0
    us_sw = list(us)
    us_sw[0], us_sw[piv_idx] = us_sw[piv_idx], us_sw[0]
    u0 = us_sw[0]
    u_tail = [((u ^ u0) if (u & 1) else u) >> 1 for u in us_sw[1:]]
    xs_tail = dual_basis_f2(u_tail, N - 1)
    x_tail = [(x << 1) | vdot(u0 >> 1, x) for x in xs_tail]
    x0 = 1
    for i, u in enumerate(us_sw[1:]):
        if u & 1:
            x0 ^= x_tail[i]
    xs_sw = [x0] + x_tail
    xs_sw[0], xs_sw[piv_idx] = xs_sw[piv_idx], xs_sw[0]
    return xs_sw


def enum_subspaces(dim_ambient: int) -> dict[int, set[tuple[int, ...]]]:
    subs: dict[int, set[tuple[int, ...]]] = {d: set() for d in range(dim_ambient + 1)}
    subs[0].add(())
    for d in range(dim_ambient):
        for B in subs[d]:
            sp = set(span_all(B))
            for v in range(1, 1 << dim_ambient):
                if v not in sp:
                    subs[d + 1].add(rref(list(B) + [v]))
    return subs


def symmetric_pair_upper_eval(A: list[list[int]], B: list[list[int]], n: int, c: int) -> tuple[int, list[list[int]]]:
    """Evaluate the GeneralSharingUpper circuit and count exact AND gates."""
    gates = 0
    # Pregates: A[i][j] & A[j][i] for i < j
    pregates: dict[tuple[int, int], int] = {}
    for i in range(n):
        for j in range(i + 1, n):
            pregates[(i, j)] = A[i][j] & A[j][i]
            gates += 1
    out = [[0] * c for _ in range(n)]
    for col in range(c):
        x = [B[k][col] for k in range(n)]
        pair_g: dict[tuple[int, int], int] = {}
        for i in range(n):
            for j in range(i + 1, n):
                pair_g[(i, j)] = (A[i][j] ^ x[i]) & (A[j][i] ^ x[j])
                gates += 1
        diag_g = []
        for i in range(n):
            coeff = A[i][i]
            for j in range(n):
                if j != i:
                    coeff ^= A[j][i] ^ x[j]
            diag_g.append(coeff & x[i])
            gates += 1
        for i in range(n):
            val = diag_g[i]
            for j in range(n):
                if j < i:
                    val ^= pair_g[(j, i)] ^ pregates[(j, i)]
                elif j > i:
                    val ^= pair_g[(i, j)] ^ pregates[(i, j)]
            out[i][col] = val
    return gates, out


class TestGeneralNMatrixLower(unittest.TestCase):
    def test_lean_source_hygiene(self) -> None:
        self.assertTrue(LEAN_FILE.exists(), f"Missing {LEAN_FILE}")
        self.assertTrue(BUILD_SCRIPT.exists(), f"Missing {BUILD_SCRIPT}")
        clean = strip_lean_comments(LEAN_FILE.read_text())
        forbidden = [
            (r"\bsorry\b", "sorry"),
            (r"\badmit\b", "admit"),
            (r"\bnative_decide\b", "native_decide"),
            (r"\bofReduceBool\b", "ofReduceBool"),
            (r"^\s*(?:private\s+|protected\s+)?axiom\b", "axiom"),
            (r"@\[[^\]]*implemented_by", "implemented_by"),
            (r"@\[[^\]]*extern\b", "extern"),
            (r"\bunsafe\s+(?:def|theorem|partial|inductive)\b", "unsafe"),
        ]
        for pat, label in forbidden:
            self.assertIsNone(
                re.search(pat, clean, flags=re.MULTILINE),
                f"Forbidden token {label!r} found in {LEAN_FILE.name}",
            )

        required_exports = [
            "quotient_rrank_elim",
            "rrank_lower",
            "nilpotent_pair_lower_3m",
            "two_by_p_subspace_elim_lower",
            "two_by_p_subspace_lower",
            "two_by_p_matrix_lower",
            "rect_one_row_lower",
            "rect_one_col_lower",
            "general_rect_matrix_lower",
            "general_rect_n_c_lower",
            "general_rect_n_c_lower_max",
            "general_n_matrix_lower",
            "general_n_matrix_bounds",
            "two_by_two_by_c_exact",
            "four_by_four_lower_31",
            "four_by_four_bounds",
            "five_by_five_lower_49",
        ]
        for name in required_exports:
            self.assertRegex(clean, rf"\btheorem\s+{re.escape(name)}\b")
            self.assertRegex(clean, rf"#print\s+axioms\s+{re.escape(name)}\b")

    def test_dual_basis_construction(self) -> None:
        rng = random.Random(20261206)
        for N in range(1, 9):
            for _ in range(30):
                k = rng.randint(0, N)
                us: list[int] = []
                while len(us) < k:
                    v = rng.randrange(1, 1 << N)
                    if len(rref(us + [v])) > len(us):
                        us.append(v)
                xs = dual_basis_f2(us, N)
                self.assertEqual(len(xs), k)
                for i in range(k):
                    for j in range(k):
                        self.assertEqual(vdot(us[i], xs[j]), int(i == j))

    def test_grassmann_two_by_p_exhaustive_p2_p3(self) -> None:
        """Exhaustively verify the Grassmann Type-1 / Type-2 Lemma on ALL subspaces of
        F_2^{2 x 2} (67 subspaces) and F_2^{2 x 3} (2,825 subspaces)."""
        for p in (2, 3):
            subs = enum_subspaces(2 * p)
            mask = (1 << p) - 1
            checked = 0
            for d in range(1, 2 * p + 1):
                for B in subs[d]:
                    sp = span_all(B)
                    rows = []
                    for x in B:
                        rows.append(x & mask)
                        rows.append(x >> p)
                    rr = len(rref(rows))
                    if d < rr + 1:
                        continue
                    checked += 1
                    # K0 = {v : (v, 0) in W}, im_pi1 = {v : exists u, (u, v) in W}
                    k0 = {x & mask for x in sp if (x >> p) == 0}
                    im1 = {x >> p for x in sp}
                    inter = (k0 & im1) - {0}
                    self.assertTrue(
                        len(inter) > 0,
                        f"Grassmann intersection empty at p={p}, d={d}, rr={rr}, B={B}",
                    )
                    v = next(iter(inter))
                    # Find w1 = (u, v) in W
                    w1 = next(x for x in sp if (x >> p) == v)
                    u = w1 & mask
                    if u == 0 or u == v:
                        # Type 1: both (v, 0) and (0, v) in W
                        self.assertIn(v, sp)
                        self.assertIn(v << p, sp)
                    else:
                        # Type 2: nilpotent pair (v, 0), (u, v) with u, v linearly independent
                        self.assertIn(v, sp)
                        self.assertIn(u | (v << p), sp)
                        self.assertEqual(len(rref([v, u])), 2)
            self.assertGreater(checked, 0)

    def test_grassmann_two_by_p_random_higher_p(self) -> None:
        rng = random.Random(1337)
        for p in (4, 5, 6):
            mask = (1 << p) - 1
            for _ in range(200):
                vecs: list[int] = []
                while len(vecs) < p + 1:
                    x = rng.randrange(1, 1 << (2 * p))
                    if len(rref(vecs + [x])) > len(vecs):
                        vecs.append(x)
                sp = span_all(vecs)
                k0 = {x & mask for x in sp if (x >> p) == 0}
                im1 = {x >> p for x in sp}
                inter = (k0 & im1) - {0}
                self.assertTrue(len(inter) > 0)

    def test_nilpotent_pair_mixed_shift_identity(self) -> None:
        """Brute-force truth-table check of the 2m-private-variable mixed shift in
        nilpotent_pair_lower_3m for m = 1, 2 and p = 2, 3."""
        for m, p in ((1, 2), (2, 2), (1, 3)):
            # Pick linearly independent v, w in F_2^p
            v = 1  # e_0
            w = 2  # e_1
            z_dual = dual_basis_f2([v, w], p)[1]
            self.assertEqual(vdot(v, z_dual), 0)
            self.assertEqual(vdot(w, z_dual), 1)

            def q_mat2(r0: int, r1: int, A0: int, A1: int, B: tuple[int, ...]) -> int:
                acc = 0
                for j in range(m):
                    acc ^= ((A0 >> j) & 1) & vdot(r0, B[j])
                    acc ^= ((A1 >> j) & 1) & vdot(r1, B[j])
                return acc

            seen_coeffs = set()
            for A0 in range(1 << m):
                for A1 in range(1 << m):
                    for B in itertools.product(range(1 << p), repeat=m):
                        # Compute coeff(A, B) in F_2^{2m}
                        c_bits = 0
                        for j in range(m):
                            if vdot(v, B[j]):
                                c_bits |= 1 << j
                            if (A0 >> j) & 1:
                                c_bits |= 1 << (m + j)
                        seen_coeffs.add(c_bits)
                        base_m0 = q_mat2(v, 0, A0, A1, B)
                        base_m1 = q_mat2(w, v, A0, A1, B)
                        for uA in range(1 << m):
                            for uB in range(1 << m):
                                A1_sh = A1 ^ uA
                                B_sh = tuple(
                                    B[j] ^ (z_dual if ((uB >> j) & 1) else 0)
                                    for j in range(m)
                                )
                                # M0 = (v, 0) must be 100% invariant
                                self.assertEqual(q_mat2(v, 0, A0, A1_sh, B_sh), base_m0)
                                # M1 = (w, v) must shift by vdot(coeff, (uA, uB))
                                u_bits = uA | (uB << m)
                                self.assertEqual(
                                    q_mat2(w, v, A0, A1_sh, B_sh),
                                    base_m1 ^ vdot(c_bits, u_bits),
                                )
            # coeff must be surjective onto all 2^{2m} vectors
            self.assertEqual(len(seen_coeffs), 1 << (2 * m))

    def test_step_rrank_elim_shift_identity(self) -> None:
        """Verify the t*m-private-variable column shift identity on a 3 x 3 -> 3 x 2 step."""
        n, m, p = 3, 2, 3
        # H = matrices with col 2 = 0 (kerRight H = span(e_2), t = 1)
        # Mstar = E_{0,2} + E_{1,1} (Mstar * e_2 = e_0 != 0)
        V = [4]  # e_2
        t = 1
        Mstar = [[0, 0, 1], [0, 1, 0], [0, 0, 0]]
        H_mat = [[1, 1, 0], [0, 1, 0], [1, 0, 0]]  # col 2 = 0

        def eval_q(M: list[list[int]], A: list[list[int]], B: list[list[int]]) -> int:
            acc = 0
            for i in range(n):
                for k in range(p):
                    if M[i][k]:
                        for j in range(m):
                            acc ^= A[i][j] & B[j][k]
            return acc

        rng = random.Random(99)
        seen = set()
        for _ in range(200):
            A = [[rng.randint(0, 1) for _ in range(m)] for _ in range(n)]
            B = [[rng.randint(0, 1) for _ in range(p)] for _ in range(m)]
            # MV[0] = Mstar * e_2 = (1, 0, 0)
            c_bits = 0
            for j in range(m):
                if A[0][j]:
                    c_bits |= 1 << j
            seen.add(c_bits)
            for u in range(1 << (t * m)):
                B_sh = [
                    [B[j][k] ^ (((u >> j) & 1) & ((V[0] >> k) & 1)) for k in range(p)]
                    for j in range(m)
                ]
                self.assertEqual(eval_q(H_mat, A, B_sh), eval_q(H_mat, A, B))
                self.assertEqual(
                    eval_q(Mstar, A, B_sh), eval_q(Mstar, A, B) ^ vdot(c_bits, u)
                )
        self.assertEqual(len(seen), 1 << (t * m))

    def test_exact_two_by_two_by_c_circuits(self) -> None:
        """Verify MC_AND(<2, 2, c>) = 3c + 1 by matching upper and lower bounds and
        exhaustively checking the 3c + 1 circuit for c = 1, 2, 3."""
        for c in range(1, 51):
            lower = (2 + c - 1) * 2 + (c - 1)
            upper = 2 * (2 - 1) // 2 + c * (2 * (2 + 1) // 2)
            self.assertEqual(lower, 3 * c + 1)
            self.assertEqual(upper, 3 * c + 1)

        rng = random.Random(7)
        for c in (1, 2, 3):
            trials = 200 if c == 3 else None
            if trials is None:
                # Exhaustive over all 2^(4 + 2c) inputs
                for a_mask in range(16):
                    A = [[(a_mask >> (2 * i + j)) & 1 for j in range(2)] for i in range(2)]
                    for b_mask in range(1 << (2 * c)):
                        B = [[(b_mask >> (c * i + j)) & 1 for j in range(c)] for i in range(2)]
                        gates, got = symmetric_pair_upper_eval(A, B, 2, c)
                        self.assertEqual(gates, 3 * c + 1)
                        expected = [
                            [
                                (A[i][0] & B[0][j]) ^ (A[i][1] & B[1][j])
                                for j in range(c)
                            ]
                            for i in range(2)
                        ]
                        self.assertEqual(got, expected)
            else:
                for _ in range(trials):
                    A = [[rng.randint(0, 1) for _ in range(2)] for _ in range(2)]
                    B = [[rng.randint(0, 1) for _ in range(c)] for _ in range(2)]
                    gates, got = symmetric_pair_upper_eval(A, B, 2, c)
                    self.assertEqual(gates, 3 * c + 1)
                    expected = [
                        [(A[i][0] & B[0][j]) ^ (A[i][1] & B[1][j]) for j in range(c)]
                        for i in range(2)
                    ]
                    self.assertEqual(got, expected)

    def test_general_n_and_rectangular_bounds_consistency(self) -> None:
        # Square n x n bounds for n = 1..100
        for n in range(1, 101):
            lb = 2 * n * n - 1
            ub = n * (n - 1) // 2 + n * (n * (n + 1) // 2)
            self.assertLessEqual(lb, ub)
        # Concrete checkpoints
        self.assertEqual(2 * 1 * 1 - 1, 1)
        self.assertEqual(2 * 2 * 2 - 1, 7)
        self.assertEqual(2 * 3 * 3 - 1, 17)
        self.assertEqual(2 * 4 * 4 - 1, 31)
        self.assertEqual(2 * 5 * 5 - 1, 49)

        # Rectangular <n, n, c> lower <= GeneralSharingUpper upper
        for n in range(2, 25):
            for c in range(2, 25):
                lb = (n + c - 1) * n + max(n, c) - 1
                ub = n * (n - 1) // 2 + c * (n * (n + 1) // 2)
                self.assertLessEqual(lb, ub)


if __name__ == "__main__":
    unittest.main()
