#!/usr/bin/env python3
"""Independent mathematical, algebraic, and Lean hygiene tests for BeyondAlderStrassen."""

from __future__ import annotations

import pathlib
import random
import re
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = REPO_ROOT / "lean" / "BeyondAlderStrassen.lean"
BUILD_SCRIPT = REPO_ROOT / "experiments" / "beyond_alder_strassen_build.sh"


def gf2_rank(rows: list[int], width: int) -> int:
    """Compute F_2 rank of a list of bitmask rows."""
    basis: list[int] = []
    for r in rows:
        x = r
        for b in basis:
            # pivot bit of b
            piv = b.bit_length() - 1
            if (x >> piv) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def gf2_rref_basis(vecs: list[int]) -> list[int]:
    """Return canonical descending-pivot F_2 basis."""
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
    return basis


def gf2_span(basis: list[int]) -> list[int]:
    """Enumerate all elements in the F_2 span of basis."""
    out = [0]
    for b in basis:
        out.extend([x ^ b for x in out])
    return out


def mat_from_int(mask: int, n: int, p: int) -> list[int]:
    """Unpack n*p bitmask into list of n row bitmasks (each of width p)."""
    row_mask = (1 << p) - 1
    return [(mask >> (i * p)) & row_mask for i in range(n)]


def mat_to_int(rows: list[int], p: int) -> int:
    val = 0
    for i, r in enumerate(rows):
        val |= (r << (i * p))
    return val


def mat_rank(mask: int, n: int, p: int) -> int:
    return gf2_rank(mat_from_int(mask, n, p), p)


def mat_dot(a: int, b: int) -> int:
    return bin(a & b).count("1") & 1


def perp_basis(basis: list[int], dim_total: int) -> list[int]:
    """Compute a basis for V^perp in F_2^{dim_total}."""
    # RREF with pivot columns
    rref = list(gf2_rref_basis(basis))
    # Back-substitute for reduced row echelon form
    for i in range(len(rref)):
        piv = rref[i].bit_length() - 1
        for j in range(len(rref)):
            if j != i and ((rref[j] >> piv) & 1):
                rref[j] ^= rref[i]
    pivots = [r.bit_length() - 1 for r in rref]
    piv_set = set(pivots)
    free_cols = [c for c in range(dim_total) if c not in piv_set]
    out: list[int] = []
    for fc in free_cols:
        vec = 1 << fc
        for r, piv in zip(rref, pivots):
            if (r >> fc) & 1:
                vec |= 1 << piv
        out.append(vec)
    return out


def outer_mat(u: int, v: int, n: int, p: int) -> int:
    rows = [v if ((u >> i) & 1) else 0 for i in range(n)]
    return mat_to_int(rows, p)


def gf2n_division_algebra_basis(n: int, irred_poly: int) -> list[int]:
    """Multiplication matrices of F_{2^n} = F_2[x]/(irred_poly) as n x n matrices."""
    # irred_poly has degree n (bit n set)
    def mul_poly(a: int, b: int) -> int:
        res = 0
        for i in range(n):
            if (a >> i) & 1:
                res ^= b << i
        for deg in range(2 * n - 2, n - 1, -1):
            if (res >> deg) & 1:
                res ^= irred_poly << (deg - n)
        return res

    basis: list[int] = []
    for k in range(n):
        elem = 1 << k
        # Column j is elem * x^j
        rows = [0] * n
        for j in range(n):
            col = mul_poly(elem, 1 << j)
            for i in range(n):
                if (col >> i) & 1:
                    rows[i] |= 1 << j
        basis.append(mat_to_int(rows, n))
    return basis


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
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


class TestBeyondAlderStrassenMath(unittest.TestCase):
    def test_rectangular_alder_strassen_margins(self) -> None:
        # Exact margin factorization: (n^2 + 3m - 3) - ((2n - 1)m + n - 1) = (n - 2m)(n - 1) + 2(m - 1)
        for m in range(1, 10):
            for n in range(max(3, 2 * m), 25):
                ours = n * n + 3 * m - 3
                alder_strassen = (n + n - 1) * m + n - 1
                expected_margin = (n - 2 * m) * (n - 1) + 2 * (m - 1)
                self.assertEqual(ours - alder_strassen, expected_margin)
                self.assertGreater(ours, alder_strassen)
        # Concrete benchmarks
        self.assertEqual(4 * 4 + 3 * 2 - 3, 19)
        self.assertEqual((4 + 4 - 1) * 2 + 4 - 1, 17)
        self.assertEqual(5 * 5 + 3 * 2 - 3, 28)
        self.assertEqual((5 + 5 - 1) * 2 + 5 - 1, 22)
        self.assertEqual(6 * 6 + 3 * 3 - 3, 42)
        self.assertEqual((6 + 6 - 1) * 3 + 6 - 1, 38)

    def test_division_algebra_duality(self) -> None:
        # Irreducible polynomials: x^2+x+1 (0b111), x^3+x+1 (0b1011), x^4+x+1 (0b10011)
        for n, poly in [(2, 0b111), (3, 0b1011), (4, 0b10011)]:
            div_basis = gf2n_division_algebra_basis(n, poly)
            self.assertEqual(len(gf2_rref_basis(div_basis)), n)
            # Every nonzero matrix in V has full rank n
            for M in gf2_span(div_basis):
                if M != 0:
                    self.assertEqual(mat_rank(M, n, n), n)
            # Hence V^perp contains NO rank-1 matrix u v^T
            perp_b = perp_basis(div_basis, n * n)
            self.assertEqual(len(perp_b), n * n - n)
            for u in range(1, 1 << n):
                for v in range(1, 1 << n):
                    uv = outer_mat(u, v, n, n)
                    in_perp = all(mat_dot(b, uv) == 0 for b in div_basis)
                    self.assertFalse(in_perp)

        # Conversely, singular n-dim subspaces ALWAYS have a rank-1 matrix in V^perp
        rng = random.Random(20261207)
        for n in (3, 4):
            for _ in range(25):
                # Force a singular first matrix (row 0 = 0)
                first_rows = [0] + [rng.randrange(1, 1 << n) for _ in range(n - 1)]
                mats = [mat_to_int(first_rows, n)]
                while len(gf2_rref_basis(mats)) < n:
                    mats.append(rng.randrange(1, 1 << (n * n)))
                basis = gf2_rref_basis(mats)[:n]
                found_rk1 = False
                for u in range(1, 1 << n):
                    for v in range(1, 1 << n):
                        uv = outer_mat(u, v, n, n)
                        if all(mat_dot(b, uv) == 0 for b in basis):
                            found_rk1 = True
                            break
                    if found_rk1:
                        break
                self.assertTrue(found_rk1)

    def test_border_kernel_lemma(self) -> None:
        # For n >= 3, any n-dim subspace V_n with E_{00} in V_n^perp has a nonzero border vector
        # (u1, v1) in F_2^{n-1} x F_2^{n-1} putting u1 e_0^T + e_0 v1^T in V_n^perp.
        rng = random.Random(42)
        for n in (3, 4, 5):
            e00 = outer_mat(1, 1, n, n)
            for _ in range(20):
                # Random n-dim subspace V_n orthogonal to E_{00} (bit 0 = 0)
                mats = []
                while len(gf2_rref_basis(mats)) < n:
                    m = rng.randrange(1, 1 << (n * n)) & ~e00
                    mats.append(m)
                basis = gf2_rref_basis(mats)[:n]
                # Border vectors: E_{i,0} for i=1..n-1 and E_{0,j} for j=1..n-1 (2n-2 vectors)
                border_vecs = [outer_mat(1 << i, 1, n, n) for i in range(1, n)] + [
                    outer_mat(1, 1 << j, n, n) for j in range(1, n)
                ]
                self.assertEqual(len(border_vecs), 2 * n - 2)
                # Linear map to F_2^n must have kernel dim >= (2n - 2) - n = n - 2 >= 1
                img_vecs = []
                for bv in border_vecs:
                    img = 0
                    for idx, b in enumerate(basis):
                        if mat_dot(b, bv):
                            img |= 1 << idx
                    img_vecs.append(img)
                # Find a nonzero combination in ker
                found = False
                for mask in range(1, 1 << (2 * n - 2)):
                    acc = 0
                    for k in range(2 * n - 2):
                        if (mask >> k) & 1:
                            acc ^= img_vecs[k]
                    if acc == 0:
                        mat_comb = 0
                        for k in range(2 * n - 2):
                            if (mask >> k) & 1:
                                mat_comb ^= border_vecs[k]
                        # Verify mat_comb is in V_n^perp and nonzero with entry (0,0)=0
                        self.assertNotEqual(mat_comb, 0)
                        self.assertEqual(mat_comb & 1, 0)
                        self.assertTrue(all(mat_dot(b, mat_comb) == 0 for b in basis))
                        found = True
                        break
                self.assertTrue(found)

    def test_dual_rank_collapse_arithmetic(self) -> None:
        # For all n >= 4, 1 <= t <= n, and 0 <= 2d <= t - 1:
        # d <= n - 3, d + 1 <= n - 2, and 3-step total = 2n^2 - t + d >= 2n^2 - t
        for n in range(4, 13):
            for t in range(1, n + 1):
                for d in range(0, (t - 1) // 2 + 1):
                    self.assertLessEqual(d, n - 3)
                    self.assertLessEqual(d + 1, n - 2)
                    dim_G = 2 * n - t + 1
                    rr_G = n - d
                    self.assertLessEqual(rr_G + 1, dim_G)
                    step1 = d * n
                    step2 = (n - 2) * n
                    step3 = (rr_G + 1) * n + (dim_G - rr_G - 1)
                    total = step1 + step2 + step3
                    self.assertEqual(total, 2 * n * n - t + d)
                    self.assertGreaterEqual(total, 2 * n * n - t)

    def test_n4_d2_pigeonhole_and_union_bound(self) -> None:
        # Verify on random GL_4(F_2) bijections phi^* : F_2^{2x2} -> F_2^{2x2} that:
        # (1) 9 + 9 = 18 > 15 guarantees a rank-1 B' with rank-1 phi^*(B'),
        # (2) union bound 4 + 4 - 1 = 7 < 16 guarantees a nonzero (B', phi^*(B')) avoiding
        #     the two 4-element zero-col / zero-row subspaces.
        rk1_2x2 = {
            outer_mat(u, v, 2, 2)
            for u in range(1, 4)
            for v in range(1, 4)
        }
        self.assertEqual(len(rk1_2x2), 9)
        rng = random.Random(2026)
        for _ in range(50):
            # Random invertible 4x4 matrix over F_2
            while True:
                cols = [rng.randrange(1, 16) for _ in range(4)]
                if gf2_rank(cols, 4) == 4:
                    break

            def apply_phi(x: int) -> int:
                out = 0
                for bit in range(4):
                    if (x >> bit) & 1:
                        out ^= cols[bit]
                return out

            # (1) Pigeonhole rank-1 -> rank-1 hit
            hits = [b for b in rk1_2x2 if apply_phi(b) in rk1_2x2]
            self.assertGreaterEqual(len(hits), 3)
            # (2) Union bound: col 1 of B' nonzero (12 of 16) AND row 1 of phi(B') nonzero (12 of 16)
            #     => at least 16 - 4 - 4 + 1 = 9 valid choices!
            good = [
                x
                for x in range(16)
                if (((x >> 1) & 1) or ((x >> 3) & 1))  # col 1 of 2x2 matrix x nonzero
                and ((apply_phi(x) >> 2) & 0b11) != 0  # row 1 of 2x2 matrix phi(x) nonzero
            ]
            self.assertGreaterEqual(len(good), 9)

    def test_sink_layer_singular_subset(self) -> None:
        # Any n+1 matrices in F_2^{n x n} admit a nonempty subset summing to a matrix with zero row 0 (singular!)
        rng = random.Random(1337)
        for n in (3, 4, 5):
            for _ in range(30):
                mats = [rng.randrange(1, 1 << (n * n)) for _ in range(n + 1)]
                row0_mask = (1 << n) - 1
                # Linearly dependent row-0 vectors in F_2^n (n+1 vectors in dim n)
                found = False
                for subset in range(1, 1 << (n + 1)):
                    acc = 0
                    for i in range(n + 1):
                        if (subset >> i) & 1:
                            acc ^= mats[i]
                    if (acc & row0_mask) == 0:
                        self.assertLessEqual(mat_rank(acc, n, n), n - 1)
                        found = True
                        break
                self.assertTrue(found)


class TestBeyondAlderStrassenHygiene(unittest.TestCase):
    def test_lean_file_and_script_exist_and_clean(self) -> None:
        self.assertTrue(LEAN_FILE.exists(), f"Missing {LEAN_FILE}")
        clean = strip_lean_comments(LEAN_FILE.read_text())
        for pat, name in [
            (r"\bsorry\b", "sorry"),
            (r"\badmit\b", "admit"),
            (r"\bnative_decide\b", "native_decide"),
            (r"\bofReduceBool\b", "ofReduceBool"),
            (r"^\s*(?:private\s+|protected\s+)?axiom\b", "axiom"),
            (r"@\[[^\]]*implemented_by", "implemented_by"),
            (r"@\[[^\]]*extern\b", "extern"),
            (r"\bunsafe\s+(?:def|theorem|partial|inductive)\b", "unsafe"),
        ]:
            self.assertIsNone(
                re.search(pat, clean, flags=re.MULTILINE),
                f"Forbidden token {name!r} found in {LEAN_FILE.name}",
            )
        expected_exports = [
            "dim_three_subspace_lower_3m",
            "rect_breaks_alder_strassen_np_3m",
            "mixed_border_elim",
            "dual_rank_collapse_lower",
            "division_algebra_duality",
            "singular_n_subspace_lower",
            "singular_hyperplane_breaks_alder_strassen",
            "beyond_alder_strassen_division_dichotomy",
            "singular_last_gate_lower_2n2",
            "sink_layer_breaks_alder_strassen",
            "quadratic_circuit_lower_2n2",
            "three_by_three_unconditional_2n2",
        ]
        for thm in expected_exports:
            self.assertRegex(
                clean,
                rf"\btheorem\s+{thm}\b",
                f"Missing exported theorem {thm}",
            )
            self.assertRegex(
                clean,
                rf"#print\s+axioms\s+{thm}\b",
                f"Missing #print axioms for {thm}",
            )


if __name__ == "__main__":
    unittest.main()
