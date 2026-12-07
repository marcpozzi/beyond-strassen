"""Independent Python verification and negative-control test suite for
Surplus-1 Rigidity & the 3x3 Lower-Bound 18 -> 19 DAG Sensitivity Audit.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import pathlib
import re
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from three_by_three_certificate import canonical, polar
from three_by_three_lower19_sensitivity import (
    compute_sensitivity_certificate,
    exact_dim2_bilinear_ub,
    mat_rank,
    precompute_dag,
    solve_dp,
)


FORBIDDEN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bofReduceBool\b", "ofReduceBool"),
    (r"^\s*(?:private\s+|protected\s+)?axiom\b", "axiom"),
    (r"@\[[^\]]*implemented_by", "implemented_by"),
    (r"@\[[^\]]*extern\b", "extern"),
    (r"\bunsafe\s+(?:def|theorem|partial|inductive)\b", "unsafe"),
    (r"\bset_option\b", "set_option"),
]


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


def find_forbidden_tokens(source: str) -> list[str]:
    clean = strip_lean_comments(source)
    hits = []
    for pat, label in FORBIDDEN_PATTERNS:
        if re.search(pat, clean, flags=re.MULTILINE):
            hits.append(label)
    return hits


def port_eval(i: int, j: int, x: int) -> int:
    return (
        (((x >> (3 * i)) & 1) & ((x >> (9 + j)) & 1))
        ^ (((x >> (3 * i + 1)) & 1) & ((x >> (12 + j)) & 1))
        ^ (((x >> (3 * i + 2)) & 1) & ((x >> (15 + j)) & 1))
    )


def q_eval(mask: int, x: int) -> int:
    acc = 0
    for idx in range(9):
        if (mask >> idx) & 1:
            acc ^= port_eval(idx // 3, idx % 3, x)
    return acc


def mask_move(g: int, m: int) -> int:
    b = [(m >> i) & 1 for i in range(9)]
    if g == 0:
        nb = [b[6], b[7], b[8], b[0], b[1], b[2], b[3], b[4], b[5]]
    elif g == 1:
        nb = [b[0] ^ b[3], b[1] ^ b[4], b[2] ^ b[5], b[3], b[4], b[5], b[6], b[7], b[8]]
    elif g == 2:
        nb = [b[2], b[0], b[1], b[5], b[3], b[4], b[8], b[6], b[7]]
    elif g == 3:
        nb = [b[0] ^ b[1], b[1], b[2], b[3] ^ b[4], b[4], b[5], b[6] ^ b[7], b[7], b[8]]
    elif g == 4:
        nb = [b[0], b[3], b[6], b[1], b[4], b[7], b[2], b[5], b[8]]
    else:
        raise ValueError(f"invalid generator {g}")
    return sum(v << i for i, v in enumerate(nb))


def move_word(word: list[int], m: int) -> int:
    for g in word:
        m = mask_move(g, m)
    return m


def mask_hp_aux(piv: int, ms: list[int], n: int) -> list[int]:
    if not ms:
        return []
    m, *rest = ms
    return [m ^ piv if n % 2 == 1 else m] + mask_hp_aux(piv, rest, n // 2)


def mask_hp(ms: list[int], n: int) -> list[int]:
    if not ms:
        return []
    m, *rest = ms
    if n % 2 == 1:
        return mask_hp_aux(m, rest, n // 2)
    return [m] + mask_hp(rest, n // 2)


def mask_sum(ms: list[int], w: int) -> int:
    if not ms:
        return 0
    m, *rest = ms
    return (m ^ mask_sum(rest, w // 2)) if w % 2 == 1 else mask_sum(rest, w // 2)


class TestDagSensitivityAndBarrier(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.records = json.loads((ROOT / "certificates/three-by-three-lower.json").read_text())["records"]
        cls.cert = json.loads((ROOT / "certificates/three-by-three-lower19-sensitivity.json").read_text())
        cls.dag = precompute_dag(cls.records)

    def test_sensitivity_certificate_reproducible(self) -> None:
        recomputed = compute_sensitivity_certificate(self.records)
        self.assertEqual(recomputed, self.cert)

    def test_dim2_ceiling_barrier_caps_root_at_18(self) -> None:
        ranks = [mat_rank(m) for m in range(512)]
        b_base, _ = solve_dp(self.records, self.dag, {})
        b_u18, _ = solve_dp(self.records, self.dag, {191: 11})
        b_prov, _ = solve_dp(self.records, self.dag, {19: 8, 100: 10, 191: 12})

        self.assertEqual(b_base[0], 17)
        self.assertEqual(b_u18[0], 18)
        self.assertEqual(b_prov[0], 18)

        # Every dim-2 orbit <= its constructive bilinear upper bound:
        dim2_ub = {i: exact_dim2_bilinear_ub(tuple(self.records[i]["basis"]), ranks) for i in self.dag["by_dim"][2]}
        self.assertEqual(len(dim2_ub), 14)
        self.assertEqual(dim2_ub[19], 9)
        self.assertEqual(dim2_ub[100], 12)
        self.assertEqual(dim2_ub[191], 15)
        tight = [i for i, ub in dim2_ub.items() if b_base[i] >= ub]
        self.assertEqual(len(tight), 11)
        self.assertEqual(sorted(set(dim2_ub) - set(tight)), [19, 100, 191])

        # Even setting ALL 14 dim-2 orbits to their constructive bilinear UBs still caps root at 18!
        b_ceil, _ = solve_dp(self.records, self.dag, dim2_ub)
        self.assertEqual(b_ceil[0], 18)
        for child in (1, 414, 493):
            self.assertEqual(b_ceil[child], 17)

    def test_proven_floors_lift_26_orbits_and_match_lean_bounds(self) -> None:
        b_u18, _ = solve_dp(self.records, self.dag, {191: 11})
        b_prov, _ = solve_dp(self.records, self.dag, {19: 8, 100: 10, 191: 12})
        lifted = [i for i in range(len(self.records)) if b_prov[i] > b_u18[i]]
        self.assertEqual(len(lifted), 26)
        self.assertEqual(self.cert["propagation_over_u18"]["total_lifted_orbits"], 26)
        self.assertEqual(self.cert["propagation_over_u18"]["by_dim"], {"2": 3, "3": 6, "4": 15, "5": 2})

        # Exact bounds matching Lean theorems in SurplusOneRigidity.lean:
        expected = {19: 8, 100: 10, 191: 12, 28: 11, 76: 14, 419: 13}
        for orbit_id, bound in expected.items():
            self.assertEqual(b_prov[orbit_id], bound)


class TestConcreteWitnesses(unittest.TestCase):
    def test_orbit19_active_rank12_and_exhaustive_9_gate_karatsuba(self) -> None:
        active = [3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 17]
        self.assertEqual(176 ^ 272, 416)
        for mask in (176, 272, 416):
            P = polar(mask)
            for bit in range(18):
                if bit not in active:
                    self.assertEqual(P[bit], 0)
            self.assertEqual(len(canonical(P)), 12)

        # Exhaustive check across all 2^12 = 4096 active assignments:
        for v in range(1 << 12):
            x = 0
            for bi, pos in enumerate(active):
                if (v >> bi) & 1:
                    x |= 1 << pos
            g176 = 0
            g272 = 0
            for k in range(3):
                a1 = (x >> (3 + k)) & 1
                a2 = (x >> (6 + k)) & 1
                b1 = (x >> (10 + 3 * k)) & 1
                b2 = (x >> (11 + 3 * k)) & 1
                m1 = a1 & b1
                m2 = a2 & b2
                m3 = (a1 ^ a2) & (b1 ^ b2)
                g272 ^= m1 ^ m2
                g176 ^= m2 ^ m3
            self.assertEqual(g176, q_eval(176, x))
            self.assertEqual(g272, q_eval(272, x))

    def test_orbit100_semisingular_inverses_and_polar(self) -> None:
        self.assertEqual(92 ^ 140, 208)
        self.assertEqual(len(canonical(polar(92))), 18)
        self.assertEqual(len(canonical(polar(140))), 18)
        self.assertEqual(len(canonical(polar(208))), 12)
        self.assertEqual((polar(208)[3] >> 10) & 1, 1)

        def check_inv(mask: int, inv: list[list[int]]) -> None:
            mat = [[(mask >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
            for i in range(3):
                for j in range(3):
                    lhs = sum(inv[i][t] & mat[t][j] for t in range(3)) & 1
                    rhs = sum(mat[i][t] & inv[t][j] for t in range(3)) & 1
                    self.assertEqual(lhs, 1 if i == j else 0)
                    self.assertEqual(rhs, 1 if i == j else 0)

        check_inv(92, [[0, 0, 1], [0, 1, 1], [1, 0, 0]])
        check_inv(140, [[0, 1, 0], [0, 0, 1], [1, 0, 0]])

    def test_orbit191_and_orbit419_symmetry_words(self) -> None:
        # Orbit 191 canonical representative [94, 266] -> [123, 174]
        w191 = [0, 1, 0, 0, 1, 0, 0, 3, 2, 3, 2, 2, 3]
        trans191 = [move_word(w191, m) for m in [94, 266]]
        self.assertEqual(trans191, [123, 213])
        self.assertEqual([mask_sum(trans191, d) for d in [1, 3]], [123, 174])

        # Orbit 419 ([95, 161, 267]): all 7 hyperplanes -> [123, 174]
        words419 = {
            1: ([1, 0, 0, 1, 0, 0, 2, 2, 3, 2, 3, 2, 2, 3], [213, 174], [3, 2]),
            2: ([0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 3, 2, 3, 2, 2, 3], [174, 213], [3, 1]),
            3: ([2, 2, 3, 2, 2, 3, 2, 3, 2, 2], [213, 123], [2, 3]),
            4: ([0, 1, 2, 2, 3, 2, 2, 3, 2, 3, 2, 2], [213, 123], [2, 3]),
            5: ([1, 0, 0, 2, 2, 3, 2, 3, 2, 2, 3], [174, 213], [3, 1]),
            6: ([1, 0, 0, 2, 2, 3, 2, 2, 3, 2, 3, 2, 2], [123, 174], [1, 2]),
            7: ([2, 2, 3, 2, 3, 2, 2, 3], [123, 174], [1, 2]),
        }
        for m, (word, expected_trans, dec) in words419.items():
            raw = mask_hp([95, 161, 267], m)
            trans = [move_word(word, x) for x in raw]
            self.assertEqual(trans, expected_trans)
            self.assertEqual([mask_sum(trans, d) for d in dec], [123, 174])

    def test_orbit28_and_orbit76_elimination_charts(self) -> None:
        samples = [0, 0x15555, 0x2AAAA, 0x3FFFF, 12345, 54321]
        # Orbit 28: extra = 64, shift bits (9, 12, 15), coeffs (6, 7, 8)
        for t in range(8):
            b0, b1, b2 = (t & 1), (t >> 1) & 1, (t >> 2) & 1
            sh = (b0 << 9) ^ (b1 << 12) ^ (b2 << 15)
            for x in samples:
                self.assertEqual(q_eval(176, x ^ sh), q_eval(176, x))
                self.assertEqual(q_eval(272, x ^ sh), q_eval(272, x))
                dot = (b0 & ((x >> 6) & 1)) ^ (b1 & ((x >> 7) & 1)) ^ (b2 & ((x >> 8) & 1))
                self.assertEqual(q_eval(64, x ^ sh), q_eval(64, x) ^ dot)

        # Orbit 76: extra = 68, shift bits (0, 1, 2, 9, 12, 15), coeffs (11, 14, 17, 6, 7, 8)
        for t in range(64):
            bits = [(t >> i) & 1 for i in range(6)]
            sh = (
                (bits[0] << 0)
                ^ (bits[1] << 1)
                ^ (bits[2] << 2)
                ^ (bits[3] << 9)
                ^ (bits[4] << 12)
                ^ (bits[5] << 15)
            )
            for x in samples:
                self.assertEqual(q_eval(176, x ^ sh), q_eval(176, x))
                self.assertEqual(q_eval(272, x ^ sh), q_eval(272, x))
                coeffs = [(x >> c) & 1 for c in (11, 14, 17, 6, 7, 8)]
                dot = sum(bi & ci for bi, ci in zip(bits, coeffs)) & 1
                self.assertEqual(q_eval(68, x ^ sh), q_eval(68, x) ^ dot)


class TestSharpnessAndAlgebra(unittest.TestCase):
    def test_r4_sharpness_6_gate_circuit_and_nondegeneracy(self) -> None:
        def f4(v: list[int]) -> int:
            return (v[0] & v[1]) ^ (v[2] & v[3]) ^ (v[4] & v[5]) ^ (v[6] & v[7])

        def g4(v: list[int]) -> int:
            return (
                (v[0] & v[1])
                ^ (v[0] & v[3])
                ^ (v[2] & v[1])
                ^ (v[4] & v[5])
                ^ (v[4] & v[7])
                ^ (v[6] & v[5])
            )

        for mask in range(256):
            v = [(mask >> i) & 1 for i in range(8)]
            g0 = v[0] & v[1]
            g1 = v[2] & v[3]
            g2 = (v[0] ^ v[2]) & (v[1] ^ v[3])
            g3 = v[4] & v[5]
            g4_wire = v[6] & v[7]
            g5 = (v[4] ^ v[6]) & (v[5] ^ v[7])
            self.assertEqual(g0 ^ g1 ^ g3 ^ g4_wire, f4(v))
            self.assertEqual(g1 ^ g2 ^ g4_wire ^ g5, g4(v))

        # Check all 3 forms are nondegenerate on Vec 8:
        for fn in (f4, g4, lambda v: f4(v) ^ g4(v)):
            for m in range(1, 256):
                u = [(m >> i) & 1 for i in range(8)]
                self.assertTrue(
                    any(
                        (
                            fn([u[i] ^ (1 if i == k else 0) for i in range(8)])
                            ^ fn(u)
                            ^ fn([1 if i == k else 0 for i in range(8)])
                            ^ fn([0] * 8)
                        )
                        == 1
                        for k in range(8)
                    )
                )

    def test_subcase_2B_f2_determinant_identity_exhaustive(self) -> None:
        counterexamples = 0
        for c1, lL, lR, fb, a, b, K, pL, pR in itertools.product([0, 1], repeat=9):
            def d1(x: int, y: int) -> int:
                return c1 ^ (x & lL) ^ (y & lR) ^ (x & y)

            def phi(x: int, y: int) -> int:
                d = d1(x, y)
                return (d & K) ^ (x & pL) ^ (y & pR) ^ (d & x & fb & a) ^ (d & y & fb & b)

            if phi(0, 0) == phi(1, 0) == phi(0, 1) == phi(1, 1) and ((pL & b) ^ (pR & a)) == 1:
                counterexamples += 1
        self.assertEqual(counterexamples, 0)

    def test_threshold_r9_arithmetic_and_r8_negative_control(self) -> None:
        for r in range(9, 25):
            kcap_2a = (1 << 9) if r == 9 else (1 << (r + 1))
            self.assertLess(144 * (1 << (2 * r - 1)) * kcap_2a, 1 << (4 * r - 2))
            self.assertLess(144 * (1 << (3 * r - 1)), 1 << (4 * r - 2))
        # Negative control: at r = 8 the 144-constant inequality genuinely fails!
        r = 8
        self.assertGreater(144 * (1 << (3 * r - 1)), 1 << (4 * r - 2))


class TestLeanHygieneAndReceipt(unittest.TestCase):
    def test_surplus_one_rigidity_hygiene_and_exports(self) -> None:
        src = (ROOT / "lean/SurplusOneRigidity.lean").read_text()
        self.assertEqual(find_forbidden_tokens(src), [])
        expected_exports = [
            "semisingular_pair_lower_r_plus_1",
            "nonsingular_pair_lower_r_plus_3",
            "pair_123_174_lower12",
            "orbit191_94_266_lower12",
            "gf8_triple_95_161_267_lower13",
            "pair_176_272_lower8",
            "pair_176_272_upper9",
            "pair_92_140_lower10",
            "orbit28_lower11",
            "orbit76_lower14",
            "r4_nonsingular_pair_upper6",
        ]
        for name in expected_exports:
            self.assertIn(f"#print axioms {name}", src)

    def test_negative_control_hygiene_scanner_catches_cheats(self) -> None:
        self.assertIn("sorry", find_forbidden_tokens("theorem bad : False := by sorry"))
        self.assertIn("native_decide", find_forbidden_tokens("theorem bad : True := by native_decide"))
        self.assertIn("axiom", find_forbidden_tokens("axiom cheat : False"))
        self.assertIn("set_option", find_forbidden_tokens("set_option maxHeartbeats 1000000"))
        # Comments must not trigger false positives:
        self.assertEqual(
            find_forbidden_tokens("-- sorry native_decide\n/- axiom cheat : False -/\ntheorem ok : True := trivial\n"),
            [],
        )

    def test_replay_receipt_checksums_and_axioms(self) -> None:
        receipt_path = ROOT / "certificates/three-by-three-lower19-replay.txt"
        if not receipt_path.exists():
            self.skipTest("Replay receipt not yet generated")
        text = receipt_path.read_text()
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, flags=re.DOTALL)
        no_ax = re.findall(r"'([^']+)' does not depend on any axioms", text)
        self.assertGreaterEqual(len(matches) + len(no_ax), 11)
        for name, ax_str in matches:
            axs = {a.strip() for a in ax_str.split(",") if a.strip()}
            self.assertTrue(axs.issubset(allowed), f"Disallowed axioms for {name}: {axs - allowed}")

        sha_lines = re.findall(r"^([0-9a-f]{64})  (.+)$", text, flags=re.MULTILINE)
        self.assertGreaterEqual(len(sha_lines), 13)
        for expected_sha, rel_path in sha_lines:
            actual_sha = hashlib.sha256((ROOT / rel_path).read_bytes()).hexdigest()
            self.assertEqual(actual_sha, expected_sha, f"SHA mismatch for {rel_path}")


if __name__ == "__main__":
    unittest.main()
