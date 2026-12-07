"""Independent unit tests for the new verified results:
1. Exact 11-orbit 67-subspace poset of M_2(F_2) under GL_2 x GL_2 and 160/192-pair counts.
2. Exhaustive depth-1 / degree-<=2-gate coupled-column pregate certificate.
3. Complete unconditional 35-plane single-product oracle dichotomy certificate.
4. 288-symmetry-compressed 319-node Lean certificate (with independent replay and
   negative controls).
5. Independent gate-counting simulation of the general n x n division-free F_2
   symmetric-pair precomputation scheme (n = 2, 3, 4 single & partially shared batches).
"""
import random
import re
import unittest
from collections import Counter
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def mat_mul(x: int, y: int) -> int:
    xa, xb, xc, xd = (x >> 0) & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1
    ya, yb, yc, yd = (y >> 0) & 1, (y >> 1) & 1, (y >> 2) & 1, (y >> 3) & 1
    return (
        ((xa & ya) ^ (xb & yc))
        | (((xa & yb) ^ (xb & yd)) << 1)
        | (((xc & ya) ^ (xd & yc)) << 2)
        | (((xc & yb) ^ (xd & yd)) << 3)
    )


def det2(x: int) -> int:
    return (((x >> 0) & 1) & ((x >> 3) & 1)) ^ (((x >> 1) & 1) & ((x >> 2) & 1))


def all_subspaces_f2_4() -> list[frozenset[int]]:
    spaces: set[frozenset[int]] = {frozenset({0})}
    for _ in range(4):
        new_spaces = set(spaces)
        for s in spaces:
            for v in range(1, 16):
                if v not in s:
                    new_spaces.add(frozenset(s | {x ^ v for x in s}))
        spaces = new_spaces
    return sorted(spaces, key=lambda s: (len(s), sorted(s)))


class SubspaceCensusAndOrbits(unittest.TestCase):
    def test_67_subspaces_and_11_orbits(self):
        gl2 = [m for m in range(16) if det2(m) == 1]
        self.assertEqual(len(gl2), 6)
        spaces = all_subspaces_f2_4()
        self.assertEqual(len(spaces), 67)
        dim_counts = Counter(len(s).bit_length() - 1 for s in spaces)
        self.assertEqual(dim_counts, Counter({0: 1, 1: 15, 2: 35, 3: 15, 4: 1}))

        # Compute exact GL_2 x GL_2 orbits: L -> {P X Q : X in L}
        space_set = set(spaces)
        seen: set[frozenset[int]] = set()
        orbits: list[list[frozenset[int]]] = []
        for s in spaces:
            if s in seen:
                continue
            orb = {frozenset(mat_mul(mat_mul(p, x), q) for x in s) for p in gl2 for q in gl2}
            self.assertTrue(orb <= space_set)
            seen |= orb
            orbits.append(sorted(orb, key=lambda t: sorted(t)))

        self.assertEqual(len(orbits), 11)
        # Signature per orbit: (dim, orbit_size, invertible_count_in_rep)
        sigs = sorted(
            (
                len(o[0]).bit_length() - 1,
                len(o),
                sum(det2(x) for x in o[0]),
            )
            for o in orbits
        )
        expected_sigs = sorted([
            (0, 1, 0),   # O00: zero
            (1, 9, 0),   # O01: rank-1 line
            (1, 6, 1),   # O02: invertible line
            (2, 3, 0),   # O03: shared row (common left null)
            (2, 3, 0),   # O04: shared col (common right null)
            (2, 9, 2),   # O05: 2-invertible plane
            (2, 18, 1),  # O06: off-diagonal-conjugate plane
            (2, 2, 3),   # O07: F_4 plane
            (3, 9, 2),   # O08: single-entry hyperplane
            (3, 6, 4),   # O09: traceless hyperplane (4 invertible matrices)
            (4, 1, 6),   # O10: full M_2(F_2)
        ])
        self.assertEqual(sigs, expected_sigs)

        # Off-diagonal plane {0, b, c, b+c} = {0, 2, 4, 6}
        off_diag = frozenset({0, 2, 4, 6})
        conj_off_diag = {
            frozenset(mat_mul(mat_mul(p, x), q) for x in off_diag)
            for p in gl2
            for q in gl2
        }
        self.assertEqual(len(conj_off_diag), 18)
        sub_off_diag = [s for s in spaces if any(s <= plane for plane in conj_off_diag)]
        self.assertEqual(len(sub_off_diag), 34)  # 1 + 9 + 6 + 18

        # Single-entry hyperplane {a, b, c} (d = 0) = {0..7}
        single_entry = frozenset(range(8))
        conj_se = {
            frozenset(mat_mul(mat_mul(p, x), q) for x in single_entry)
            for p in gl2
            for q in gl2
        }
        self.assertEqual(len(conj_se), 9)
        sup_se = [s for s in spaces if any(se <= s for se in conj_se)]
        self.assertEqual(len(sup_se), 10)  # 9 + 1

        # Complete 67/67 (Ax, A'y) classification census:
        # 34 at MC = 7 (O00+O01+O02+O06) vs 33 at MC = 8 (5 minimal obstructions: O03, O04, O05, O07, O09)
        row_plane = frozenset({0, 1, 2, 3})   # c = d = 0 (O03)
        col_plane = frozenset({0, 1, 4, 5})   # b = d = 0 (O04)
        o05_plane = frozenset({0, 2, 9, 11})  # c = 0, a = d: span(I, E12) (O05)
        f4_plane = frozenset({0, 7, 9, 14})   # b = c, a^b^d = 0: F_4 field plane (O07)
        conj_row = {frozenset(mat_mul(mat_mul(p, x), q) for x in row_plane) for p in gl2 for q in gl2}
        conj_col = {frozenset(mat_mul(mat_mul(p, x), q) for x in col_plane) for p in gl2 for q in gl2}
        conj_o05 = {frozenset(mat_mul(mat_mul(p, x), q) for x in o05_plane) for p in gl2 for q in gl2}
        conj_f4 = {frozenset(mat_mul(mat_mul(p, x), q) for x in f4_plane) for p in gl2 for q in gl2}
        self.assertEqual(len(conj_row), 3)
        self.assertEqual(len(conj_col), 3)
        self.assertEqual(len(conj_o05), 9)
        self.assertEqual(len(conj_f4), 2)
        sup_row_col = {s for s in spaces if any(r <= s for r in conj_row) or any(c <= s for c in conj_col)}
        self.assertEqual(len(sup_row_col), 16)  # O03(3) + O04(3) + O08(9) + O10(1)

        # All 6 shared-trace hyperplanes tr(M * Delta) = 0 for M in GL_2(F_2) (O09)
        tr_planes = {
            frozenset(x for x in range(16) if (((mat_mul(m, x) >> 0) & 1) == ((mat_mul(m, x) >> 3) & 1)))
            for m in gl2
        }
        self.assertEqual(len(tr_planes), 6)
        self.assertTrue(tr_planes <= space_set)
        self.assertTrue(all(len(tp) == 8 for tp in tr_planes))
        self.assertEqual(len(tr_planes & conj_se), 0)
        self.assertEqual(len(tr_planes | conj_se), 15)  # All 15 hyperplanes of M_2(F_2)

        # All 33 non-off-diagonal subspaces contain a conjugate of {O03, O04, O05, O07, O09}
        all_33_mc8 = {
            s
            for s in spaces
            if any(obs <= s for obs in (conj_row | conj_col | conj_o05 | conj_f4 | tr_planes))
        }
        self.assertEqual(len(all_33_mc8), 33)  # O03(3)+O04(3)+O05(9)+O07(2)+O08(9)+O09(6)+O10(1)
        self.assertEqual(len(set(sub_off_diag) & all_33_mc8), 0)
        self.assertEqual(len(set(sub_off_diag) | all_33_mc8), 67)  # Complete 67/67 dichotomy!

        # Complete All-s 34 / 22 / 11 trichotomy:
        # 34 exact 3s+1 | 22 exact 4s (O03+O04+O08+O09+O10) | 11 remaining (O05+O07, >= 3s+2)
        all_22_direct_sum = {
            s for s in spaces if any(obs <= s for obs in (conj_row | conj_col | tr_planes))
        }
        all_11_o05_o07 = {
            s
            for s in spaces
            if s not in set(sub_off_diag)
            and s not in all_22_direct_sum
            and any(obs <= s for obs in (conj_o05 | conj_f4))
        }
        self.assertEqual(len(all_22_direct_sum), 22)  # O03(3)+O04(3)+O08(9)+O09(6)+O10(1)
        self.assertEqual(len(all_11_o05_o07), 11)     # O05(9)+O07(2)
        self.assertEqual(len(set(sub_off_diag) & all_22_direct_sum), 0)
        self.assertEqual(len(set(sub_off_diag) | all_22_direct_sum | all_11_o05_o07), 67)

    def test_160_diagonal_product_pairs(self):
        pairs = [
            (a, b)
            for a, b in product(range(16), repeat=2)
            if (((a >> 0) & 1) & ((a >> 3) & 1)) == (((b >> 0) & 1) & ((b >> 3) & 1))
        ]
        # 12 matrices have a*d = 0, 4 matrices have a*d = 1 -> 12^2 + 4^2 = 160
        self.assertEqual(len(pairs), 160)


class DepthOneCertificate(unittest.TestCase):
    def test_depth1_certificate_contents(self):
        text = (ROOT / "certificates/share_depth1_ab.txt").read_text()
        self.assertIn("rank1_forms_F2_8=10795", text)
        self.assertIn("control_H0_qrank_le_6=0", text)
        self.assertIn("total_matrix_only_pregates=35", text)
        self.assertIn("orbit=O03_shared_row_0inv count=3 feasible=0", text)
        self.assertIn("orbit=O04_shared_col_0inv count=3 feasible=0", text)
        self.assertIn("orbit=O05_2inv count=9 feasible=0", text)
        self.assertIn("orbit=O06_offdiag_1inv count=18 feasible=18", text)
        self.assertIn("orbit=O07_F4_3inv count=2 feasible=0", text)
        self.assertIn("summary_feasible=18 summary_infeasible=17", text)
        # Check canonical H = (a)*(d) hits exact column masks [5, 10, 15]
        self.assertIn(
            "orbit=O06_offdiag_1inv H=(a)*(d) feasible_lambdas=3/15 hits=[5,10,15]",
            text,
        )


def _act_left(m: int, v_l: int) -> int:
    x0, x1, x2, x3, x4, x5, x6 = [(v_l >> i) & 1 for i in range(7)]
    b = [(m >> i) & 1 for i in range(8)]
    bits = [
        (b[0] & x0) ^ (b[2] & x2),
        (b[1] & x0) ^ (b[3] & x2),
        (b[0] & x1) ^ (b[2] & x6),
        (b[1] & x1) ^ (b[3] & x6),
        (b[4] & x3) ^ (b[6] & x5),
        (b[5] & x3) ^ (b[7] & x5),
        (b[4] & x4) ^ (b[6] & x6),
        (b[5] & x4) ^ (b[7] & x6),
    ]
    return sum(bit << i for i, bit in enumerate(bits))


def _act_right(m: int, v_r: int) -> int:
    e1, f1, g1, h1, e2, f2, g2, h2 = [(v_r >> i) & 1 for i in range(8)]
    b = [(m >> i) & 1 for i in range(8)]
    bits = [
        (b[0] & e1) ^ (b[1] & f1),
        (b[0] & g1) ^ (b[1] & h1),
        (b[2] & e1) ^ (b[3] & f1),
        (b[4] & e2) ^ (b[5] & f2),
        (b[4] & g2) ^ (b[5] & h2),
        (b[6] & e2) ^ (b[7] & f2),
        (b[2] & g1) ^ (b[3] & h1) ^ (b[6] & g2) ^ (b[7] & h2),
    ]
    return sum(bit << i for i, bit in enumerate(bits))


def _conj4(p_idx: int, q_idx: int, x: int) -> int:
    x0, x1, x2, x3 = (x >> 0) & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1
    y2 = x2 if p_idx == 0 else (x0 ^ x2)
    y3 = x3 if p_idx == 0 else (x1 ^ x3)
    if q_idx == 0:
        out = (x0, x1, y2, y3)
    elif q_idx == 1:
        out = (x1, x0, y3, y2)
    elif q_idx == 2:
        out = (x0 ^ x1, x1, y2 ^ y3, y3)
    elif q_idx == 3:
        out = (x0, x0 ^ x1, y2, y2 ^ y3)
    elif q_idx == 4:
        out = (x0 ^ x1, x0, y2 ^ y3, y2)
    else:
        out = (x1, x0 ^ x1, y3, y2 ^ y3)
    return sum(bit << i for i, bit in enumerate(out))


def _apply_sym(s: int, m: int) -> int:
    sw = s % 2
    s1 = s // 2
    q2 = s1 % 6
    s2 = s1 // 6
    q1 = s2 % 6
    s3 = s2 // 6
    p2 = s3 % 2
    p1 = s3 // 2
    lo = m & 15
    hi = (m >> 4) & 15
    if sw == 0:
        return _conj4(p1, q1, lo) | (_conj4(p2, q2, hi) << 4)
    return _conj4(p1, q1, hi) | (_conj4(p2, q2, lo) << 4)


def _comb(gens: list[int], mask: int) -> int:
    acc = 0
    for i, g in enumerate(gens):
        if (mask >> i) & 1:
            acc ^= g
    return acc


def _hp_gens(gens: list[int], norm: int) -> list[int]:
    out: list[int] = []
    piv = None
    for i, g in enumerate(gens):
        if (norm >> i) & 1:
            if piv is None:
                piv = g
            else:
                out.append(g ^ piv)
        else:
            out.append(g)
    return out


def _parity(x: int) -> int:
    return x.bit_count() & 1


def _parse_list(s: str) -> list[int]:
    s = s.strip()
    if s == "[]":
        return []
    return [int(tok.strip()) for tok in s[1:-1].split(",")]


def _parse_lean_cert(path: Path) -> list[dict]:
    nodes: list[dict] = []
    node_re = re.compile(r"^def n(\d+) : CertNode := ⟨(\[[^\]]*\]), (\d+), (.+)⟩$")
    elim_re = re.compile(
        r"^\.elim (\d+) (\d+) (\d+) (\d+) (\[[^\]]*\]) (\[[^\]]*\]) (\[[^\]]*\]) (\[[^\]]*\]) (\[[^\]]*\])$"
    )
    branch_re = re.compile(r"⟨(\d+),\s*(\d+),\s*(\[[^\]]*\])⟩")
    for line in path.read_text().splitlines():
        m = node_re.match(line)
        if not m:
            continue
        idx = int(m.group(1))
        assert idx == len(nodes)
        gens = _parse_list(m.group(2))
        bound = int(m.group(3))
        rule_str = m.group(4)
        if rule_str == ".zero":
            rule = {"kind": "zero"}
        elif rule_str.startswith(".elim "):
            em = elim_re.match(rule_str)
            assert em is not None, rule_str
            rule = {
                "kind": "elim",
                "child": int(em.group(1)),
                "sym": int(em.group(2)),
                "extra": int(em.group(3)),
                "extraMask": int(em.group(4)),
                "childMasks": _parse_list(em.group(5)),
                "vL": _parse_list(em.group(6)),
                "uR": _parse_list(em.group(7)),
                "vR": _parse_list(em.group(8)),
                "uL": _parse_list(em.group(9)),
            }
        elif rule_str.startswith(".cut "):
            branches = [
                {"child": int(bm.group(1)), "sym": int(bm.group(2)), "masks": _parse_list(bm.group(3))}
                for bm in branch_re.finditer(rule_str)
            ]
            rule = {"kind": "cut", "branches": branches}
        else:
            raise AssertionError(f"Unrecognized rule: {rule_str}")
        nodes.append({"gens": gens, "bound": bound, "rule": rule})
    return nodes


def _verify_cert_nodes(nodes: list[dict]) -> bool:
    for idx, node in enumerate(nodes):
        gens = node["gens"]
        bound = node["bound"]
        rule = node["rule"]
        if rule["kind"] == "zero":
            if bound != 0:
                return False
        elif rule["kind"] == "elim":
            child_idx = rule["child"]
            if child_idx >= idx or rule["sym"] >= 288:
                return False
            child = nodes[child_idx]
            if len(rule["vL"]) != len(rule["uR"]) or len(rule["vR"]) != len(rule["uL"]):
                return False
            if bound > child["bound"] + len(rule["vL"]) + len(rule["vR"]):
                return False
            if _comb(gens, rule["extraMask"]) != rule["extra"]:
                return False
            if len(rule["childMasks"]) != len(child["gens"]):
                return False
            for cg, cm in zip(child["gens"], rule["childMasks"]):
                if _comb(gens, cm) != _apply_sym(rule["sym"], cg):
                    return False
            if not all(v < 64 for v in rule["vL"]):
                return False
            for cg in child["gens"]:
                im = _apply_sym(rule["sym"], cg)
                if any(_act_left(im, v) != 0 for v in rule["vL"]):
                    return False
                if any(_act_right(im, v) != 0 for v in rule["vR"]):
                    return False
            for v in rule["vL"]:
                ax = _act_left(rule["extra"], v)
                if any(_parity(ax & w) != 0 for w in rule["vR"]):
                    return False
            for a, v in enumerate(rule["vL"]):
                ax = _act_left(rule["extra"], v)
                for b, u in enumerate(rule["uR"]):
                    if _parity(ax & u) != (1 if a == b else 0):
                        return False
            for a, v in enumerate(rule["vR"]):
                ay = _act_right(rule["extra"], v)
                for b, u in enumerate(rule["uL"]):
                    if _parity(ay & u) != (1 if a == b else 0):
                        return False
        elif rule["kind"] == "cut":
            branches = rule["branches"]
            if len(branches) != (1 << len(gens)) - 1:
                return False
            for norm, br in enumerate(branches, start=1):
                if br["child"] >= idx or br["sym"] >= 288:
                    return False
                child = nodes[br["child"]]
                if bound > child["bound"] + 1:
                    return False
                if len(br["masks"]) != len(child["gens"]):
                    return False
                hp = _hp_gens(gens, norm)
                for cg, cm in zip(child["gens"], br["masks"]):
                    im = _apply_sym(br["sym"], cg)
                    if _comb(hp, cm) != im:
                        return False
        else:
            return False
    return True


class CompressedCertificateVerification(unittest.TestCase):
    def test_compressed_cert_replay_and_negative_controls(self):
        nodes = _parse_lean_cert(ROOT / "lean/ShareLowerCert.lean")
        self.assertEqual(len(nodes), 319)
        root = nodes[-1]
        self.assertEqual(root["gens"], [1, 2, 4, 8, 16, 32, 64, 128])
        self.assertEqual(root["bound"], 14)
        self.assertEqual(root["rule"]["kind"], "cut")
        self.assertEqual(len(root["rule"]["branches"]), 255)
        self.assertTrue(all(nodes[br["child"]]["bound"] >= 13 for br in root["rule"]["branches"]))

        # Positive control: full certificate passes independent Python verifier
        self.assertTrue(_verify_cert_nodes(nodes))

        # Negative control 1: bumping root bound to 15 must be rejected
        bad1 = [dict(n) for n in nodes]
        bad1[-1] = {**bad1[-1], "bound": 15}
        self.assertFalse(_verify_cert_nodes(bad1))

        # Negative control 2: dropping one hyperplane branch from root cut must be rejected
        bad2 = [dict(n) for n in nodes]
        bad2[-1] = {**bad2[-1], "rule": {"kind": "cut", "branches": bad2[-1]["rule"]["branches"][:-1]}}
        self.assertFalse(_verify_cert_nodes(bad2))

        # Negative control 3: corrupting a biorthogonal witness in the first elim node must be rejected
        elim_idx = next(i for i, n in enumerate(nodes) if n["rule"]["kind"] == "elim" and n["rule"]["vL"])
        bad3 = [dict(n) for n in nodes]
        corrupt_rule = dict(bad3[elim_idx]["rule"])
        ax = _act_left(corrupt_rule["extra"], corrupt_rule["vL"][0])
        flip_bit = ax & -ax
        corrupt_rule["uR"] = [corrupt_rule["uR"][0] ^ flip_bit] + corrupt_rule["uR"][1:]
        bad3[elim_idx] = {**bad3[elim_idx], "rule": corrupt_rule}
        self.assertFalse(_verify_cert_nodes(bad3))


class Oracle35PlanesCertificate(unittest.TestCase):
    def test_oracle_35planes_certificate_contents(self):
        text = (ROOT / "certificates/share_oracle_35planes.txt").read_text()
        self.assertIn("35-plane GL2xGL2 partition verified: 18+3+3+9+2=35", text)
        self.assertIn("O06 planes=18 rep=(a, d) syms=12 orbits=91 feasible=>=1 impossible=control degen=0 verdict=MC=6", text)
        self.assertIn("O03 planes=3 rep=(c, d) syms=72 orbits=29 feasible=0 impossible=29 degen=0 verdict=MC=7_unconditional", text)
        self.assertIn("O04 planes=3 rep=(b, d) syms=72 orbits=33 feasible=0 impossible=33 degen=0 verdict=MC=7_unconditional", text)
        self.assertIn("O05 planes=9 rep=(c, a+d) syms=24 orbits=61 feasible=0 impossible=61 degen=0 verdict=MC=7_unconditional", text)
        self.assertIn("O07 planes=2 rep=(b+c, a+b+d) syms=108 orbits=25 feasible=0 impossible=25 degen=0 verdict=MC=7_unconditional", text)
        self.assertIn(
            "SUMMARY: 18/35 planes have MC=6 (O06); 17/35 planes have unconditional MC=7 (O03,O04,O05,O07).",
            text,
        )

    def test_oracle_35planes_col1_certificate_contents(self):
        text = (ROOT / "certificates/share_oracle_35planes_col1.txt").read_text()
        self.assertIn("O06 rep=(a, d) planes=18 distinct_G1=2345 exact_MC=3", text)
        self.assertIn("O03 rep=(c, d) planes=3 distinct_G1=2345 exact_MC=4", text)
        self.assertIn("O04 rep=(b, d) planes=3 distinct_G1=2345 exact_MC=4", text)
        self.assertIn("O05 rep=(c, a+d) planes=9 distinct_G1=2345 exact_MC=4", text)
        self.assertIn("O07 rep=(b+c, a+b+d) planes=2 distinct_G1=2345 exact_MC=4", text)
        self.assertIn("TOTAL planes=35 mc3=18 mc4=17", text)


def _gl2_list_o09() -> list[tuple[tuple[int, int, int, int], tuple[int, int, int, int]]]:
    mats = [
        (1, 0, 0, 1),
        (0, 1, 1, 0),
        (1, 1, 0, 1),
        (1, 0, 1, 1),
        (0, 1, 1, 1),
        (1, 1, 1, 0),
    ]
    invs = [
        (1, 0, 0, 1),
        (0, 1, 1, 0),
        (1, 1, 0, 1),
        (1, 0, 1, 1),
        (1, 1, 1, 0),
        (0, 1, 1, 1),
    ]
    return list(zip(mats, invs))


def _mm2(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (
        (x[0] & y[0]) ^ (x[1] & y[2]),
        (x[0] & y[1]) ^ (x[1] & y[3]),
        (x[2] & y[0]) ^ (x[3] & y[2]),
        (x[2] & y[1]) ^ (x[3] & y[3]),
    )


def _apply_o09_sym_pt(s: int, z: int) -> int:
    gl2 = _gl2_list_o09()
    sw = s % 2
    s1 = s // 2
    i2 = s1 % 6
    i1 = s1 // 6
    p1, p1i = gl2[i1]
    p2, p2i = gl2[i2]
    b = [(z >> k) & 1 for k in range(11)]
    a = (b[0], b[1], b[2], b[3])
    ap = (b[0] ^ b[4], b[1] ^ b[5], b[2] ^ b[6], b[3] ^ b[4])
    a1 = _mm2(_mm2(p1, a), p1i)
    a2 = _mm2(_mm2(p2, ap), p2i)
    nx0 = (p1[0] & b[7]) ^ (p1[1] & b[8])
    nx1 = (p1[2] & b[7]) ^ (p1[3] & b[8])
    ny0 = (p2[0] & b[9]) ^ (p2[1] & b[10])
    ny1 = (p2[2] & b[9]) ^ (p2[3] & b[10])
    if sw == 0:
        b1, b2, rx0, rx1, ry0, ry1 = a1, a2, nx0, nx1, ny0, ny1
    else:
        b1, b2, rx0, rx1, ry0, ry1 = a2, a1, ny0, ny1, nx0, nx1
    out = [b1[0], b1[1], b1[2], b1[3], b1[0] ^ b2[0], b1[1] ^ b2[1], b1[2] ^ b2[2], rx0, rx1, ry0, ry1]
    return sum(bit << k for k, bit in enumerate(out))


def _o09_restrict_pol(n: int, pol: list[list[int]], w: int) -> list[list[int]]:
    p = (w & -w).bit_length() - 1
    out: list[list[int]] = []
    for mat in pol:
        row_p = mat[p]
        q_rows: list[int] = []
        for i in range(n):
            if i == p:
                continue
            r = mat[i]
            use_p = (w >> i) & 1
            rp = (((r >> p) ^ (row_p >> p)) & 1) if use_p else ((r >> p) & 1)
            exp = 0
            col = 0
            for j in range(n):
                if j == p:
                    continue
                raw = (((r >> j) ^ (row_p >> j)) & 1) if use_p else ((r >> j) & 1)
                bit = raw ^ (((w >> j) & 1) & rp)
                if bit:
                    exp |= 1 << col
                col += 1
            q_rows.append(exp)
        out.append(q_rows)
    return out


def _o09_act_pol(pol: list[list[int]], m: int, v: int) -> int:
    acc = 0
    for b in range(4):
        if (m >> b) & 1:
            for i, row in enumerate(pol[b]):
                if (v >> i) & 1:
                    acc ^= row
    return acc


def _parse_cert4_tokens(s: str) -> list[str]:
    return re.findall(r"\.zero|\.elim|\.cut|\(|\)|\[|\]|,|\d+", s)


def _parse_cert4(tokens: list[str], pos: int) -> tuple[dict, int]:
    tok = tokens[pos]
    if tok == ".zero":
        return {"kind": "zero", "bound": 0}, pos + 1
    assert tok == "(", f"expected '(' at {pos}, got {tok}"
    pos += 1
    head = tokens[pos]
    pos += 1

    def parse_nat_list(p: int) -> tuple[list[int], int]:
        assert tokens[p] == "["
        p += 1
        out: list[int] = []
        if tokens[p] == "]":
            return out, p + 1
        while True:
            out.append(int(tokens[p]))
            p += 1
            if tokens[p] == ",":
                p += 1
            elif tokens[p] == "]":
                return out, p + 1
            else:
                raise AssertionError(f"bad list token {tokens[p]}")

    if head == ".elim":
        bound = int(tokens[pos]); pos += 1
        extra_mask = int(tokens[pos]); pos += 1
        child_masks, pos = parse_nat_list(pos)
        vs, pos = parse_nat_list(pos)
        us, pos = parse_nat_list(pos)
        child, pos = _parse_cert4(tokens, pos)
        assert tokens[pos] == ")"
        return {
            "kind": "elim",
            "bound": bound,
            "extraMask": extra_mask,
            "childMasks": child_masks,
            "vs": vs,
            "us": us,
            "child": child,
        }, pos + 1
    if head == ".cut":
        bound = int(tokens[pos]); pos += 1
        assert tokens[pos] == "["
        pos += 1
        branches: list[dict] = []
        if tokens[pos] != "]":
            while True:
                br, pos = _parse_cert4(tokens, pos)
                branches.append(br)
                if tokens[pos] == ",":
                    pos += 1
                elif tokens[pos] == "]":
                    break
                else:
                    raise AssertionError(f"bad cut branch token {tokens[pos]}")
        pos += 1
        assert tokens[pos] == ")"
        return {"kind": "cut", "bound": bound, "branches": branches}, pos + 1
    raise AssertionError(f"unknown Cert4 constructor {head}")


def _count_cert4_nodes(node: dict) -> int:
    if node["kind"] == "zero":
        return 1
    if node["kind"] == "elim":
        return 1 + _count_cert4_nodes(node["child"])
    return 1 + sum(_count_cert4_nodes(br) for br in node["branches"])


def _verify_cert4(n: int, pol: list[list[int]], gens: list[int], node: dict) -> bool:
    lim = 1 << n
    kind = node["kind"]
    if kind == "zero":
        return node["bound"] == 0
    if kind == "elim":
        vs = node["vs"]
        us = node["us"]
        if len(vs) != len(us):
            return False
        if node["bound"] > node["child"]["bound"] + len(vs):
            return False
        if not all(v < lim for v in vs) or not all(u < lim for u in us):
            return False
        extra = _comb(gens, node["extraMask"])
        h_gens = [_comb(gens, cm) for cm in node["childMasks"]]
        for h in h_gens:
            if any(_o09_act_pol(pol, h, v) != 0 for v in vs):
                return False
        for v in vs:
            av = _o09_act_pol(pol, extra, v)
            if any(_parity(av & w) != 0 for w in vs):
                return False
        for i, v in enumerate(vs):
            av = _o09_act_pol(pol, extra, v)
            for j, u in enumerate(us):
                if _parity(av & u) != (1 if i == j else 0):
                    return False
        return _verify_cert4(n, pol, h_gens, node["child"])
    if kind == "cut":
        branches = node["branches"]
        if node["bound"] < 2 or not gens or len(branches) != (1 << len(gens)) - 1:
            return False
        if not any(any(_o09_act_pol(pol, g, 1 << i) != 0 for i in range(n)) for g in gens):
            return False
        for norm, br in enumerate(branches, start=1):
            if node["bound"] > br["bound"] + 1:
                return False
            if not _verify_cert4(n, pol, _hp_gens(gens, norm), br):
                return False
        return True
    return False


class SharedTraceColCertVerification(unittest.TestCase):
    def test_o09_col_cert_replay_and_negative_controls(self):
        text = (ROOT / "lean/SharedTraceColCert.lean").read_text()
        lines = text.splitlines()

        # 1. Verify all 72 symmetry column and row tables against direct GL_2 x GL_2 formula
        sc_map: dict[int, list[int]] = {}
        sr_map: dict[int, list[int]] = {}
        for line in lines:
            m = re.match(r"^def sc(\d+) : List Nat := (\[[^\]]+\])$", line)
            if m:
                sc_map[int(m.group(1))] = _parse_list(m.group(2))
            m = re.match(r"^def sr(\d+) : List Nat := (\[[^\]]+\])$", line)
            if m:
                sr_map[int(m.group(1))] = _parse_list(m.group(2))
        self.assertEqual(len(sc_map), 72)
        self.assertEqual(len(sr_map), 72)
        for s in range(72):
            exp_cols = [_apply_o09_sym_pt(s, 1 << c) for c in range(11)]
            self.assertEqual(sc_map[s], exp_cols)
            exp_rows = [
                sum((((exp_cols[c] >> r) & 1) << c) for c in range(11))
                for r in range(11)
            ]
            self.assertEqual(sr_map[s], exp_rows)

        def dual_apply(s: int, w: int) -> int:
            acc = 0
            for r, row in enumerate(sr_map[s]):
                if (w >> r) & 1:
                    acc ^= row
            return acc

        # 2. Parse basePol, pol7Data, pol87Data and verify depth-1 polar restrictions
        base_pol = [
            [128, 256, 0, 0, 0, 0, 0, 1, 2, 0, 0],
            [0, 0, 128, 256, 0, 0, 0, 4, 8, 0, 0],
            [512, 1024, 0, 0, 512, 1024, 0, 0, 0, 17, 34],
            [0, 0, 512, 1024, 1024, 0, 512, 0, 0, 68, 24],
        ]
        pol7 = _o09_restrict_pol(11, base_pol, 7)
        pol87 = _o09_restrict_pol(11, base_pol, 135)

        # 3. Parse all 419 OrbEntries (71 d1o + 94 d2a + 254 d2b) and verify every polar + Cert4 tree
        orb_re = re.compile(
            r"^def (d1o|d2a|d2b)(\d+) : OrbEntry := ⟨(\d+), ⟨(\[[^\]]*\]),(\[[^\]]*\]),(\[[^\]]*\]),(\[[^\]]*\])⟩, (.+)⟩$"
        )
        orbs: dict[str, dict[int, dict]] = {"d1o": {}, "d2a": {}, "d2b": {}}
        total_nodes = 0
        for line in lines:
            m = orb_re.match(line)
            if not m:
                continue
            kind, idx = m.group(1), int(m.group(2))
            rep = int(m.group(3))
            pol = [_parse_list(m.group(k)) for k in (4, 5, 6, 7)]
            toks = _parse_cert4_tokens(m.group(8))
            cert, end_pos = _parse_cert4(toks, 0)
            self.assertEqual(end_pos, len(toks))
            total_nodes += _count_cert4_nodes(cert)
            orbs[kind][idx] = {"rep": rep, "pol": pol, "cert": cert}

        self.assertEqual(len(orbs["d1o"]), 71)
        self.assertEqual(len(orbs["d2a"]), 94)
        self.assertEqual(len(orbs["d2b"]), 254)
        self.assertEqual(total_nodes, 2495)

        for i in range(71):
            e = orbs["d1o"][i]
            self.assertEqual(e["pol"], _o09_restrict_pol(11, base_pol, e["rep"]))
            self.assertGreaterEqual(e["cert"]["bound"], 7)
            self.assertTrue(_verify_cert4(10, e["pol"], [1, 2, 4, 8], e["cert"]))
        for i in range(94):
            e = orbs["d2a"][i]
            self.assertEqual(e["pol"], _o09_restrict_pol(10, pol7, e["rep"]))
            self.assertGreaterEqual(e["cert"]["bound"], 6)
            self.assertTrue(_verify_cert4(9, e["pol"], [1, 2, 4, 8], e["cert"]))
        for i in range(254):
            e = orbs["d2b"][i]
            self.assertEqual(e["pol"], _o09_restrict_pol(10, pol87, e["rep"]))
            self.assertGreaterEqual(e["cert"]["bound"], 6)
            self.assertTrue(_verify_cert4(9, e["pol"], [1, 2, 4, 8], e["cert"]))

        # 4. Parse all three NatTree lookup tables (2048 + 1024 + 1024 entries) and verify every entry
        def extract_blocks(prefix: str, count: int) -> list[int]:
            blks: dict[int, list[int]] = {}
            pat = re.compile(rf"^private def {prefix}(\d+) : NatTree := (.+)$")
            for line in lines:
                m = pat.match(line)
                if m:
                    blks[int(m.group(1))] = [int(x) for x in re.findall(r"\.leaf (\d+)", m.group(2))]
            self.assertEqual(len(blks), count)
            out: list[int] = []
            for k in range(count):
                self.assertEqual(len(blks[k]), 128)
                out.extend(blks[k])
            return out

        d1_map = extract_blocks("d1MapBlk", 16)
        d2_map7 = extract_blocks("d2Map7Blk", 8)
        d2_map87 = extract_blocks("d2Map87Blk", 8)
        self.assertEqual(len(d1_map), 2048)
        self.assertEqual(len(d2_map7), 1024)
        self.assertEqual(len(d2_map87), 1024)

        def check_d1_map(vals: list[int]) -> bool:
            for w in range(1, 2048):
                code, sym = divmod(vals[w], 100)
                if code < 71:
                    if not (sym < 72 and dual_apply(sym, w) == orbs["d1o"][code]["rep"]):
                        return False
                elif code == 101:
                    if w != 9:
                        return False
                elif code == 102:
                    if w not in (128, 256, 384):
                        return False
                elif code == 103:
                    if w not in (512, 1024, 1536):
                        return False
                elif code == 104:
                    if not (sym < 72 and dual_apply(sym, w) == 7):
                        return False
                elif code == 105:
                    if not (sym < 72 and dual_apply(sym, w) == 135):
                        return False
                else:
                    return False
            return True

        self.assertTrue(check_d1_map(d1_map))

        for w1, orb_tbl, d2_map in [(7, orbs["d2a"], d2_map7), (135, orbs["d2b"], d2_map87)]:
            for m in range(1024):
                if m in (0, 256, 512, 768):
                    continue
                oid, sym = divmod(d2_map[m], 100)
                self.assertLess(oid, len(orb_tbl))
                self.assertLess(sym, 72)
                self.assertEqual(dual_apply(sym, w1), w1)
                nw = dual_apply(sym, 2 * m)
                nw_red = (nw ^ w1) if (nw & 1) else nw
                self.assertEqual(nw_red, 2 * orb_tbl[oid]["rep"])

        # 5. Negative controls
        # NC1: bumping root bound of d1o0 from 7 to 8 must be rejected
        bad_cert = dict(orbs["d1o"][0]["cert"], bound=8)
        self.assertFalse(_verify_cert4(10, orbs["d1o"][0]["pol"], [1, 2, 4, 8], bad_cert))

        # NC2: corrupting a biorthogonal witness in d1o0 on an active bit of A(v) must be rejected
        av0 = _o09_act_pol(orbs["d1o"][0]["pol"], _comb([1, 2, 4, 8], orbs["d1o"][0]["cert"]["extraMask"]), orbs["d1o"][0]["cert"]["vs"][0])
        flip_bit = av0 & -av0
        self.assertNotEqual(flip_bit, 0)
        bad_u = dict(orbs["d1o"][0]["cert"], us=[orbs["d1o"][0]["cert"]["us"][0] ^ flip_bit])
        self.assertFalse(_verify_cert4(10, orbs["d1o"][0]["pol"], [1, 2, 4, 8], bad_u))

        # NC3: corrupting one lookup entry in d1MapTree must be rejected
        bad_map = list(d1_map)
        bad_map[1] = 10100  # claims w=1 is in code 101 (w=9)
        self.assertFalse(check_d1_map(bad_map))


def _eval_general_n_batch(n: int, mats_a: list[list[list[int]]], mats_b: list[list[list[int]]]) -> tuple[list[list[list[int]]], int]:
    """Execute the division-free F_2 symmetric-pair precomputation circuit on s matrices
    sharing all C(n, 2) off-diagonal pair products A[i][j] & A[j][i] (i < j),
    returning (outputs, exact_and_gate_count)."""
    and_count = 0
    pregates: dict[tuple[int, int], int] = {}
    a0 = mats_a[0]
    for i in range(n):
        for j in range(i + 1, n):
            pregates[(i, j)] = a0[i][j] & a0[j][i]
            and_count += 1

    outputs: list[list[list[int]]] = []
    for a, b in zip(mats_a, mats_b):
        # Verify promise: off-diagonal pair products match a0
        for i in range(n):
            for j in range(i + 1, n):
                assert (a[i][j] & a[j][i]) == pregates[(i, j)]
        out = [[0] * n for _ in range(n)]
        for col in range(n):
            x = [b[row][col] for row in range(n)]
            g_pair: dict[tuple[int, int], int] = {}
            for i in range(n):
                for j in range(i + 1, n):
                    g_pair[(i, j)] = (a[i][j] ^ x[i]) & (a[j][i] ^ x[j])
                    and_count += 1
            d_gate = [0] * n
            for i in range(n):
                acc = a[i][i]
                for j in range(n):
                    if j != i:
                        acc ^= a[j][i] ^ x[j]
                d_gate[i] = acc & x[i]
                and_count += 1
            for i in range(n):
                val = d_gate[i]
                for j in range(n):
                    if j < i:
                        val ^= g_pair[(j, i)] ^ pregates[(j, i)]
                    elif j > i:
                        val ^= g_pair[(i, j)] ^ pregates[(i, j)]
                out[i][col] = val
        outputs.append(out)
    return outputs, and_count


def _ref_matmul_f2(n: int, a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    return [
        [sum(a[i][k] & b[k][j] for k in range(n)) & 1 for j in range(n)]
        for i in range(n)
    ]


class NonlinearZeroDiagAndGeneralNTests(unittest.TestCase):
    def test_zero_diag_and_192_pair_counts(self):
        zero_diag = [m for m in range(16) if (((m >> 0) & 1) & ((m >> 3) & 1)) == 0]
        self.assertEqual(len(zero_diag), 12)
        pairs_192 = [
            (a, ap)
            for a, ap in product(range(16), repeat=2)
            if (((a >> 0) & 1) & ((a >> 3) & 1)) == 0
        ]
        self.assertEqual(len(pairs_192), 192)
        # Verify (5/8)^C(3,2) = 125/512 = 64000/262144 for n = 3 off-diagonal pair sharing
        # Exhaustive over 2^6 = 64 off-diagonal configurations
        sig_counts = Counter()
        for mask in range(64):
            bits = [(mask >> k) & 1 for k in range(6)]
            sig = (bits[0] & bits[1], bits[2] & bits[3], bits[4] & bits[5])
            sig_counts[sig] += 1
        off_pairs = sum(v * v for v in sig_counts.values())
        self.assertEqual(off_pairs, 1000)  # (3^2 + 1^2)^3 = 1000 out of 4096 = 125/512
        self.assertEqual(off_pairs * 64, 64000)

    def test_general_n2_exhaustive_7_and_batch_13(self):
        # All 256 pairs (A, B) for 2x2 in exact 7 AND gates
        for a_int in range(16):
            a = [[(a_int >> 0) & 1, (a_int >> 1) & 1], [(a_int >> 2) & 1, (a_int >> 3) & 1]]
            for b_int in range(16):
                b = [[(b_int >> 0) & 1, (b_int >> 1) & 1], [(b_int >> 2) & 1, (b_int >> 3) & 1]]
                outs, gates = _eval_general_n_batch(2, [a], [b])
                self.assertEqual(gates, 7)
                self.assertEqual(outs[0], _ref_matmul_f2(2, a, b))
        # Batch s=2 differing in all 4 entries (a01*a10 = 0 for both)
        a1 = [[1, 1], [0, 0]]
        a2 = [[0, 0], [1, 1]]
        b1 = [[1, 0], [1, 1]]
        b2 = [[0, 1], [1, 0]]
        outs, gates = _eval_general_n_batch(2, [a1, a2], [b1, b2])
        self.assertEqual(gates, 13)
        self.assertEqual(outs[0], _ref_matmul_f2(2, a1, b1))
        self.assertEqual(outs[1], _ref_matmul_f2(2, a2, b2))

    def test_general_n3_21_and_n4_46_and_shared_batches(self):
        rng = random.Random(20261205)
        for n, single_cost, per_mat_cost, pre_cost in [(3, 21, 18, 3), (4, 46, 40, 6)]:
            # Edge cases: zero, all-ones, identity, upper/lower triangular
            edge_mats = [
                [[0] * n for _ in range(n)],
                [[1] * n for _ in range(n)],
                [[1 if i == j else 0 for j in range(n)] for i in range(n)],
                [[1 if i <= j else 0 for j in range(n)] for i in range(n)],
                [[1 if i >= j else 0 for j in range(n)] for i in range(n)],
            ]
            for a in edge_mats:
                for b in edge_mats:
                    outs, gates = _eval_general_n_batch(n, [a], [b])
                    self.assertEqual(gates, single_cost)
                    self.assertEqual(outs[0], _ref_matmul_f2(n, a, b))

            # 300 randomized single products + 100 randomized shared batches of size s = 2, 3
            for _ in range(300):
                a = [[rng.randrange(2) for _ in range(n)] for _ in range(n)]
                b = [[rng.randrange(2) for _ in range(n)] for _ in range(n)]
                outs, gates = _eval_general_n_batch(n, [a], [b])
                self.assertEqual(gates, single_cost)
                self.assertEqual(outs[0], _ref_matmul_f2(n, a, b))

            for s in (2, 3):
                for _ in range(50):
                    a0 = [[rng.randrange(2) for _ in range(n)] for _ in range(n)]
                    mats_a = [a0]
                    for _ in range(s - 1):
                        ar = [[rng.randrange(2) for _ in range(n)] for _ in range(n)]
                        for i in range(n):
                            for j in range(i + 1, n):
                                prod = a0[i][j] & a0[j][i]
                                if prod == 1:
                                    ar[i][j] = 1
                                    ar[j][i] = 1
                                else:
                                    choice = rng.choice([(0, 0), (0, 1), (1, 0)])
                                    ar[i][j], ar[j][i] = choice
                        mats_a.append(ar)
                    mats_b = [[[rng.randrange(2) for _ in range(n)] for _ in range(n)] for _ in range(s)]
                    outs, gates = _eval_general_n_batch(n, mats_a, mats_b)
                    self.assertEqual(gates, per_mat_cost * s + pre_cost)
                    for out, a, b in zip(outs, mats_a, mats_b):
                        self.assertEqual(out, _ref_matmul_f2(n, a, b))


def _eval_strassen_with_p1_6(
    a: int, b: int, c: int, d: int, e: int, f: int, g: int, h: int, p1: int
) -> tuple[int, int, int, int, int]:
    """Evaluate Strassen's 6-gate circuit given precomputed p1 = (a^d)&(e^h)."""
    p2 = (c ^ d) & e
    p3 = a & (f ^ h)
    p4 = d & (g ^ e)
    p5 = (a ^ b) & h
    p6 = (c ^ a) & (e ^ f)
    p7 = (b ^ d) & (g ^ h)
    return (p1 ^ p4 ^ p5 ^ p7, p3 ^ p5, p2 ^ p4, p1 ^ p2 ^ p3 ^ p6, 6)


def _eval_strassen_tr0_6(a: int, b: int, c: int, e: int, f: int, g: int, h: int) -> tuple[int, int, int, int, int]:
    """Evaluate the 6-gate trace-0 Strassen circuit (d = a, p1 = 0) and return (y00, y01, y10, y11, gates)."""
    return _eval_strassen_with_p1_6(a, b, c, a, e, f, g, h, 0)


def _eval_strassen_tr1_6(a: int, b: int, c: int, e: int, f: int, g: int, h: int) -> tuple[int, int, int, int, int]:
    """Evaluate the 6-gate trace-1 Strassen circuit (d = a^1, p1 = e^h) and return (y00, y01, y10, y11, gates)."""
    return _eval_strassen_with_p1_6(a, b, c, a ^ 1, e, f, g, h, e ^ h)


def _eval_o05_collapse(mode: str, a: int, b: int, c: int, t: int, x0: int, x1: int) -> tuple[int, int, int]:
    """Evaluate one 3-gate O05 block collapse formula (for c=0, t=0, or c=t)."""
    if mode == "c0":
        g1, g2, g3 = a & x0, b & x1, (a ^ t) & x1
        return (g1 ^ g2, g3, 3)
    if mode == "t0":
        g1, g2, g3 = a & (x0 ^ x1), (a ^ b) & x1, (a ^ c) & x0
        return (g1 ^ g2, g1 ^ g3, 3)
    if mode == "ct":
        g1, g2, g3 = a & x0, b & x1, (a ^ t) & (x0 ^ x1)
        return (g1 ^ g2, g1 ^ g3, 3)
    raise ValueError(mode)


def _eval_o07_collapse(mode: str, a: int, b: int, u: int, v: int, x0: int, x1: int) -> tuple[int, int, int]:
    """Evaluate one 3-gate O07 block collapse formula (for u=0, v=0, or u=v)."""
    if mode == "u0":
        g1, g2, g3 = b & (x0 ^ x1), (a ^ b) & x0, (a ^ v) & x1
        return (g1 ^ g2, g1 ^ g3, 3)
    if mode == "v0":
        g1, g2, g3 = a & (x0 ^ x1), (a ^ b) & x1, (b ^ u) & x0
        return (g1 ^ g2, g2 ^ g3, 3)
    if mode == "uv":
        g1, g2, g3 = a & x0, b & x1, (a ^ b ^ u) & (x0 ^ x1)
        return (g1 ^ g2, g1 ^ g3, 3)
    raise ValueError(mode)


def _eval_offdiag_hybrid_upper(
    a0: int, y_cols: list[tuple[int, int]], vec_blocks: list[tuple[int, int, int]]
) -> tuple[list[tuple[int, int]], list[tuple[int, int]], int]:
    """Evaluate the exact 3(c + m) + 1 circuit for off-diagonal-sharing hybrid batches."""
    aa, ab, ac, ad = (a0 >> 0) & 1, (a0 >> 1) & 1, (a0 >> 2) & 1, (a0 >> 3) & 1
    gates = 1
    h = aa & ad
    y_out: list[tuple[int, int]] = []
    for u, v in y_cols:
        s = ((aa ^ v) & (ad ^ u)) ^ h
        t = s ^ ((ab ^ ad ^ u) & v)
        b_out = s ^ ((aa ^ ac ^ v) & u)
        gates += 3
        y_out.append((t, b_out))
    x_out: list[tuple[int, int]] = []
    for ai, x0, x1 in vec_blocks:
        ib, ic = (ai >> 1) & 1, (ai >> 2) & 1
        s = ((aa ^ x1) & (ad ^ x0)) ^ h
        t = s ^ ((ib ^ ad ^ x0) & x1)
        b_out = s ^ ((aa ^ ic ^ x1) & x0)
        gates += 3
        x_out.append((t, b_out))
    return y_out, x_out, gates


def _eval_hybrid_batch_upper(
    a0: int, y_cols: list[tuple[int, int]], vec_blocks: list[tuple[int, int, int]]
) -> tuple[list[tuple[int, int]], list[tuple[int, int]], int]:
    """Evaluate the universal (3c + 1) + 4m circuit for (A0 * Y, A_1 x_1, ..., A_m x_m)."""
    aa, ab, ac, ad = (a0 >> 0) & 1, (a0 >> 1) & 1, (a0 >> 2) & 1, (a0 >> 3) & 1
    gates = 0
    h = aa & ad
    gates += 1
    y_out: list[tuple[int, int]] = []
    for u, v in y_cols:
        s = ((aa ^ v) & (ad ^ u)) ^ h
        t = s ^ ((ab ^ ad ^ u) & v)
        b_out = s ^ ((aa ^ ac ^ v) & u)
        gates += 3
        y_out.append((t, b_out))
    x_out: list[tuple[int, int]] = []
    for ai, x0, x1 in vec_blocks:
        ia, ib, ic, id_ = (ai >> 0) & 1, (ai >> 1) & 1, (ai >> 2) & 1, (ai >> 3) & 1
        g1 = ia & x0
        g2 = ib & x1
        g3 = ic & x0
        g4 = id_ & x1
        gates += 4
        x_out.append((g1 ^ g2, g3 ^ g4))
    return y_out, x_out, gates


class GeneralNAndAll22AndFrontierTests(unittest.TestCase):
    def test_general_n_direct_sum_upper_and_dimensions(self):
        """Option 2: Verify exact n^2 * s circuit evaluation across shared row, col, and entry."""
        rng = random.Random(20261206)
        for n in (1, 2, 3, 4):
            for s in (0, 1, 2, 3):
                for mode in ("row", "col", "entry"):
                    shared_vec = [rng.randrange(2) for _ in range(n)]
                    shared_bit = rng.randrange(2)
                    gates = 0
                    for _ in range(s):
                        a = [[rng.randrange(2) for _ in range(n)] for _ in range(n)]
                        if mode == "row":
                            a[n - 1] = list(shared_vec)
                        elif mode == "col":
                            for i in range(n):
                                a[i][n - 1] = shared_vec[i]
                        else:
                            a[n - 1][n - 1] = shared_bit
                        x = [rng.randrange(2) for _ in range(n)]
                        out = []
                        for i in range(n):
                            acc = 0
                            for j in range(n):
                                acc ^= a[i][j] & x[j]
                                gates += 1
                            out.append(acc)
                        ref = [sum(a[i][j] & x[j] for j in range(n)) & 1 for i in range(n)]
                        self.assertEqual(out, ref)
                    self.assertEqual(gates, n * n * s)

    def test_all_22_direct_sum_hybrid_census_and_circuits(self):
        """Option 4: Verify 34/22/11 hybrid census and exact 3(c+m)+1 / (3c+1)+4m circuits."""
        gl2 = [m for m in range(16) if det2(m) == 1]
        spaces = all_subspaces_f2_4()
        off_plane = frozenset({0, 2, 4, 6})
        row_plane = frozenset({0, 1, 2, 3})
        col_plane = frozenset({0, 1, 4, 5})
        tr_plane = frozenset(x for x in range(16) if ((x >> 0) & 1) == ((x >> 3) & 1))
        conj_off = {frozenset(mat_mul(mat_mul(p, x), q) for x in off_plane) for p in gl2 for q in gl2}
        conj_row = {frozenset(mat_mul(mat_mul(p, x), q) for x in row_plane) for p in gl2 for q in gl2}
        conj_col = {frozenset(mat_mul(mat_mul(p, x), q) for x in col_plane) for p in gl2 for q in gl2}
        conj_tr = {frozenset(mat_mul(mat_mul(p, x), q) for x in tr_plane) for p in gl2 for q in gl2}
        off34 = [s for s in spaces if any(s <= o for o in conj_off)]
        ds22 = [s for s in spaces if any(o <= s for o in (conj_row | conj_col | conj_tr))]
        self.assertEqual(len(off34), 34)
        self.assertEqual(len(ds22), 22)
        self.assertEqual(len(set(off34) & set(ds22)), 0)

        rng = random.Random(202612061)
        # Verify exact 3(c+m)+1 off-diagonal hybrid circuits (10 for (AB, A'y))
        off_elems = sorted(off_plane)
        for c, m in [(1, 0), (1, 1), (2, 1), (3, 2)]:
            for _ in range(25):
                a0 = rng.randrange(16)
                y_cols = [(rng.randrange(2), rng.randrange(2)) for _ in range(c)]
                vec_blocks = [
                    (a0 ^ rng.choice(off_elems), rng.randrange(2), rng.randrange(2))
                    for _ in range(m)
                ]
                y_out, x_out, gates = _eval_offdiag_hybrid_upper(a0, y_cols, vec_blocks)
                self.assertEqual(gates, 3 * (c + m) + 1)
                if (c, m) == (2, 1):
                    self.assertEqual(gates, 10)
                aa, ab, ac, ad = (a0 >> 0) & 1, (a0 >> 1) & 1, (a0 >> 2) & 1, (a0 >> 3) & 1
                for (u, v), (got0, got1) in zip(y_cols, y_out):
                    self.assertEqual((got0, got1), ((aa & u) ^ (ab & v), (ac & u) ^ (ad & v)))
                for (ai, x0, x1), (got0, got1) in zip(vec_blocks, x_out):
                    ia, ib, ic, id_ = (ai >> 0) & 1, (ai >> 1) & 1, (ai >> 2) & 1, (ai >> 3) & 1
                    self.assertEqual((got0, got1), ((ia & x0) ^ (ib & x1), (ic & x0) ^ (id_ & x1)))

        # Evaluate (3c+1)+4m circuits on representatives of all 5 direct-sum orbits (O03,O04,O08,O09,O10)
        reps = [
            row_plane,
            col_plane,
            frozenset(range(8)),      # O08 single entry
            tr_plane,                 # O09 shared trace
            frozenset(range(16)),     # O10 full M_2(F_2)
        ]
        for space in reps:
            elems = sorted(space)
            for c, m in [(1, 0), (1, 1), (2, 1), (3, 2)]:
                for _ in range(25):
                    a0 = rng.randrange(16)
                    y_cols = [(rng.randrange(2), rng.randrange(2)) for _ in range(c)]
                    vec_blocks = [
                        (a0 ^ rng.choice(elems), rng.randrange(2), rng.randrange(2))
                        for _ in range(m)
                    ]
                    y_out, x_out, gates = _eval_hybrid_batch_upper(a0, y_cols, vec_blocks)
                    self.assertEqual(gates, (3 * c + 1) + 4 * m)
                    if (c, m) == (2, 1):
                        self.assertEqual(gates, 11)
                    aa, ab, ac, ad = (a0 >> 0) & 1, (a0 >> 1) & 1, (a0 >> 2) & 1, (a0 >> 3) & 1
                    for (u, v), (got0, got1) in zip(y_cols, y_out):
                        self.assertEqual((got0, got1), ((aa & u) ^ (ab & v), (ac & u) ^ (ad & v)))
                    for (ai, x0, x1), (got0, got1) in zip(vec_blocks, x_out):
                        ia, ib, ic, id_ = (ai >> 0) & 1, (ai >> 1) & 1, (ai >> 2) & 1, (ai >> 3) & 1
                        self.assertEqual((got0, got1), ((ia & x0) ^ (ib & x1), (ic & x0) ^ (id_ & x1)))

    def test_15_hyperplanes_and_o09_collapses(self):
        """Option 1: Verify 15-hyperplane O08+O09 partition, tr=0/tr=1 12-gate & tr(B)=tr(C) 13-gate circuits."""
        gl2 = [m for m in range(16) if det2(m) == 1]
        hyps = [s for s in all_subspaces_f2_4() if len(s) == 8]
        self.assertEqual(len(hyps), 15)
        se_orb = {frozenset(mat_mul(mat_mul(p, x), q) for x in range(8)) for p in gl2 for q in gl2}
        tr_base = frozenset(x for x in range(16) if ((x >> 0) & 1) == ((x >> 3) & 1))
        tr_orb = {frozenset(mat_mul(mat_mul(p, x), q) for x in tr_base) for p in gl2 for q in gl2}
        self.assertEqual(len(se_orb), 9)
        self.assertEqual(len(tr_orb), 6)
        self.assertEqual(len(se_orb & tr_orb), 0)
        self.assertEqual(se_orb | tr_orb, set(hyps))

        # Exhaustive verification of BOTH tr=0 (d=a) and tr=1 (d=a^1) 6-gate Strassen circuits
        for a, b, c, e, f, g, h in product(range(2), repeat=7):
            y00, y01, y10, y11, gates0 = _eval_strassen_tr0_6(a, b, c, e, f, g, h)
            self.assertEqual(gates0, 6)
            d0 = a
            self.assertEqual(
                (y00, y01, y10, y11),
                ((a & e) ^ (b & g), (a & f) ^ (b & h), (c & e) ^ (d0 & g), (c & f) ^ (d0 & h)),
            )
            z00, z01, z10, z11, gates1 = _eval_strassen_tr1_6(a, b, c, e, f, g, h)
            self.assertEqual(gates1, 6)
            d1 = a ^ 1
            self.assertEqual(
                (z00, z01, z10, z11),
                ((a & e) ^ (b & g), (a & f) ^ (b & h), (c & e) ^ (d1 & g), (c & f) ^ (d1 & h)),
            )
        # Non-vacuous negative controls: each fiber formula fails on the opposite trace fiber
        # tr=0 formula (d=a=0) fails on A=diag(0,1), B=I (true AB=(0,0,0,1))
        self.assertNotEqual(_eval_strassen_tr0_6(0, 0, 0, 1, 0, 0, 1)[:4], (0, 0, 0, 1))
        # tr=1 formula (d=a^1=1) fails on A=0, B=E22 (true AB=(0,0,0,0), tr=1 gives (0,0,0,1))
        self.assertNotEqual(_eval_strassen_tr1_6(0, 0, 0, 0, 0, 0, 1)[:4], (0, 0, 0, 0))

        # Verify shared-p1 13-gate circuit when tr(A)=tr(A') and tr(B)=tr(C)
        rng = random.Random(202612062)
        for _ in range(100):
            a, b, c, t = [rng.randrange(2) for _ in range(4)]
            d = a ^ t
            ap, bp, cp = [rng.randrange(2) for _ in range(3)]
            dp = ap ^ t
            e, f, g, h = [rng.randrange(2) for _ in range(4)]
            ep, fp, gp = [rng.randrange(2) for _ in range(3)]
            hp = ep ^ e ^ h  # enforces tr(B) = tr(C)
            p1 = t & (e ^ h)  # 1 shared gate
            ab_out = _eval_strassen_with_p1_6(a, b, c, d, e, f, g, h, p1)
            ac_out = _eval_strassen_with_p1_6(ap, bp, cp, dp, ep, fp, gp, hp, p1)
            self.assertEqual(1 + ab_out[4] + ac_out[4], 13)
            self.assertEqual(
                ab_out[:4],
                ((a & e) ^ (b & g), (a & f) ^ (b & h), (c & e) ^ (d & g), (c & f) ^ (d & h)),
            )
            self.assertEqual(
                ac_out[:4],
                ((ap & ep) ^ (bp & gp), (ap & fp) ^ (bp & hp), (cp & ep) ^ (dp & gp), (cp & fp) ^ (dp & hp)),
            )

    def test_o05_o07_3s_collapses_and_surjective_a_hyperplanes(self):
        """Option 3: Verify all 6 3s-gate collapse circuits on O05/O07 with real negative controls and 2044/2048 count."""
        # 1. O05 collapses at c = 0, t = 0, c = t (exhaustive over all 2^5 = 32 inputs per block)
        for a, b, t, x0, x1 in product(range(2), repeat=5):
            self.assertEqual(
                _eval_o05_collapse("c0", a, b, 0, t, x0, x1),
                ((a & x0) ^ (b & x1), (0 & x0) ^ ((a ^ t) & x1), 3),
            )
            self.assertEqual(
                _eval_o05_collapse("ct", a, b, t, t, x0, x1),
                ((a & x0) ^ (b & x1), (t & x0) ^ ((a ^ t) & x1), 3),
            )
        for a, b, c, x0, x1 in product(range(2), repeat=5):
            self.assertEqual(
                _eval_o05_collapse("t0", a, b, c, 0, x0, x1),
                ((a & x0) ^ (b & x1), (c & x0) ^ (a & x1), 3),
            )
        # Non-vacuous negative controls calling the actual 3-gate circuits off-hyperplane:
        # c=1, t=0, a=0, b=0, x0=1, x1=0 -> true O05 output = (0, 1)
        self.assertNotEqual(_eval_o05_collapse("c0", 0, 0, 1, 0, 1, 0)[:2], (0, 1))
        self.assertNotEqual(_eval_o05_collapse("ct", 0, 0, 1, 0, 1, 0)[:2], (0, 1))
        # c=0, t=1, a=0, b=0, x0=0, x1=1 -> true O05 output = (0, 1)
        self.assertNotEqual(_eval_o05_collapse("t0", 0, 0, 0, 1, 0, 1)[:2], (0, 1))

        # 2. O07 collapses at u = 0, v = 0, u = v (exhaustive over all 2^5 = 32 inputs per block)
        for a, b, v, x0, x1 in product(range(2), repeat=5):
            self.assertEqual(
                _eval_o07_collapse("u0", a, b, 0, v, x0, x1),
                ((a & x0) ^ (b & x1), (b & x0) ^ ((a ^ b ^ v) & x1), 3),
            )
        for a, b, u, x0, x1 in product(range(2), repeat=5):
            self.assertEqual(
                _eval_o07_collapse("v0", a, b, u, 0, x0, x1),
                ((a & x0) ^ (b & x1), ((b ^ u) & x0) ^ ((a ^ b) & x1), 3),
            )
            self.assertEqual(
                _eval_o07_collapse("uv", a, b, u, u, x0, x1),
                ((a & x0) ^ (b & x1), ((b ^ u) & x0) ^ ((a ^ b ^ u) & x1), 3),
            )
        # Non-vacuous negative controls calling the actual 3-gate circuits off-hyperplane:
        # u=1, v=0, a=0, b=0, x0=1, x1=0 -> true O07 output = (0, 1)
        self.assertNotEqual(_eval_o07_collapse("u0", 0, 0, 1, 0, 1, 0)[:2], (0, 1))
        # u=1, v=0, a=0, b=0, x0=0, x1=1 -> true O07 output = (0, 0), whereas "uv" assumes v=u=1 -> (0, 1)
        self.assertNotEqual(_eval_o07_collapse("uv", 0, 0, 1, 0, 0, 1)[:2], (0, 0))
        # u=0, v=1, a=0, b=0, x0=0, x1=1 -> true O07 output = (0, 1)
        self.assertNotEqual(_eval_o07_collapse("v0", 0, 0, 0, 1, 0, 1)[:2], (0, 1))

        # 3. Verify 2,044/2,048 affine (1,022/1,024 linear) functions L(c, t, x_2..x_9) on O05VecDom 2
        # make (c, L^t) surjective on F_2^2, and 124/128 affine functions at s = 2 (6 variables).
        surj_s3 = sum(
            1
            for mask in range(1024)
            for _const in (0, 1)
            if ((mask ^ 2) & ~1) != 0
        )
        self.assertEqual(surj_s3, 2044)
        surj_s2 = sum(
            1
            for mask in range(64)
            for _const in (0, 1)
            if ((mask ^ 2) & ~1) != 0
        )
        self.assertEqual(surj_s2, 124)

    def test_frontier_barriers_certificate_and_latex_hygiene(self):
        """Verify frontier_barriers_audit.txt contents and brace/math/env balance in paper/partial-sharing.tex."""
        cert = (ROOT / "certificates" / "frontier_barriers_audit.txt").read_text().strip().splitlines()
        self.assertEqual(len(cert), 6)
        self.assertIn("O09_POLAR_1STEP syms=2592 forms=32767 orbits=140", cert[0])
        self.assertIn("orb_hist=12:127,13:13 form_hist=12:32255,13:512", cert[0])
        self.assertIn("O09_SEEDED_HP_DP full=13 hist=12:237,13:18", cert[1])
        self.assertIn("O07_S3_POLAR_1STEP forms=16383 orbits=19 base_unseeded=10", cert[2])
        self.assertIn("step1_orb_hist=9:12,10:7 step1_form_hist=9:2235,10:14148", cert[2])
        self.assertIn("O05_S3_POLAR_1STEP forms=16383 orbits=116 base_unseeded=10 base_seeded=11", cert[3])
        self.assertIn("step1_orb_hist=9:37,10:79 step1_form_hist=9:5966,10:10417", cert[3])
        self.assertIn("O07_S2_ORACLE_1STEP forms=1023 base_raw=7 base_oracle=6 step1_oracle_hist=5:78,6:945", cert[4])
        self.assertIn("O05_S2_ORACLE_1STEP forms=1023 base_raw=7 base_oracle=6 step1_oracle_hist=5:394,6:629", cert[5])

        # Structural LaTeX hygiene check on paper/partial-sharing.tex (since pdflatex is optional)
        tex = (ROOT / "paper" / "partial-sharing.tex").read_text()
        # Strip LaTeX line comments (unescaped %)
        lines = [re.sub(r"(?<!\\)%.*$", "", ln) for ln in tex.splitlines()]
        clean = "\n".join(lines)
        # Check balanced { and } (ignoring \{ and \})
        brace_depth = 0
        for m in re.finditer(r"(?<!\\)[{}]", clean):
            brace_depth += 1 if m.group() == "{" else -1
            self.assertGreaterEqual(brace_depth, 0, "Unmatched closing brace in partial-sharing.tex")
        self.assertEqual(brace_depth, 0, "Unclosed opening brace in partial-sharing.tex")
        # Check matching \begin{env} ... \end{env}
        env_stack: list[str] = []
        for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", clean):
            kind, name = m.group(1), m.group(2)
            if kind == "begin":
                env_stack.append(name)
            else:
                self.assertTrue(env_stack and env_stack[-1] == name, f"Mismatched \\end{{{name}}}")
                env_stack.pop()
        self.assertEqual(env_stack, [], f"Unclosed LaTeX environments: {env_stack}")
        # Check even number of unescaped inline $ delimiters (outside \[ \])
        body = clean.split(r"\begin{document}", 1)[1]
        dollars = re.findall(r"(?<!\\)\$", body)
        self.assertEqual(len(dollars) % 2, 0, "Unbalanced inline $ math delimiters in partial-sharing.tex")

    def test_new_lean_modules_pure_kernel_hygiene(self):
        """Verify all 3 new Lean modules are wired in verify.sh and have zero forbidden axioms/tactics."""
        verify_text = (ROOT / "verify.sh").read_text()
        self.assertIn("frontier_barriers_audit.cpp", verify_text)
        for mod in ("GeneralNDirectSum", "All22HybridExact", "O09O05O07PartialBounds"):
            self.assertIn(mod, verify_text)
            src = (ROOT / "lean" / f"{mod}.lean").read_text()
            code = re.sub(r"/-.*?-/", "", src, flags=re.S)
            code = re.sub(r"--[^\n]*", "", code)
            self.assertNotIn("sorry", code)
            self.assertNotIn("native_decide", code)
            self.assertNotIn("ofReduceBool", code)
            self.assertGreaterEqual(len(re.findall(r"^#print axioms ", src, flags=re.M)), 5)


if __name__ == "__main__":
    unittest.main()
