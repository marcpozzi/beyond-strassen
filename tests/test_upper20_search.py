#!/usr/bin/env python3
"""Independent verification suite with positive and negative controls for Goal #2:
  - Anchored-Winograd general rectangular upper bounds: MC(<n, 2r, p>) <= r(np + n + p - 1)
  - Zero-pregate 21-AND 3x3 circuit (topo-3) and 5 distinct GL_3^3 ⋊ Z_2-inequivalent 21-gate topologies
  - Inner-split Anchored-Winograd 46-AND 4x4 circuit (2 x <4,2,4>_23) with 23 Type-II flip pairs
  - Unconditional Block-Strassen 4x4 pregate-error obstruction (6 <= MC_∧(E_0..E_3) <= 7)
  - Single-column modulo-(A x A) linear surjectivity sanity & negative controls
  - Arbitrary-depth nonlinear-feedback CaDiCaL CEGIS positive & negative controls on 12-var 3x3 column
  - Pure-kernel Lean hygiene & declaration audit on ThreeByThreeUpper20.lean and FourByFourUpper45.lean
"""

import json
import os
import pathlib
import random
import re
import shutil
import subprocess
import tempfile
import unittest
from collections import defaultdict

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
CERT_DIR = ROOT / "certificates"
EXP_DIR = ROOT / "experiments"


def gf2_rank(vecs):
    basis = []
    for v in vecs:
        x = v
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def anchored_winograd_gates(n: int, r: int, p: int):
    """Construct the exact r*(n*p + n + p - 1) depth-1 Anchored-Winograd gates for <n, 2r, p>.
    Variable layout:
      A[i][k] -> index i * (2*r) + k              (0 <= i < n, 0 <= k < 2*r)
      B[k][j] -> index n*(2*r) + k * p + j        (0 <= k < 2*r, 0 <= j < p)
    Output layout:
      C[i][j] -> bit i * p + j
    Returns list of (u_mask, v_mask, w_mask).
    """
    m = 2 * r
    off_b = n * m
    a_idx = lambda i, k: i * m + k
    b_idx = lambda k, j: off_b + k * p + j
    c_bit = lambda i, j: 1 << (i * p + j)
    gates = []
    for q in range(r):
        k0, k1 = 2 * q, 2 * q + 1
        # p - 1 anchored B-column pregates: (B[k0, j] ^ B[k0, 0]) & B[k1, j]
        for j in range(1, p):
            u = (1 << b_idx(k0, j)) | (1 << b_idx(k0, 0))
            v = 1 << b_idx(k1, j)
            w = 0
            for i in range(n):
                w |= c_bit(i, j)
            gates.append((u, v, w))
        # n * (p + 1) row gates
        for i in range(n):
            # G_{i,0} = A[i,k0] & (A[i,k1] ^ B[k0,0]) -> feeds ALL columns j = 0..p-1 of row i
            u_g = 1 << a_idx(i, k0)
            v_g = (1 << a_idx(i, k1)) | (1 << b_idx(k0, 0))
            w_g = 0
            for j in range(p):
                w_g |= c_bit(i, j)
            gates.append((u_g, v_g, w_g))
            # H_{i,0} = A[i,k1] & (A[i,k0] ^ B[k1,0]) -> feeds column 0 of row i
            u_h = 1 << a_idx(i, k1)
            v_h = (1 << a_idx(i, k0)) | (1 << b_idx(k1, 0))
            gates.append((u_h, v_h, c_bit(i, 0)))
            # M_{i,j} = (A[i,k0] ^ B[k1,j]) & (A[i,k1] ^ B[k0,j] ^ B[k0,0]) -> feeds col j >= 1
            for j in range(1, p):
                u_m = (1 << a_idx(i, k0)) | (1 << b_idx(k1, j))
                v_m = (1 << a_idx(i, k1)) | (1 << b_idx(k0, j)) | (1 << b_idx(k0, 0))
                gates.append((u_m, v_m, c_bit(i, j)))
    return gates


def verify_depth1_rect_algebraic(n: int, m: int, p: int, gates, lin_masks=None):
    """Exact algebraic verification over F_2[A, B] of a depth-1 circuit for <n, m, p>.
    Returns (ok_quad, ok_lin, actual_lin_masks).
    If lin_masks is None, checks quadratic part exactly (any linear part can be cancelled for free by XOR).
    If lin_masks is provided, also checks exact linear cancellation with lin_masks.
    """
    n_vars = n * m + m * p
    n_outs = n * p
    off_b = n * m
    # Build alternating bivector (upper triangular pairs) and linear diagonal part per output
    quad = [defaultdict(int) for _ in range(n_outs)]
    diag = [0] * n_outs
    for u, v, w in gates:
        u_bits = [i for i in range(n_vars) if (u >> i) & 1]
        v_bits = [i for i in range(n_vars) if (v >> i) & 1]
        d = u & v
        # Alternating pairs i < j
        pairs = set()
        for i in u_bits:
            for j in v_bits:
                if i != j:
                    pair = (i, j) if i < j else (j, i)
                    if pair in pairs:
                        pairs.remove(pair)
                    else:
                        pairs.add(pair)
        for s in range(n_outs):
            if (w >> s) & 1:
                diag[s] ^= d
                qs = quad[s]
                for pr in pairs:
                    qs[pr] ^= 1
    ok_quad = True
    for i in range(n):
        for j in range(p):
            s = i * p + j
            expected = {(i * m + k, off_b + k * p + j) for k in range(m)}
            actual = {pr for pr, val in quad[s].items() if val}
            if actual != expected:
                ok_quad = False
                break
    ok_lin = True
    if lin_masks is not None:
        ok_lin = (diag == list(lin_masks))
    return ok_quad, ok_lin, diag


def verify_exhaustive_bitparallel(n: int, m: int, p: int, gates, lin_masks):
    """Exhaustive truth-table verification on ALL 2^(n*m + m*p) inputs via Python big-int SIMD."""
    n_vars = n * m + m * p
    total = 1 << n_vars
    full_mask = (1 << total) - 1
    # Construct bitvector for each input variable i: alternating blocks of 2^i zeros and 2^i ones
    var_bv = []
    for i in range(n_vars):
        block = 1 << i
        pat = ((1 << block) - 1) << block  # 0^block 1^block (LSB = 0)
        # Tile pat across total bits using doubling
        cur = pat
        span = 2 * block
        while span < total:
            cur |= cur << span
            span <<= 1
        var_bv.append(cur & full_mask)

    gate_bv = []
    for u, v, _w in gates:
        lu = 0
        lv = 0
        for b in range(n_vars):
            if (u >> b) & 1:
                lu ^= var_bv[b]
            if (v >> b) & 1:
                lv ^= var_bv[b]
        gate_bv.append(lu & lv)

    off_b = n * m
    bad_bits = 0
    for i in range(n):
        for j in range(p):
            s = i * p + j
            tgt = 0
            for k in range(m):
                tgt ^= var_bv[i * m + k] & var_bv[off_b + k * p + j]
            out = 0
            lm = lin_masks[s]
            for b in range(n_vars):
                if (lm >> b) & 1:
                    out ^= var_bv[b]
            for t, (_u, _v, w) in enumerate(gates):
                if (w >> s) & 1:
                    out ^= gate_bv[t]
            bad_bits |= (out ^ tgt)
    return bad_bits.bit_count()


def gate_fingerprint_3x3(gates):
    """GL_3(F_2)^3 ⋊ Z_2-invariant sorted multiset of (pA, pB, pAB, sA, sB, mix) counts."""
    a_mask = (1 << 9) - 1
    b_mask = a_mask << 9
    pA = pB = pAB = sA = sB = mix = 0
    for u, v, _w in gates:
        uA, uB = u & a_mask, u & b_mask
        vA, vB = v & a_mask, v & b_mask
        if uB == 0 and vB == 0:
            pA += 1
        elif uA == 0 and vA == 0:
            pB += 1
        else:
            # Check basis of span(u, v) = {u, v, u^v}
            span = (u, v, u ^ v)
            has_pure_A = any((x & b_mask) == 0 for x in span)
            has_pure_B = any((x & a_mask) == 0 for x in span)
            if has_pure_A and has_pure_B:
                pAB += 1
            elif has_pure_A:
                sA += 1
            elif has_pure_B:
                sB += 1
            else:
                mix += 1
    return (len(gates), pA, pB, pAB, sA, sB, mix)


def count_type2_flips(gates):
    """Count unordered pairs (i, j) whose output masks match (w_i == w_j), enabling Type-II Sp(4) swaps."""
    cnt = 0
    k = len(gates)
    for i in range(k):
        wi = gates[i][2]
        for j in range(i + 1, k):
            if gates[j][2] == wi:
                cnt += 1
    return cnt


def strip_lean_comments(text: str) -> str:
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0 and text[i:i+2] == "--":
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


class TestUpper20SearchAndTheorems(unittest.TestCase):
    def test_anchored_winograd_algebraic_and_exhaustive(self):
        cases = [
            (2, 1, 2, 7),
            (2, 1, 3, 10),
            (3, 1, 3, 14),
            (4, 1, 4, 23),
            (3, 2, 3, 28),
            (5, 1, 5, 34),
            (4, 2, 4, 46),
        ]
        for n, r, p, expected_k in cases:
            gates = anchored_winograd_gates(n, r, p)
            self.assertEqual(len(gates), expected_k)
            ok_q, ok_l, diag = verify_depth1_rect_algebraic(n, 2 * r, p, gates)
            self.assertTrue(ok_q, f"Algebraic check failed for <{n},{2*r},{p}>")
            self.assertTrue(ok_l)
            # All diag bits in Anchored-Winograd are zero (no linear correction needed!)
            self.assertEqual(diag, [0] * (n * p))

        # Exhaustive truth-table verification on all 2^16 = 65,536 inputs of <3, 2, 3>
        gates_323 = anchored_winograd_gates(3, 1, 3)
        self.assertEqual(verify_exhaustive_bitparallel(3, 2, 3, gates_323, [0] * 9), 0)

        # Verify saved flip-graph <3, 2, 3> certificate (14 gates)
        cert_323 = json.loads((CERT_DIR / "three-by-three-upper20-rect-323.json").read_text())
        self.assertEqual(cert_323["shape"], [3, 2, 3])
        self.assertEqual(cert_323["num_gates"], 14)
        g_cert = [(g["u"], g["v"], g["w"]) for g in cert_323["gates"]]
        ok_q, _, diag_cert = verify_depth1_rect_algebraic(3, 2, 3, g_cert)
        self.assertTrue(ok_q)
        self.assertEqual(verify_exhaustive_bitparallel(3, 2, 3, g_cert, diag_cert), 0)

        # Negative control: corrupting a single gate input bit breaks both algebraic and exhaustive checks
        bad_gates = list(gates_323)
        u0, v0, w0 = bad_gates[0]
        bad_gates[0] = (u0 ^ 1, v0, w0)
        ok_q_bad, _, _ = verify_depth1_rect_algebraic(3, 2, 3, bad_gates)
        self.assertFalse(ok_q_bad)
        self.assertGreater(verify_exhaustive_bitparallel(3, 2, 3, bad_gates, [0] * 9), 0)

    def test_zero_pregate_3x3_circuits_and_lean_match(self):
        # Parse zeroPregateGates and zeroPregateLin directly from lean/ThreeByThreeUpper20.lean
        lean_src = (LEAN_DIR / "ThreeByThreeUpper20.lean").read_text()
        m_gates = re.search(r"def zeroPregateGates.*?\[(.*?)\]", lean_src, flags=re.DOTALL)
        self.assertIsNotNone(m_gates)
        lean_gates = [
            (int(a), int(b), int(c))
            for a, b, c in re.findall(r"\((\d+),\s*(\d+),\s*(\d+)\)", m_gates.group(1))
        ]
        m_lin = re.search(r"def zeroPregateLin\s*:\s*List Nat\s*:=\s*\[([^\]]+)\]", lean_src)
        self.assertIsNotNone(m_lin)
        lean_lin = [int(x.strip()) for x in m_lin.group(1).split(",")]
        self.assertEqual(len(lean_gates), 21)
        self.assertEqual(len(lean_lin), 9)

        # Confirm exact gate-by-gate agreement with certificates/three-by-three-upper20-v4-topo-3.json
        topo3 = json.loads((CERT_DIR / "three-by-three-upper20-v4-topo-3.json").read_text())
        topo3_gates = [(g["u"], g["v"], g["w"]) for g in topo3["gates"]]
        self.assertEqual(lean_gates, topo3_gates)

        # Verify algebraic + exhaustive 2^18 = 262,144 truth-table check on ALL 5 saved 21-gate 3x3 topologies
        cert_files = [
            "three-by-three-upper20-v4-best.json",
            "three-by-three-upper20-v4-topo-2.json",
            "three-by-three-upper20-v4-topo-3.json",
            "three-by-three-upper20-v4-topo-4.json",
            "three-by-three-upper20-v4-topo-5.json",
        ]
        fps = {}
        for fname in cert_files:
            data = json.loads((CERT_DIR / fname).read_text())
            self.assertEqual(data["n"], 3)
            self.assertEqual(data["num_gates"], 21)
            gates = [(g["u"], g["v"], g["w"]) for g in data["gates"]]
            lin = lean_lin if fname.endswith("topo-3.json") else None
            ok_q, ok_l, diag = verify_depth1_rect_algebraic(3, 3, 3, gates, lin_masks=lin)
            self.assertTrue(ok_q, f"Quadratic verification failed on {fname}")
            self.assertTrue(ok_l, f"Linear verification failed on {fname}")
            self.assertEqual(
                verify_exhaustive_bitparallel(3, 3, 3, gates, diag),
                0,
                f"Exhaustive 2^18 check failed on {fname}",
            )
            fps[fname] = gate_fingerprint_3x3(gates)

        # All 5 saved 21-gate topologies must have pairwise distinct GL_3^3 ⋊ Z_2 invariants
        self.assertEqual(len(set(fps.values())), 5, f"Expected 5 distinct fingerprints, got {fps}")
        # Confirm topo-3 and topo-5 have ZERO pure A x A and ZERO pure B x B gates
        for zero_name in ("three-by-three-upper20-v4-topo-3.json", "three-by-three-upper20-v4-topo-5.json"):
            _, pA, pB, *_ = fps[zero_name]
            self.assertEqual((pA, pB), (0, 0), f"{zero_name} should have zero pure A x A and B x B gates")

        # Negative control: dropping or perturbing one gate of topo-3 breaks exhaustive verification
        self.assertGreater(verify_exhaustive_bitparallel(3, 3, 3, lean_gates[:-1], lean_lin), 0)
        mutated = list(lean_gates)
        mutated[0] = (mutated[0][0] ^ 1, mutated[0][1], mutated[0][2])
        self.assertGreater(verify_exhaustive_bitparallel(3, 3, 3, mutated, lean_lin), 0)

    def test_4x4_anchored_46_seed_and_flip_degree(self):
        seeds = json.loads((CERT_DIR / "four-by-four-upper45-new46-seeds.json").read_text())
        self.assertGreaterEqual(len(seeds), 1)
        s0 = seeds[0]
        self.assertEqual(s0["n"], 4)
        self.assertEqual(s0["num_gates"], 46)
        gates = [(g["u"], g["v"], g["w"]) for g in s0["gates"]]
        ok_q, _, _ = verify_depth1_rect_algebraic(4, 4, 4, gates)
        self.assertTrue(ok_q)
        # Anchored 2 x <4,2,4>_23 has 23 immediate Type-II symplectic flip pairs
        self.assertEqual(count_type2_flips(gates), 23)
        # Also verify our canonical anchored_winograd_gates(4, 2, 4) has 23 Type-II flip pairs
        canon46 = anchored_winograd_gates(4, 2, 4)
        self.assertEqual(len(canon46), 46)
        self.assertEqual(count_type2_flips(canon46), 23)
        # Negative control: corrupting one bit fails algebraic verification
        bad = list(gates)
        bad[5] = (bad[5][0] ^ 4, bad[5][1], bad[5][2])
        ok_bad, _, _ = verify_depth1_rect_algebraic(4, 4, 4, bad)
        self.assertFalse(ok_bad)

    def test_strassen_block_pregate_obstruction(self):
        strassen_L = [[0, 3], [2, 3], [0], [3], [0, 1], [0, 2], [1, 3]]
        strassen_R = [[0, 3], [0], [1, 3], [0, 2], [3], [0, 1], [2, 3]]
        strassen_C = [[0, 3, 4, 6], [2, 4], [1, 3], [0, 1, 2, 5]]

        # 1. Build 4x4 symmetric matrices M_0..M_3 for E_0..E_3
        Ms = []
        for idxs in strassen_C:
            M = [[0] * 4 for _ in range(4)]
            for t in idxs:
                for i in strassen_L[t]:
                    for j in strassen_L[t]:
                        M[i][j] ^= 1
            Ms.append(M)

        def mat_for_mask(mask):
            M = [[0] * 4 for _ in range(4)]
            for s in range(4):
                if (mask >> s) & 1:
                    for i in range(4):
                        for j in range(4):
                            M[i][j] ^= Ms[s][i][j]
            return M

        def rank4(M):
            return gf2_rank([sum(M[i][j] << j for j in range(4)) for i in range(4)])

        # Check half-polar-rank distribution across all 15 nonzero combinations
        dist = defaultdict(int)
        for c in range(1, 16):
            M = mat_for_mask(c)
            for i in range(4):
                for j in range(4):
                    self.assertEqual(M[i][j], M[j][i])  # symmetric
            dist[rank4(M)] += 1
        self.assertEqual(sorted(dist.items()), [(2, 4), (3, 6), (4, 5)])

        # Check exact nonsingular triple (6, 11, 13)
        self.assertEqual(6 ^ 11, 13)
        for m in (6, 11, 13):
            self.assertEqual(rank4(mat_for_mask(m)), 4)

        # Negative controls: masks 1 (rank 3), 2 (rank 2), 15 (rank 2) are degenerate
        self.assertEqual(rank4(mat_for_mask(1)), 3)
        self.assertEqual(rank4(mat_for_mask(2)), 2)
        self.assertEqual(rank4(mat_for_mask(15)), 2)

        # Check exact bridge on random 4x4 Boolean matrices (A, B)
        rng = random.Random(2026)
        for _ in range(50):
            A = [[rng.randrange(2) for _ in range(4)] for _ in range(4)]
            B = [[rng.randrange(2) for _ in range(4)] for _ in range(4)]
            blocksA = [[[A[2*(b//2)+i][2*(b%2)+j] for j in range(2)] for i in range(2)] for b in range(4)]
            blocksB = [[[B[2*(b//2)+i][2*(b%2)+j] for j in range(2)] for i in range(2)] for b in range(4)]
            # 7 products using 6-gate symmetric-pair 2x2 without pregate
            prods = []
            for t in range(7):
                X = [[0, 0], [0, 0]]
                Y = [[0, 0], [0, 0]]
                for b in strassen_L[t]:
                    for i in range(2):
                        for j in range(2):
                            X[i][j] ^= blocksA[b][i][j]
                for b in strassen_R[t]:
                    for i in range(2):
                        for j in range(2):
                            Y[i][j] ^= blocksB[b][i][j]
                out = [[0, 0], [0, 0]]
                for j in range(2):
                    g = (X[0][1] ^ Y[0][j]) & (X[1][0] ^ Y[1][j])
                    out[0][j] = ((X[0][0] ^ X[1][0] ^ Y[1][j]) & Y[0][j]) ^ g
                    out[1][j] = ((X[1][1] ^ X[0][1] ^ Y[0][j]) & Y[1][j]) ^ g
                prods.append(out)
            u = [blocksA[b][0][1] for b in range(4)]
            v = [blocksA[b][1][0] for b in range(4)]
            for s in range(4):
                br, bc = s // 2, s % 2
                err_s = 0
                for i in range(4):
                    for j in range(4):
                        if Ms[s][i][j]:
                            err_s ^= u[i] & v[j]
                for ir in range(2):
                    for ic in range(2):
                        r, c = 2 * br + ir, 2 * bc + ic
                        true_val = 0
                        for k in range(4):
                            true_val ^= A[r][k] & B[k][c]
                        bs_val = 0
                        for t in strassen_C[s]:
                            bs_val ^= prods[t][ir][ic]
                        self.assertEqual(bs_val ^ true_val, err_s)

        # Check all 2^7 = 128 left/right orientations of the 7 Strassen block pregates
        # (left uses u_a * v_b on A; right uses x_a * y_b on B, 16 variables total)
        def biv16(m_u, m_v):
            res = 0
            bit = 0
            for i in range(16):
                ui, vi = (m_u >> i) & 1, (m_v >> i) & 1
                for j in range(i + 1, 16):
                    if (ui & ((m_v >> j) & 1)) ^ (vi & ((m_u >> j) & 1)):
                        res |= 1 << bit
                    bit += 1
            return res

        def half_rank16(biv):
            rows = [0] * 16
            bit = 0
            for i in range(16):
                for j in range(i + 1, 16):
                    if (biv >> bit) & 1:
                        rows[i] |= 1 << j
                        rows[j] |= 1 << i
                    bit += 1
            return gf2_rank(rows) // 2

        for orient in range(128):
            p_biv = []
            for t in range(7):
                if (orient >> t) & 1:
                    mu = sum(1 << (8 + b) for b in strassen_R[t])
                    mv = sum(1 << (12 + b) for b in strassen_R[t])
                else:
                    mu = sum(1 << b for b in strassen_L[t])
                    mv = sum(1 << (4 + b) for b in strassen_L[t])
                p_biv.append(biv16(mu, mv))
            es = []
            for s in range(4):
                x = 0
                for t in strassen_C[s]:
                    x ^= p_biv[t]
                es.append(x)
            self.assertEqual(gf2_rank(es), 4)
            max_hr = max(
                half_rank16(
                    (es[0] if c & 1 else 0)
                    ^ (es[1] if c & 2 else 0)
                    ^ (es[2] if c & 4 else 0)
                    ^ (es[3] if c & 8 else 0)
                )
                for c in range(1, 16)
            )
            self.assertGreaterEqual(max_hr, 4)

    def test_single_col_linear_surjectivity_audit(self):
        def col_surjectivity_rank(n, gates):
            """For single-column A*x mod (A x A), check GF(2) rank of the n^2 A-x entries
            reachable by linear combinations of gates (u_t, v_t) where u_t = (a_t, x_t)."""
            # Each gate (a1, x1, a2, x2) produces:
            #   - A-x bilinear part: a1 x2^T ^ a2 x1^T (n^2 bits)
            #   - x-x alternating part: x1 ^ x2 (n*(n-1)/2 bits)
            # Valid output linear combinations must kill x-x part and span all n^2 A-x bits.
            n_xx = n * (n - 1) // 2
            n_ax = n * n
            k = len(gates)
            # Build k vectors of length (n_xx + n_ax); find basis of kernel on x-x coords
            xx_rows = []
            ax_rows = []
            for a1, x1, a2, x2 in gates:
                xx = 0
                bit = 0
                for i in range(n):
                    for j in range(i + 1, n):
                        if (((x1 >> i) & 1) & ((x2 >> j) & 1)) ^ (((x1 >> j) & 1) & ((x2 >> i) & 1)):
                            xx |= 1 << bit
                        bit += 1
                ax = 0
                for r in range(n * n):
                    a1r, a2r = (a1 >> r) & 1, (a2 >> r) & 1
                    for c in range(n):
                        # Only care about A[r] * x[c] (actually r is (i,j), c is k; full n^2 x n space!)
                        pass
                # Full (n^2 * n) A-x tensor: map to the n target entries of A*x -> project onto
                # ALL n^2 * n A-x entries (so each target (A*x)_i is one vector in F_2^{n^3})
                ax_full = 0
                for idx in range(n * n):
                    a1i, a2i = (a1 >> idx) & 1, (a2 >> idx) & 1
                    for c in range(n):
                        val = (a1i & ((x2 >> c) & 1)) ^ (a2i & ((x1 >> c) & 1))
                        if val:
                            ax_full |= 1 << (idx * n + c)
                xx_rows.append(xx)
                ax_rows.append(ax_full)
            # Find basis of {comb in F_2^k : sum comb_t * xx_rows[t] == 0}
            # Solve via Gaussian elimination keeping track of combination masks
            piv = {}
            ker_ax = []
            for t in range(k):
                x = xx_rows[t]
                ax = ax_rows[t]
                for p in sorted(piv.keys(), reverse=True):
                    if (x >> p) & 1:
                        px, pax = piv[p]
                        x ^= px
                        ax ^= pax
                if x:
                    piv[x.bit_length() - 1] = (x, ax)
                else:
                    ker_ax.append(ax)
            # Target vectors for (A*x)_0 .. (A*x)_{n-1}
            targets = []
            for i in range(n):
                tv = 0
                for j in range(n):
                    tv |= 1 << ((i * n + j) * n + j)
                targets.append(tv)
            rk_ker = gf2_rank(ker_ax)
            rk_with_tgt = gf2_rank(ker_ax + targets)
            return rk_ker == rk_with_tgt

        def gsu_col_gates(n):
            gates = []
            # C(n,2) pair gates: (A[i,j] ^ x_i) & (A[j,i] ^ x_j)
            for i in range(n):
                for j in range(i + 1, n):
                    gates.append((1 << (i * n + j), 1 << i, 1 << (j * n + i), 1 << j))
            # n diagonal gates: (A[i,i] ^ sum_{j!=i} (A[j,i] ^ x_j)) & x_i
            for i in range(n):
                a_m = 1 << (i * n + i)
                x_m = 0
                for j in range(n):
                    if j != i:
                        a_m |= 1 << (j * n + i)
                        x_m |= 1 << j
                gates.append((a_m, x_m, 0, 1 << i))
            return gates

        # Positive controls: GSU(3) (6 gates) and GSU(4) (10 gates) span all column targets mod (A x A)
        g3 = gsu_col_gates(3)
        self.assertEqual(len(g3), 6)
        self.assertTrue(col_surjectivity_rank(3, g3))
        g4 = gsu_col_gates(4)
        self.assertEqual(len(g4), 10)
        self.assertTrue(col_surjectivity_rank(4, g4))

        # Negative controls: deleting any single gate breaks surjectivity!
        for idx in range(len(g3)):
            self.assertFalse(col_surjectivity_rank(3, g3[:idx] + g3[idx + 1:]))
        for idx in range(len(g4)):
            self.assertFalse(col_surjectivity_rank(4, g4[:idx] + g4[idx + 1:]))

    def test_cadical_col12_arbitrary_depth_cegis(self):
        cadical = shutil.which("cadical") or "/opt/homebrew/bin/cadical"
        if not os.path.exists(cadical):
            self.skipTest("cadical not installed")

        # Pure-Python 4096-bit bit-parallel verifier for 12-variable single-column 3x3 (A * b)
        total = 4096
        full = (1 << total) - 1
        var_bv = []
        for i in range(12):
            block = 1 << i
            pat = ((1 << block) - 1) << block
            cur, span = pat, 2 * block
            while span < total:
                cur |= cur << span
                span <<= 1
            var_bv.append(cur & full)
        pre_bv = [
            var_bv[1] & var_bv[3],
            var_bv[2] & var_bv[6],
            var_bv[5] & var_bv[7],
        ]
        tgt_bv = [
            (var_bv[s * 3 + 0] & var_bv[9])
            ^ (var_bv[s * 3 + 1] & var_bv[10])
            ^ (var_bv[s * 3 + 2] & var_bv[11])
            for s in range(3)
        ]

        def verify_col12_py(gspec, ospec):
            g = list(pre_bv)
            for lc, li, lg, rc, ri, rg in gspec:
                L = full if lc else 0
                R = full if rc else 0
                for b in range(12):
                    if (li >> b) & 1:
                        L ^= var_bv[b]
                    if (ri >> b) & 1:
                        R ^= var_bv[b]
                for j in range(len(g)):
                    if (lg >> j) & 1:
                        L ^= g[j]
                    if (rg >> j) & 1:
                        R ^= g[j]
                g.append(L & R)
            bad = 0
            for s in range(3):
                oc, oi, og = ospec[s]
                out = full if oc else 0
                for b in range(12):
                    if (oi >> b) & 1:
                        out ^= var_bv[b]
                for j in range(len(g)):
                    if (og >> j) & 1:
                        out ^= g[j]
                bad |= out ^ tgt_bv[s]
            if bad == 0:
                return 0, []
            all_bad = [z for z in range(total) if (bad >> z) & 1]
            # Pick diverse counterexamples across all 12 bits (not just lowest indices)
            step = max(1, len(all_bad) // 12)
            cexs = [all_bad[i] for i in range(0, len(all_bad), step)][:12]
            return len(all_bad), cexs

        class CNF:
            def __init__(self):
                self.nvars = 0
                self.clauses = []

            def new_var(self):
                self.nvars += 1
                return self.nvars

            def add(self, *lits):
                self.clauses.append(lits)

            def add_and(self, out, a, b):
                self.add(-out, a)
                self.add(-out, b)
                self.add(out, -a, -b)

            def add_xor2(self, out, a, b):
                self.add(-out, a, b)
                self.add(-out, -a, -b)
                self.add(out, -a, b)
                self.add(out, a, -b)

            def add_xor_chain(self, lits, target_val=None):
                if len(lits) == 1:
                    if target_val is not None:
                        self.add(lits[0] if target_val == 1 else -lits[0])
                        return lits[0]
                    return lits[0]
                cur = lits[0]
                for x in lits[1:-1]:
                    nxt = self.new_var()
                    self.add_xor2(nxt, cur, x)
                    cur = nxt
                last = lits[-1]
                if target_val is not None:
                    if target_val == 0:
                        self.add(-cur, last)
                        self.add(cur, -last)
                    else:
                        self.add(cur, last)
                        self.add(-cur, -last)
                    return None
                out = self.new_var()
                self.add_xor2(out, cur, last)
                return out

        def run_cegis(frozen, n_free, init_samples=24, timeout=15):
            F = len(frozen)
            K = F + n_free
            rng = random.Random(7)
            samples = [0]
            for i in range(3):
                for k in range(3):
                    samples.append((1 << (i * 3 + k)) | (1 << (9 + k)))
            while len(samples) < init_samples:
                z = rng.randrange(4096)
                if z not in samples:
                    samples.append(z)
            for _ in range(1, 20):
                cnf = CNF()
                Lc = [cnf.new_var() for _ in range(n_free)]
                Rc = [cnf.new_var() for _ in range(n_free)]
                Li = [[cnf.new_var() for _ in range(12)] for _ in range(n_free)]
                Ri = [[cnf.new_var() for _ in range(12)] for _ in range(n_free)]
                Lg = [[cnf.new_var() for _ in range(3 + F + r)] for r in range(n_free)]
                Rg = [[cnf.new_var() for _ in range(3 + F + r)] for r in range(n_free)]
                Oc = [cnf.new_var() for _ in range(3)]
                Oi = [[cnf.new_var() for _ in range(12)] for _ in range(3)]
                Og = [[cnf.new_var() for _ in range(3 + K)] for _ in range(3)]
                for z in samples:
                    pvals = [
                        ((z >> 1) & 1) & ((z >> 3) & 1),
                        ((z >> 2) & 1) & ((z >> 6) & 1),
                        ((z >> 5) & 1) & ((z >> 7) & 1),
                    ]
                    for u, v in frozen:
                        pvals.append(((u & z).bit_count() & 1) & ((v & z).bit_count() & 1))
                    gvars = []
                    for r in range(n_free):
                        lt = [Lc[r]] + [Li[r][b] for b in range(12) if (z >> b) & 1]
                        rt = [Rc[r]] + [Ri[r][b] for b in range(12) if (z >> b) & 1]
                        for j in range(3 + F):
                            if pvals[j]:
                                lt.append(Lg[r][j])
                                rt.append(Rg[r][j])
                        for j in range(r):
                            p1 = cnf.new_var()
                            cnf.add_and(p1, Lg[r][3 + F + j], gvars[j])
                            lt.append(p1)
                            p2 = cnf.new_var()
                            cnf.add_and(p2, Rg[r][3 + F + j], gvars[j])
                            rt.append(p2)
                        lv = cnf.add_xor_chain(lt)
                        rv = cnf.add_xor_chain(rt)
                        gv = cnf.new_var()
                        cnf.add_and(gv, lv, rv)
                        gvars.append(gv)
                    for s in range(3):
                        ot = [Oc[s]] + [Oi[s][b] for b in range(12) if (z >> b) & 1]
                        for j in range(3 + F):
                            if pvals[j]:
                                ot.append(Og[s][j])
                        for r in range(n_free):
                            pv = cnf.new_var()
                            cnf.add_and(pv, Og[s][3 + F + r], gvars[r])
                            ot.append(pv)
                        tgt = (
                            (((z >> (s * 3 + 0)) & 1) & ((z >> 9) & 1))
                            ^ (((z >> (s * 3 + 1)) & 1) & ((z >> 10) & 1))
                            ^ (((z >> (s * 3 + 2)) & 1) & ((z >> 11) & 1))
                        )
                        cnf.add_xor_chain(ot, target_val=tgt)
                with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as tf:
                    cp = tf.name
                    tf.write(f"p cnf {cnf.nvars} {len(cnf.clauses)}\n")
                    for cl in cnf.clauses:
                        tf.write(" ".join(str(x) for x in cl) + " 0\n")
                try:
                    proc = subprocess.run([cadical, "-q", cp], capture_output=True, text=True, timeout=timeout)
                finally:
                    os.remove(cp)
                if proc.returncode == 20:
                    return "UNSAT"
                vals = {}
                for line in proc.stdout.splitlines():
                    if line.startswith("v "):
                        for tok in line.split()[1:]:
                            lit = int(tok)
                            if lit != 0:
                                vals[abs(lit)] = 1 if lit > 0 else 0
                gspec = [(0, u, 0, 0, v, 0) for u, v in frozen]
                for r in range(n_free):
                    gspec.append((
                        vals.get(Lc[r], 0),
                        sum(vals.get(Li[r][b], 0) << b for b in range(12)),
                        sum(vals.get(Lg[r][j], 0) << j for j in range(3 + F + r)),
                        vals.get(Rc[r], 0),
                        sum(vals.get(Ri[r][b], 0) << b for b in range(12)),
                        sum(vals.get(Rg[r][j], 0) << j for j in range(3 + F + r)),
                    ))
                ospec = [
                    (
                        vals.get(Oc[s], 0),
                        sum(vals.get(Oi[s][b], 0) << b for b in range(12)),
                        sum(vals.get(Og[s][j], 0) << j for j in range(3 + K)),
                    )
                    for s in range(3)
                ]
                nf, cexs = verify_col12_py(gspec, ospec)
                if nf == 0:
                    return "SAT_EXACT"
                for cx in cexs:
                    if cx not in samples:
                        samples.append(cx)
            return "MAX_ROUNDS"

        p01 = ((1 << 1) | (1 << 9), (1 << 3) | (1 << 10))
        p02 = ((1 << 2) | (1 << 9), (1 << 6) | (1 << 11))
        p12 = ((1 << 5) | (1 << 10), (1 << 7) | (1 << 11))
        d0 = ((1 << 0) | (1 << 3) | (1 << 6) | (1 << 10) | (1 << 11), 1 << 9)
        d1 = ((1 << 4) | (1 << 1) | (1 << 7) | (1 << 9) | (1 << 11), 1 << 10)

        # Positive control: 5 frozen + 1 free arbitrary-depth gate (= 6 total) MUST synthesize exact circuit
        self.assertEqual(run_cegis([p01, p02, p12, d0, d1], 1, init_samples=24, timeout=15), "SAT_EXACT")
        # Negative control 1: 4 frozen + 1 free arbitrary-depth gate (= 5 total) MUST be UNSAT
        self.assertEqual(run_cegis([p01, p02, p12, d0], 1, init_samples=24, timeout=15), "UNSAT")
        # Negative control 2: 3 frozen pair + 2 free arbitrary-depth gates (= 5 total) MUST be UNSAT
        self.assertEqual(run_cegis([p01, p02, p12], 2, init_samples=24, timeout=15), "UNSAT")

    def test_lean_pure_kernel_hygiene_and_declarations(self):
        forbidden = [
            (r"\bsorry\b", "sorry"),
            (r"\badmit\b", "admit"),
            (r"\bnative_decide\b", "native_decide"),
            (r"\bofReduceBool\b", "ofReduceBool"),
            (r"^\s*(?:private\s+|protected\s+)?axiom\b", "axiom"),
            (r"@\[[^\]]*implemented_by", "implemented_by"),
            (r"@\[[^\]]*extern\b", "extern"),
            (r"\bunsafe\s+(?:def|theorem|partial|inductive)\b", "unsafe"),
            (r"^\s*set_option\b", "set_option"),
        ]
        expected_decls = {
            "ThreeByThreeUpper20.lean": [
                "anchored_winograd_n2p",
                "anchored_winograd_n_2r_p",
                "anchored_winograd_shared_batch",
                "three_two_three_upper_14",
                "four_two_four_upper_23",
                "three_four_three_upper_28",
                "five_two_five_upper_34",
                "zero_pregate_no_pure_AA_or_BB",
                "three_by_three_upper_21_zero_pregate",
            ],
            "FourByFourUpper45.lean": [
                "four_by_four_upper_46_anchored",
                "four_by_four_batch_upper_anchored",
                "blockStrassen42_residual",
                "strassen_pregate_error_upper_7",
                "strassenMask6_nondeg",
                "strassenMask11_nondeg",
                "strassenMask13_nondeg",
                "strassen_pregate_error_lower_6",
                "strassen_pregate_error_lower_on_mat4",
                "strassen_pregate_error_bounds",
                "strassen_hybrid_cost_ge_48",
            ],
        }
        build_sh = (EXP_DIR / "upper20_build.sh").read_text()
        for fname, decls in expected_decls.items():
            raw = (LEAN_DIR / fname).read_text()
            clean = strip_lean_comments(raw)
            for pat, label in forbidden:
                self.assertIsNone(
                    re.search(pat, clean, flags=re.MULTILINE),
                    f"Forbidden token {label!r} in {fname}",
                )
            for d in decls:
                self.assertRegex(clean, rf"\btheorem\s+{re.escape(d)}\b", f"Missing theorem {d} in {fname}")
                self.assertRegex(clean, rf"#print\s+axioms\s+{re.escape(d)}\b", f"Missing #print axioms {d} in {fname}")
                self.assertIn(d, build_sh, f"Missing {d} in upper20_build.sh")


if __name__ == "__main__":
    unittest.main()
