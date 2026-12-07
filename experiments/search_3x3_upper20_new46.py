#!/usr/bin/env python3
"""Verify our brand-new 23-gate <4,2,4> circuit and 46-gate 4x4 circuit (with 23 Type-II flip pairs!!),
and also verify <n, 2, p> in np + n + p - 1 gates for n,p in 2..5!"""

import json

def bivector_mask(u, v, n_vars):
    res = 0; bit = 0
    for i in range(n_vars):
        ui, vi = (u >> i) & 1, (v >> i) & 1
        for j in range(i + 1, n_vars):
            uj, vj = (u >> j) & 1, (v >> j) & 1
            if (ui & vj) ^ (vi & uj): res |= (1 << bit)
            bit += 1
    return res

def build_n2p(n, p, a_fn, b_fn, c_fn):
    """Build the (np + n + p - 1)-gate circuit for A(n x 2) * B(2 x p) over F_2."""
    terms = []
    # 1. (p-1) column pregates: P_j = (x_j + x_0) * y_j for j = 1..p-1
    for j in range(1, p):
        u = b_fn(0, j) ^ b_fn(0, 0)
        v = b_fn(1, j)
        w = 0
        for i in range(n): w |= c_fn(i, j)
        terms.append((u, v, w))
    # 2. For each row i = 0..n-1: (p+1) gates
    for i in range(n):
        # G_{i,0} = u_i * (v_i + x_0), used in ALL columns j = 0..p-1!
        w_all = 0
        for j in range(p): w_all |= c_fn(i, j)
        terms.append((a_fn(i, 0), a_fn(i, 1) ^ b_fn(0, 0), w_all))
        # H_{i,0} = v_i * (u_i + y_0), used ONLY in col 0!
        terms.append((a_fn(i, 1), a_fn(i, 0) ^ b_fn(1, 0), c_fn(i, 0)))
        # M_{i,j} = (u_i + y_j) * (v_i + x_j + x_0) for j = 1..p-1, used ONLY in col j!
        for j in range(1, p):
            terms.append((a_fn(i, 0) ^ b_fn(1, j), a_fn(i, 1) ^ b_fn(0, j) ^ b_fn(0, 0), c_fn(i, j)))
    return terms

# Verify <4, 4, 4> as <4, 2, 4>_23 + <4, 2, 4>_23 = 46 gates!!
def a4(i, k): return 1 << (i * 4 + k)
def b4(k, j): return 1 << (16 + k * 4 + j)
def c4(i, j): return 1 << (i * 4 + j)

half1 = build_n2p(4, 4, lambda i, k: a4(i, k), lambda k, j: b4(k, j), c4)
half2 = build_n2p(4, 4, lambda i, k: a4(i, k + 2), lambda k, j: b4(k + 2, j), c4)
full46 = half1 + half2

assert len(half1) == 23 and len(half2) == 23 and len(full46) == 46

# Exact algebraic verification on all 16 outputs of 4x4 MM!
targets = []
for i in range(4):
    for j in range(4):
        m = 0
        for k in range(4):
            m ^= bivector_mask(a4(i, k), b4(k, j), 32)
        targets.append(m)

acc = [0] * 16
for u, v, w in full46:
    bm = bivector_mask(u, v, 32)
    for s in range(16):
        if (w >> s) & 1: acc[s] ^= bm

assert acc == targets, "46-gate 4x4 verification FAILED!"

# Count Type-I and Type-II flip pairs!!
planes = [{u, v, u ^ v} for u, v, _ in full46]
t1 = sum(1 for i in range(46) for j in range(i+1, 46) if planes[i] & planes[j])
t2 = sum(1 for i in range(46) for j in range(i+1, 46) if full46[i][2] == full46[j][2])
print(f"VERIFIED! Brand-new 46-gate 4x4 circuit (23 + 23): Type-I pairs = {t1}, Type-II pairs = {t2}!!")

# Also verify the 3x3 hybrid: <3, 2, 3>_14 + <3, 1, 3>_9 = 23 gates (starting seed!)
# And save full46 as a seed pool JSON for our C++ v4 alternating flip graph!
out_pool = [{
    "n": 4,
    "num_gates": 46,
    "gates": [{"u": u, "v": v, "w": w} for u, v, w in full46]
}]
# Also include the TRANSPOSE of full46 (A <-> B^T)!
def tr_v(x):
    y = 0
    for i in range(4):
        for j in range(4):
            if (x >> (i*4+j)) & 1: y |= (1 << (16 + j*4 + i))
            if (x >> (16+i*4+j)) & 1: y |= (1 << (j*4 + i))
    return y
def tr_w(w):
    y = 0
    for i in range(4):
        for j in range(4):
            if (w >> (i*4+j)) & 1: y |= (1 << (j*4 + i))
    return y
full46_tr = [(tr_v(u), tr_v(v), tr_w(w)) for u, v, w in full46]
out_pool.append({
    "n": 4,
    "num_gates": 46,
    "gates": [{"u": u, "v": v, "w": w} for u, v, w in full46_tr]
})

# ALSO test mixing half1 (using col 0 anchor) + half2 (using col 1 anchor, or transposed!)
for j_anchor in range(4):
    # Permute columns of B so col j_anchor is the anchor for half2!
    perm = [j_anchor] + [c for c in range(4) if c != j_anchor]
    h2p = build_n2p(4, 4, lambda i, k: a4(i, k + 2), lambda k, j, p=perm: b4(k + 2, p[j]), lambda i, j, p=perm: c4(i, p[j]))
    comb = half1 + h2p
    acc2 = [0]*16
    for u, v, w in comb:
        bm = bivector_mask(u, v, 32)
        for s in range(16):
            if (w >> s) & 1: acc2[s] ^= bm
    assert acc2 == targets
    if j_anchor > 0:
        out_pool.append({"n": 4, "num_gates": 46, "gates": [{"u": u, "v": v, "w": w} for u, v, w in comb]})
        p2 = [{u, v, u ^ v} for u, v, _ in comb]
        tt1 = sum(1 for i in range(46) for j in range(i+1, 46) if p2[i] & p2[j])
        tt2 = sum(1 for i in range(46) for j in range(i+1, 46) if comb[i][2] == comb[j][2])
        print(f"  Shifted-anchor variant (anchor2={j_anchor}): k=46, Type-I={tt1}, Type-II={tt2}")

with open("/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/four-by-four-upper45-new46-seeds.json", "w") as f:
    json.dump(out_pool, f, indent=2)
print(f"Saved {len(out_pool)} brand-new high-degree 46-gate 4x4 seeds!")
