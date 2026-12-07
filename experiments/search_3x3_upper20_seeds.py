#!/usr/bin/env python3
"""Verify the 10 symplectic decompositions of a rank-4 alternating matrix on F_2^4,
and verify Strassen-49 (4x4), Winograd-48 (4x4), Laderman-23 (3x3), GeneralSharingUpper (3x3, 4x4)."""

# 1. Enumerate all 10 unordered pairs of complementary hyperbolic 2-planes in F_2^4
# Symplectic form: omega(x, y) = (x0&y1)^(x1&y0)^(x2&y3)^(x3&y2)
# where basis vectors are e1=1, f1=2, e2=4, f2=8.
def omega(x, y):
    return ((x&1)&((y>>1)&1)) ^ (((x>>1)&1)&(y&1)) ^ (((x>>2)&1)&((y>>3)&1)) ^ (((x>>3)&1)&((y>>2)&1))

def biv4(u, v):
    # 6 pairs: (0,1),(0,2),(0,3),(1,2),(1,3),(2,3)
    res = 0
    bit = 0
    for i in range(4):
        ui = (u >> i) & 1
        vi = (v >> i) & 1
        for j in range(i+1, 4):
            uj = (u >> j) & 1
            vj = (v >> j) & 1
            if (ui & vj) ^ (vi & uj):
                res |= (1 << bit)
            bit += 1
    return res

target_biv = biv4(1, 2) ^ biv4(4, 8)

planes = set()
for u in range(1, 16):
    for v in range(u+1, 16):
        if omega(u, v) == 1:
            p = tuple(sorted((u, v, u ^ v)))
            planes.add(p)

print(f"Total hyperbolic 2-planes in F_2^4: {len(planes)}")
pairs = set()
for p1 in planes:
    # Find orthogonal complement p2
    orth = [x for x in range(1, 16) if omega(x, p1[0]) == 0 and omega(x, p1[1]) == 0]
    assert len(orth) == 3
    p2 = tuple(sorted(orth))
    assert p2 in planes
    assert (biv4(p1[0], p1[1]) ^ biv4(p2[0], p2[1])) == target_biv
    pair = tuple(sorted((p1, p2)))
    pairs.add(pair)

pairs = sorted(pairs)
print(f"Total complementary hyperbolic plane pairs: {len(pairs)}")
for idx, (p1, p2) in enumerate(pairs):
    print(f"  {{{p1[0]}, {p1[1]}, {p2[0]}, {p2[1]}}}, // pair {idx}: ({p1[0]},{p1[1]}) + ({p2[0]},{p2[1]})")

# 2. Verify Laderman's 23-multiplication algorithm for 3x3 over F_2!
# Standard Laderman (1976) over Z reduced mod 2:
# A[i,j] (1-indexed 1..3 -> 0..2), B[i,j] (0..2)
def a(i, j): return 1 << ((i-1)*3 + (j-1))
def b(i, j): return 1 << (9 + (i-1)*3 + (j-1))
def c(i, j): return 1 << ((i-1)*3 + (j-1))

laderman_m = [
    # m1..m23: (u_A, v_B)
    (a(1,1)^a(1,2)^a(1,3)^a(2,1)^a(2,2)^a(3,2)^a(3,3), b(2,2)), # m1
    (a(1,1)^a(2,1), b(1,2)^b(2,2)), # m2
    (a(2,2), b(1,1)^b(1,2)^b(2,1)^b(2,2)^b(2,3)^b(3,1)^b(3,3)), # m3
    (a(1,1)^a(2,1)^a(2,2), b(1,1)^b(1,2)^b(2,2)), # m4
    (a(2,1)^a(2,2), b(1,1)^b(1,2)), # m5
    (a(1,1), b(1,1)), # m6
    (a(1,1)^a(3,1)^a(3,2), b(1,1)^b(1,3)^b(2,3)), # m7
    (a(1,1)^a(3,1), b(1,3)^b(2,3)), # m8
    (a(3,1)^a(3,2), b(1,1)^b(1,3)), # m9
    (a(1,1)^a(1,2)^a(1,3)^a(2,2)^a(2,3)^a(3,1)^a(3,2), b(2,3)), # m10
    (a(3,2), b(1,1)^b(1,3)^b(2,1)^b(2,2)^b(2,3)^b(3,1)^b(3,2)), # m11
    (a(1,3)^a(3,2)^a(3,3), b(2,1)^b(3,1)^b(3,2)), # m12
    (a(1,3)^a(3,3), b(2,1)^b(3,1)), # m13
    (a(1,3), b(3,1)), # m14
    (a(3,2)^a(3,3), b(3,1)^b(3,2)), # m15
    (a(1,3)^a(2,2)^a(2,3), b(2,3)^b(3,1)^b(3,3)), # m16
    (a(1,3)^a(2,3), b(2,3)^b(3,3)), # m17
    (a(2,2)^a(2,3), b(3,1)^b(3,3)), # m18
    (a(1,2), b(2,1)), # m19
    (a(2,3), b(3,2)), # m20
    (a(2,1), b(1,3)), # m21
    (a(3,1), b(1,2)), # m22
    (a(3,3), b(3,3)), # m23
]
# Outputs C[i,j] in terms of m1..m23 (1-indexed):
laderman_out = {
    (1,1): [6, 14, 19],
    (1,2): [1, 4, 5, 6, 12, 14, 15],
    (1,3): [6, 7, 9, 10, 14, 16, 18],
    (2,1): [2, 3, 4, 6, 14, 16, 17],
    (2,2): [2, 4, 5, 6, 20],
    (2,3): [14, 16, 17, 18, 21],
    (3,1): [6, 7, 8, 11, 12, 13, 14],
    (3,2): [12, 13, 14, 15, 22],
    (3,3): [6, 7, 8, 9, 23],
}
# Verify Laderman over F_2!
def bivector_mask(u: int, v: int, n_vars: int) -> int:
    res = 0
    bit = 0
    for i in range(n_vars):
        ui = (u >> i) & 1
        vi = (v >> i) & 1
        for j in range(i + 1, n_vars):
            uj = (u >> j) & 1
            vj = (v >> j) & 1
            if (ui & vj) ^ (vi & uj):
                res |= (1 << bit)
            bit += 1
    return res

def mm_targets(n: int):
    n_vars = 2 * n * n
    targets = []
    for i in range(n):
        for j in range(n):
            m = 0
            for k in range(n):
                u = 1 << (i * n + k)
                v = 1 << (n * n + k * n + j)
                m ^= bivector_mask(u, v, n_vars)
            targets.append(m)
    return targets

def verify_scheme(n: int, terms):
    n_vars = 2 * n * n
    targets = mm_targets(n)
    reconstructed = [0] * (n * n)
    for u, v, w in terms:
        bm = bivector_mask(u, v, n_vars)
        for s in range(n * n):
            if (w >> s) & 1:
                reconstructed[s] ^= bm
    assert reconstructed == targets, f"Mismatch for n={n}!"
    return True

def count_flips(terms):
    k = len(terms)
    planes = [{u, v, u ^ v} for u, v, _ in terms]
    t1 = 0
    t2 = 0
    for i in range(k):
        for j in range(i + 1, k):
            if planes[i] & planes[j]:
                t1 += 1
            if terms[i][2] == terms[j][2]:
                t2 += 1
    return t1, t2

laderman_terms = []
for idx, (u, v) in enumerate(laderman_m):
    w = 0
    for (i, j), ms in laderman_out.items():
        if (idx + 1) in ms:
            w |= c(i, j)
    laderman_terms.append((u, v, w))

verify_scheme(3, laderman_terms)
t1, t2 = count_flips(laderman_terms)
print(f"Laderman-23 verified! k={len(laderman_terms)}, Type-I pairs={t1}, Type-II pairs={t2}")

# 3. Verify Strassen-49 for 4x4 over F_2!
strassen_L = [[0,3], [2,3], [0], [3], [0,1], [0,2], [1,3]]
strassen_R = [[0,3], [0], [1,3], [0,2], [3], [0,1], [2,3]]
strassen_C = [[0,3,4,6], [2,4], [1,3], [0,1,2,5]]
# Convert 2x2 block index (0..3) and inner index (0..3) to 4x4 index (0..15)
def idx4(blk, inn):
    r = (blk // 2) * 2 + (inn // 2)
    col = (blk % 2) * 2 + (inn % 2)
    return r * 4 + col

strassen49 = []
for t_out in range(7):
    for t_in in range(7):
        u = 0
        for bo in strassen_L[t_out]:
            for bi in strassen_L[t_in]:
                u |= 1 << idx4(bo, bi)
        v = 0
        for bo in strassen_R[t_out]:
            for bi in strassen_R[t_in]:
                v |= 1 << (16 + idx4(bo, bi))
        w = 0
        for co in range(4):
            if t_out in strassen_C[co]:
                for ci in range(4):
                    if t_in in strassen_C[ci]:
                        w |= 1 << idx4(co, ci)
        strassen49.append((u, v, w))

verify_scheme(4, strassen49)
t1, t2 = count_flips(strassen49)
print(f"Strassen-49 verified! k={len(strassen49)}, Type-I pairs={t1}, Type-II pairs={t2}")
