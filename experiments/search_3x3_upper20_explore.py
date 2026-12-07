#!/usr/bin/env python3
"""Check exact structure and MC of the 4x4 Strassen pregate-error tensor E,
and test Winograd/hybrid block schemes for 4x4 and 3x3."""

import itertools

def gf2_rank(vecs):
    basis = []
    for v in vecs:
        x = v
        for b in basis:
            if x ^ b < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)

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

def alt_rank(mask, n_vars):
    rows = [0] * n_vars
    bit = 0
    for i in range(n_vars):
        for j in range(i + 1, n_vars):
            if (mask >> bit) & 1:
                rows[i] |= (1 << j)
                rows[j] |= (1 << i)
            bit += 1
    return gf2_rank(rows)

# Strassen 7 products
strassen_L = [[0,3], [2,3], [0], [3], [0,1], [0,2], [1,3]]
strassen_R = [[0,3], [0], [1,3], [0,2], [3], [0,1], [2,3]]
strassen_C = [[0,3,4,6], [2,4], [1,3], [0,1,2,5]]

# Build the 4 symmetric 4x4 matrices M_0, M_1, M_2, M_3 for E11, E12, E21, E22
# where E_s = u^T M_s v (8 variables: u0..u3, v0..v3)
Ms = []
for s, idxs in enumerate(strassen_C):
    M = [[0]*4 for _ in range(4)]
    for t in idxs:
        for i in strassen_L[t]:
            for j in strassen_L[t]:
                M[i][j] ^= 1
    Ms.append(M)
    print(f"M_{s} (C_{s//2+1}{s%2+1}):")
    for row in M:
        print(" ", row)

# Check bilinear rank (symmetric or general) and unrestricted MC of (E0, E1, E2, E3)!
# Wait: E_s = sum_{i,j} M_s[i][j] u_i v_j.
# Notice M_s is symmetric!
# What are the ranks of ALL 15 nonzero linear combinations of M_0..M_3?
print("\nRanks of all 15 nonzero combinations of M_0..M_3:")
rank_counts = {}
for c in range(1, 16):
    M = [[0]*4 for _ in range(4)]
    for s in range(4):
        if (c >> s) & 1:
            for i in range(4):
                for j in range(4):
                    M[i][j] ^= Ms[s][i][j]
    rows = [sum(M[i][j] << j for j in range(4)) for i in range(4)]
    r = gf2_rank(rows)
    rank_counts[r] = rank_counts.get(r, 0) + 1
    # Also check symmetric alternating part (u_i v_j + u_j v_i) vs diagonal (u_i v_i)
print("Rank distribution of M_s combinations:", sorted(rank_counts.items()))

# WAIT A SECOND! Look at the rank-4 (invertible) matrices in span(M_0..M_3)!
# Let's check what happens if we test whether 4, 5, or 6 rank-2 bivectors on 8 vars span (E0, E1, E2, E3)!
# Wait: E0..E3 on 8 vars (u0..u3, v0..v3) is a 4D subspace of Alt_8(F_2)!
# First check if E0..E3 is equivalent to 2x2 MM or has smaller MC!
Es = []
for M in Ms:
    m = 0
    for i in range(4):
        for j in range(4):
            if M[i][j]:
                m ^= bivector_mask(1 << i, 1 << (4 + j), 8)
    Es.append(m)

print("\nHalf-polar-ranks of all 15 nonzero combinations of E0..E3:")
hr_counts = {}
for c in range(1, 16):
    x = 0
    for s in range(4):
        if (c >> s) & 1:
            x ^= Es[s]
    hr = alt_rank(x, 8) // 2
    hr_counts[hr] = hr_counts.get(hr, 0) + 1
print("Half-polar-rank distribution:", sorted(hr_counts.items()))

# WAIT: Notice in M_s, M_s is SYMMETRIC!
# Does M_s have a basis of 5 or 6 rank-1 matrices (bilinear rank <= 6)?!
# Wait: for 4x4 matrices, rank-1 symmetric matrices are v v^T (15 of them!).
# Let's check if span(M0..M3) is contained in the span of <= 6 rank-1 matrices (symmetric or non-symmetric)!
# Even better: check if ANY 5 or 6 rank-1 matrices span M0..M3!
# Let's print the 4x4 matrices in a cleaner basis (change basis of u and v!)
# Wait: M_1 has support on {0,1}, M_2 has support on {2,3}!
# Let's find the exact bilinear rank of (M0, M1, M2, M3) over F_2!
# Wait: M0 = P1+P4+P5+P7, M1 = P3+P5, M2 = P2+P4, M3 = P1+P2+P3+P6.
# Notice M0 + M1 + M2 + M3 = P6 + P7!
# WAIT A SECOND!!
# CHECK M0 + M1 + M2 + M3!!
Msum = [[Ms[0][i][j]^Ms[1][i][j]^Ms[2][i][j]^Ms[3][i][j] for j in range(4)] for i in range(4)]
print("\nM0+M1+M2+M3 = P6 + P7:")
for row in Msum:
    print(" ", row)
print("Rank of M0+M1+M2+M3:", gf2_rank([sum(Msum[i][j]<<j for j in range(4)) for i in range(4)]))

# WAIT A SECOND!!
# P1, P2, P3, P4, P5, P6, P7:
# Look at the 7 rank-1 matrices P1..P7:
# P3 = e0 e0^T, P4 = e3 e3^T, P5 = (e0+e1)(e0+e1)^T, P2 = (e2+e3)(e2+e3)^T,
# P1 = (e0+e3)(e0+e3)^T, P6 = (e0+e2)(e0+e2)^T, P7 = (e1+e3)(e1+e3)^T.
# Are we sure 5 or 6 rank-1 matrices can't span (M0, M1, M2, M3)?!
# Let's check with a tiny exact search / linear algebra!
# Actually, let's check ALL 15 symmetric rank-1 matrices v v^T!
sym_r1 = []
for v in range(1, 16):
    mask = 0
    for i in range(4):
        if (v >> i) & 1:
            for j in range(4):
                if (v >> j) & 1:
                    mask |= 1 << (4*i + j)
    sym_r1.append((v, mask))

target_masks = [sum(M[i][j] << (4*i+j) for i in range(4) for j in range(4)) for M in Ms]
# Find minimum number of symmetric rank-1 matrices spanning target_masks!
for k in range(4, 8):
    found = None
    for comb in itertools.combinations(range(15), k):
        # Check if all 4 target_masks are in span of comb
        vecs = [sym_r1[idx][1] for idx in comb]
        if gf2_rank(vecs + target_masks) == gf2_rank(vecs):
            found = [sym_r1[idx][0] for idx in comb]
            break
    print(f"Symmetric rank-1 span of (M0..M3) with k={k}: {found}")
    if found:
        break

# ALSO check: what about GENERAL (non-symmetric) rank-1 matrices a b^T spanning M0..M3?!
# Wait: for M_s = u^T M_s v, a general rank-1 matrix a b^T is a SINGLE AND gate (a·u)(b·v)!
# And EVEN BETTER: an UNRESTRICTED gate on 8 vars (u0..u3, v0..v3) can mix u and v!
# Let's check if 5 gates (rank-1 a b^T OR unrestricted bivectors) can span E0..E3!
print("\n--- Checking if 4x4 Strassen with ANY choice of S in GL_2 per product reduces pregate cost ---")
# Wait: for 4x4 Strassen + symmetric-pair, we had 42 column gates + MC(E0..E3).
# If MC(E0..E3) <= 3 -> impossible because dim(E) = 4!
# Wait: CAN dim(E) EVER BE < 4 if we use different GL_2 conjugations or Winograd?!
# Wait: if each M_t has error P_t * J_t where J_t in {J, E01, E10}, then the error on C_ij is a 2x2 matrix!
# For 4x4, Winograd (4 mixed gates per M_t = 28 mixed gates) + 4 copies of MC(E):
# WAIT A SECOND!!
# IF MC(E0..E3) = 4 -> 28 + 4*4 = 44!!
# IF MC(E0..E3) = 5 -> 28 + 4*5 = 48!
# WHAT IF MC(E0..E3) = 4?!
# Wait: we just saw E0..E3 has half-polar-rank 4 on some combinations!!
# A single form of half-polar-rank 4 needs AT LEAST 4 gates, and if there are 4 forms,
# can 4 gates span 4 forms where one combination has half-polar-rank 4?!
# YES!! If the 4 gates are g1, g2, g3, g4 (disjoint!), then g1+g2+g3+g4 has half-polar-rank 4!
# WAIT A SECOND!!
# IF 4 GATES SPAN (E0, E1, E2, E3), THEN EVERY BASIS ELEMENT OF span(E0..E3) HAS TO BE A SUM OF SOME SUBSET OF THOSE 4 RANK-2 BIVECTORS!
# Which means there MUST BE 4 RANK-2 BIVECTORS IN span(E0..E3)!!
# Check our half-polar-rank distribution above!
# If hr_counts has NO entry for hr=1, then NO nonzero combination of E0..E3 has rank 2 -> MC(E0..E3) >= 5!
# Let's check what hr_counts prints!
