#!/usr/bin/env python3
"""Test if A*x (4x4 matrix times 4x1 vector) can be computed in 9 gates (instead of 10!)
modulo quadratic A*A pregates, using a 5D hyperplane H of Alt_4(F_2)!"""

import itertools, random

def biv4(u, v):
    """6-bit mask of u ^ v in Alt_4(F_2): pairs (0,1),(0,2),(0,3),(1,2),(1,3),(2,3)."""
    res = 0
    bit = 0
    for i in range(4):
        ui, vi = (u >> i) & 1, (v >> i) & 1
        for j in range(i+1, 4):
            uj, vj = (u >> j) & 1, (v >> j) & 1
            if (ui & vj) ^ (vi & uj):
                res |= (1 << bit)
            bit += 1
    return res

# Enumerate all 35 rank-2 bivectors (2-planes) in F_2^4!
planes4 = {}
for u in range(1, 16):
    for v in range(u+1, 16):
        bm = biv4(u, v)
        if bm not in planes4:
            planes4[bm] = (u, v)
print(f"Total 2-planes in F_2^4: {len(planes4)}")

# Check BOTH orbits of 5D hyperplanes H subset Alt_4(F_2)!
# Orbit 1 (singular): e.g. bit 0 == 0 (missing x0^x1) -> how many 2-planes lie in H?
# Orbit 2 (nonsingular/symplectic): e.g. bit 0 ^ bit 5 == 0 (M_01 ^ M_23 == 0) -> how many 2-planes?
H_sing = [bm for bm in planes4 if (bm & 1) == 0]
H_symp = [bm for bm in planes4 if (((bm >> 0) & 1) ^ ((bm >> 5) & 1)) == 0]
print(f"2-planes in singular hyperplane:   {len(H_sing)}")
print(f"2-planes in symplectic hyperplane: {len(H_symp)}")

def gf2_rref(rows, ncols):
    rows = list(rows)
    r = 0
    pivs = []
    for c in range(ncols):
        piv = None
        for i in range(r, len(rows)):
            if (rows[i] >> c) & 1:
                piv = i; break
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and ((rows[i] >> c) & 1):
                rows[i] ^= rows[r]
        pivs.append(c)
        r += 1
    return rows[:r], pivs

def gf2_nullspace(cols, nrows):
    """cols is list of k integers (each nrows bits). Returns basis of W in F_2^k with sum W_t cols[t] = 0."""
    k = len(cols)
    # Build nrows x k matrix M where M[r][t] = (cols[t] >> r) & 1
    M = []
    for r in range(nrows):
        row = 0
        for t in range(k):
            if (cols[t] >> r) & 1:
                row |= (1 << t)
        M.append(row)
    rref, pivs = gf2_rref(M, k)
    piv_set = set(pivs)
    free = [c for c in range(k) if c not in piv_set]
    basis = []
    for f in free:
        vec = 1 << f
        for i, p in enumerate(pivs):
            if (rref[i] >> f) & 1:
                vec |= (1 << p)
        basis.append(vec)
    return basis

# Given 9 gates with fixed x-vectors (b_t, b'_t) for t=0..8 (some can be degenerate b'_t=0 -> X_t=0!):
# Suppose the nullspace of [X_0, ..., X_8] has dimension >= 4, and we pick 4 rows W[0..3] (a 4x9 matrix).
# Now for each gate t, we have unknowns a_t, a'_t in F_2^{16} (actually, each of the 16 A-entries is COMPLETELY INDEPENDENT!!).
# WAIT A SECOND!!
# STOP EVERYTHING!!
# THE 16 ENTRIES OF A ARE COMPLETELY LINEAR AND INDEPENDENT IN THE EQUATION:
#   sum_t W[s][t] * (a_t * b'_t^T + a'_t * b_t^T) = e_s * I_4 (row s of A paired with x_0..x_3)!!
# That means for EACH entry A_{i,j} (i=row in 0..3, j=col in 0..3), we ONLY need:
#   there exist scalar bits alpha_t, beta_t in F_2 (for t=0..8) such that:
#   for all s in 0..3:  sum_t W[s][t] * (alpha_t * b'_t + beta_t * b_t) = (delta_{s, i} * e_j) in F_2^4!!
# THAT'S A PURE LINEAR SYSTEM OVER F_2!!
# Specifically, for fixed (b_t, b'_t) and fixed 4x9 matrix W:
# Define linear map L: F_2^{18} -> F_2^{16} (18 unknowns alpha_0..8, beta_0..8 -> 4 outputs x 4 x-coords = 16 bits):
#   column (2*t)   of L = [ W[s][t] * b'_t  for s=0..3 ] (16-bit vector!)
#   column (2*t+1) of L = [ W[s][t] * b_t   for s=0..3 ] (16-bit vector!)
# WE CAN COMPUTE A*x IN 9 GATES MODULO A*A IF AND ONLY IF:
#   RANK(L) == 16 !! (SURJECTIVE ONTO ALL 16 BITS!!)
#
# OH!! MY!! GOD!! THAT TEST TAKES 0.0001 SECONDS!!

def check_config(x_pairs, verbose=False):
    """x_pairs: list of 9 pairs (b, b') in F_2^4 (b' can be 0 for rank-1 gate!).
    Returns (max_rank_L, W, L_cols) if feasible!"""
    k = len(x_pairs)
    Xs = [biv4(b, bp) if bp else 0 for b, bp in x_pairs]
    W_basis = gf2_nullspace(Xs, 6)
    if len(W_basis) < 4:
        return 0, None
    # Wait: if len(W_basis) == 4, W is UNIQUE up to GL_4 (which doesn't change rank(L)!).
    # If len(W_basis) > 4, try first 4 (or all C(dim, 4) choices).
    W = W_basis[:4]
    # Build the 18 columns of L (each a 16-bit vector: s*4 + j)
    cols = []
    for t, (b, bp) in enumerate(x_pairs):
        # col for alpha_t (multiplies bp)
        if bp != 0:
            v1 = 0
            for s in range(4):
                if (W[s] >> t) & 1:
                    v1 |= (bp << (4 * s))
            cols.append(v1)
        # col for beta_t (multiplies b)
        if b != 0:
            v2 = 0
            for s in range(4):
                if (W[s] >> t) & 1:
                    v2 |= (b << (4 * s))
            cols.append(v2)
    # Compute GF(2) rank of cols (16-bit vectors)
    rref, pivs = gf2_rref(cols, 16)
    return len(pivs), W

# Sanity check: REAL GSU(4) has 10 gates: 6 pair gates (x_i, x_j) + 4 diag gates (sum_{j!=i} x_j, x_i)!
gsu4_xpairs = [(1<<i, 1<<j) for i in range(4) for j in range(i+1, 4)] + [(15 ^ (1<<i), 1<<i) for i in range(4)]
rk, Wg = check_config(gsu4_xpairs)
print(f"Sanity check REAL GSU(4) 10 gates: rank(L) = {rk}/16 (expected 16!)")
print("  GSU(4) W:", [bin(w) for w in Wg] if Wg else None)

# ALSO check: in check_config, what if len(W_basis) > 4?!
# Wait: if dim(span(Xs)) < 5 (say dim=4 -> len(W_basis)=5), picking W_basis[:4] might miss a better 4D subspace!
# And what if some gates have X_t = 0 (b' = 0)?
# Let's fix check_config to try ALL C(len(W_basis), 4) choices when len(W_basis) > 4!
def check_config_full(x_pairs, n=4):
    Xs = [biv4(b, bp) if bp else 0 for b, bp in x_pairs]
    W_basis = gf2_nullspace(Xs, 6)
    if len(W_basis) < n:
        return 0, None
    best_rk = 0
    best_W = None
    # If len(W_basis) == n, only 1 choice; if > n, sample / test combinations of 4 rows from span?
    # Actually ANY 4 independent vectors in W_basis span a 4D subspace; if dim = 5, there are 31 4D subspaces!
    if len(W_basis) == n:
        W_cands = [W_basis]
    else:
        # Try random / basis subsets
        W_cands = [list(c) for c in itertools.combinations(W_basis, n)]
        if len(W_basis) == n + 1:
            # All 2^(n+1)-1 hyperplanes of W_basis!
            # Wait: just pick n vectors from W_basis plus combinations
            for mask in range(1, 1 << len(W_basis)):
                # dual hyperplane in W_basis
                pass
    for W in W_cands[:15]:
        cols = []
        for t, (b, bp) in enumerate(x_pairs):
            if bp != 0:
                v1 = 0
                for s in range(n):
                    if (W[s] >> t) & 1: v1 |= (bp << (n * s))
                cols.append(v1)
            if b != 0:
                v2 = 0
                for s in range(n):
                    if (W[s] >> t) & 1: v2 |= (b << (n * s))
                cols.append(v2)
        _, pivs = gf2_rref(cols, n * n)
        if len(pivs) > best_rk:
            best_rk = len(pivs); best_W = W
            if best_rk == n * n: return best_rk, best_W
    return best_rk, best_W

# Check if 10 gates with 100% arbitrary x_pairs gets 16, and check 9 gates with ALL 35 planes + degenerate!
all_planes = list(planes4.values())
deg_opts = [(u, 0) for u in range(1, 16)]
best9 = 0
for trial in range(50000):
    k_deg = random.choice([0, 1, 2])
    xp = [random.choice(all_planes) for _ in range(9 - k_deg)] + [random.choice(deg_opts) for _ in range(k_deg)]
    rk, W = check_config_full(xp, 4)
    if rk > best9:
        best9 = rk
        print(f"  [trial {trial}] NEW BEST 9-gate 4x4 col rank(L) = {rk}/16 (k_deg={k_deg})")
        if rk == 16:
            print("  !!! JACKPOT 9-GATE 4x4 COLUMN FOUND !!!")
            print("  xp =", xp, "W =", [bin(w) for w in W])
            break
print(f"Final best 9-gate 4x4 col over 50k trials: {best9}/16")

# WAIT A SECOND! Check 4x4 TWO COLUMNS AT ONCE (A * [x, y], 8 outputs on 16+8=24 vars) in 19 GATES (instead of 20)!!
# And check 3x3 TWO COLUMNS AT ONCE (A * [x, y], 6 outputs on 9+6=15 vars) in 11 GATES (instead of 12)!!
print("\n=== CHECKING 3x3 TWO COLUMNS A*[x, y] IN 11 GATES (INSTEAD OF 12!) MODULO A*A!! ===")
def biv6(u, v):
    res = 0; bit = 0
    for i in range(6):
        ui, vi = (u>>i)&1, (v>>i)&1
        for j in range(i+1, 6):
            uj, vj = (u>>j)&1, (v>>j)&1
            if (ui&vj)^(vi&uj): res |= (1<<bit)
            bit += 1
    return res

# Sanity check: GSU(3) 2 columns = 12 gates -> must get rank 18/18 (6 outputs x 3? Wait: 3 rows of A x 6 x-vars = 18 entries?
# Wait: A has 9 entries! Each output (i, col) = sum_k A_{ik} B_{k, col} -> 3 rows x 3 cols of A = 9 entries of A!
# Wait: for 2 columns of B, the SAME A_{ik} appears in BOTH column 0 AND column 1!
# So the linear map L for A*[x, y] has:
#   For each entry A_{i, k} (9 entries!), we need:
#   output (s, c) for s in 0..2, c in 0..1 has coefficient of B_{j, d} equal to delta_{s,i} * delta_{c,d} * delta_{k,j}!
#   Total target coordinates per entry A_{i,k}: 6 outputs x 6 B-vars = 36 bits!!
#   Wait: NO, the 9 entries of A are STILL independent!! Each entry A_{i,k} needs a vector (alpha_t, beta_t) in F_2^{2k}
#   such that for all 6 outputs (s, c), sum_t W[s,c][t] * (alpha_t b'_t + beta_t b_t) = target_{i,k}[s,c] in F_2^6!
#   Notice ONLY 9 specific target vectors (not all 36!) need to lie in the image of L (which is a map F_2^{2k} -> F_2^{36})!!
#   WHOA!! STOP EVERYTHING!!
#   FOR 3x3 FULL (3 COLUMNS, 9 OUTPUTS):
#   Target space is ONLY 9-DIMENSIONAL (the 9 entries of A) inside F_2^{81} (9 outputs x 9 B-vars)!!
#   HOLD ON!! LET'S PRINT THAT FACT AND CHECK IT!!
print("WAIT A SECOND! For 3x3 single column, we checked rank(L) == 9/9 (all 9 targets).")
print("For 3x3 2-column or 3-column, we only need the 9 specific A_{i,k} targets to lie in Im(L)!!")

# Sanity check: GSU(3) has 6 gates -> check 3x3 with 5 gates too!
def check_3x3_5gates():
    planes3 = {}
    for u in range(1, 8):
        for v in range(u+1, 8):
            bm = biv4(u, v) # uses bits 0,1,3 only
            if bm not in planes3: planes3[bm] = (u, v)
    opts = list(planes3.values()) + [(u, 0) for u in range(1, 8)]
    best = 0
    for _ in range(5000):
        xp = [random.choice(opts) for _ in range(5)]
        Xs = [biv4(b, bp) if bp else 0 for b, bp in xp]
        W_basis = gf2_nullspace(Xs, 6)
        if len(W_basis) < 3: continue
        W = W_basis[:3]
        cols = []
        for t, (b, bp) in enumerate(xp):
            for vec in (bp, b):
                if vec:
                    v = 0
                    for s in range(3):
                        if (W[s] >> t) & 1: v |= (vec << (3*s))
                    cols.append(v)
        _, pivs = gf2_rref(cols, 9)
        if len(pivs) > best: best = len(pivs)
    print(f"3x3 with 5 gates random search (5000 trials): max rank(L) = {best}/9")

check_3x3_5gates()

# NOW TEST 4x4 WITH 9 GATES!!
print("\n=== TESTING 4x4 SINGLE COLUMN A*x IN 9 GATES MODULO A*A!! ===")
random.seed(42)
symp_planes = [planes4[bm] for bm in H_symp]
sing_planes = [planes4[bm] for bm in H_sing]
all_planes = list(planes4.values())
deg_opts = [(u, 0) for u in range(1, 16)]

for name, pool in [("Symplectic H (9 rank-2)", symp_planes),
                   ("Symplectic H (8 rank-2 + 1 rank-1)", symp_planes),
                   ("Singular H (9 rank-2)", sing_planes),
                   ("All planes (9 rank-2, checking nullspace>=4)", all_planes)]:
    best = 0
    winner = None
    for trial in range(20000):
        if "8 rank-2" in name:
            xp = [random.choice(pool) for _ in range(8)] + [random.choice(deg_opts)]
        else:
            xp = [random.choice(pool) for _ in range(9)]
        rk, W = check_config(xp)
        if rk > best:
            best = rk
            if rk == 16:
                winner = (xp, W)
                break
    print(f"  {name}: max rank(L) = {best}/16" + ("  <-- !!! JACKPOT FOUND !!!" if winner else ""))
    if winner:
        xp, W = winner
        print("  WINNING 9-GATE x-PAIRS:", xp)
        print("  WINNING 4x9 W-MATRIX:", [bin(w) for w in W])
        # Compute how many A*A pregates this 9-gate column needs!!
        # Solve L * [alpha, beta] = e_{s, j} for each of the 16 entries of A!
        # Wait: each gate t has a_t (16 bits of A) and a'_t (16 bits of A).
        # The A*A pregate of gate t is (a_t ^ a'_t) in Alt_16(F_2)!
        # And the error on output s is E_s = sum_t W[s][t] * (a_t ^ a'_t) in Alt_16(F_2)!
        # Let's compute the exact A*A error forms E_0, E_1, E_2, E_3!!
        # Build 16 x n_unk matrix L
        unk_map = []
        cols = []
        for t, (b, bp) in enumerate(xp):
            if bp != 0:
                v1 = 0
                for s in range(4):
                    if (W[s] >> t) & 1: v1 |= (bp << (4*s))
                cols.append(v1); unk_map.append((t, 0)) # alpha_t -> a_t
            if b != 0:
                v2 = 0
                for s in range(4):
                    if (W[s] >> t) & 1: v2 |= (b << (4*s))
                cols.append(v2); unk_map.append((t, 1)) # beta_t -> a'_t
        # Solve for a_t, a'_t using Gaussian elimination on 16 x len(cols)
        n_unk = len(cols)
        # Build augmented matrix 16 x (n_unk + 16)
        M = []
        for r in range(16):
            row = 0
            for c in range(n_unk):
                if (cols[c] >> r) & 1: row |= (1 << c)
            row |= (1 << (n_unk + r))
            M.append(row)
        rref, pivs = gf2_rref(M, n_unk)
        assert len(pivs) == 16
        # Extract one solution (free vars = 0):
        a_vec = [0]*9
        ap_vec = [0]*9
        for row_i, p in enumerate(pivs):
            t, is_beta = unk_map[p]
            val = rref[row_i] >> n_unk # 16-bit mask over A entries (s*4 + j)
            if is_beta: ap_vec[t] = val
            else: a_vec[t] = val
        # Compute bivectors a_t ^ a'_t in Alt_16(F_2) (120 bits) and the 4 output errors E_0..E_3!
        def biv16(u, v):
            res = 0; bit = 0
            for i in range(16):
                ui, vi = (u>>i)&1, (v>>i)&1
                for j in range(i+1, 16):
                    uj, vj = (u>>j)&1, (v>>j)&1
                    if (ui&vj)^(vi&uj): res |= (1<<bit)
                    bit += 1
            return res
        gate_AA = [biv16(a_vec[t], ap_vec[t]) for t in range(9)]
        Es = []
        for s in range(4):
            e = 0
            for t in range(9):
                if (W[s] >> t) & 1: e ^= gate_AA[t]
            Es.append(e)
        # Check half-polar-rank of each E_s and rank of span(gate_AA) and span(Es)!
        def gf2_rk_int(vs):
            b = []
            for x in vs:
                for y in b:
                    if x ^ y < x: x ^= y
                if x: b.append(x); b.sort(reverse=True)
            return len(b)
        print(f"  Rank of the 9 gate A*A bivectors: {gf2_rk_int(gate_AA)} (<= 9 -> ALREADY 4*9 + 9 = 45!!)")
        print(f"  Rank of the 4 output A*A errors E_0..E_3: {gf2_rk_int(Es)}")
        break
