#!/usr/bin/env python3
"""Fast CaDiCaL Depth-2 (Arbitrary Nonlinear Feedback) CEGIS for:
  1. Single-column 3x3 (A * b, 12 vars) given the 3 pregates (a01*a10, a02*a20, a12*a21):
     - Positive control: 3 frozen pair gates + 3 free gates (total 6) -> MUST SAT_EXACT!
     - Test: 5 arbitrary-depth nonlinear-feedback gates (total 5 -> would give 3 + 3*5 = 18 for 3x3!!)?
     - Test: 2 frozen pair gates + 3 free gates = 5 gates!
  2. Full 3x3 (18 vars): freeze 17 gates of GSU(3) or topo-2..5, allow nonlinear feedback from
     the 3 pregates + earlier free gates (compact XORs!), check 3 free gates (total 20)!
"""

import json, os, random, subprocess, sys, tempfile, time, glob

CADICAL = "/opt/homebrew/bin/cadical"

C_VERIFIER12_SRC = r"""
#include <stdint.h>
#include <stdio.h>
// Exhaustively verifies 12-variable single-column 3x3 (A*b) on all 2^12 = 4096 inputs!
// Vars 0..8: A[0..2][0..2], Vars 9..11: b[0..2].
// First 3 gates are fixed pregates: a01&a10, a02&a20, a12&a21 (indices 0,1,2).
// Then K circuit gates (indices 3..3+K-1).
int main() {
    int K;
    if (scanf("%d", &K) != 1) return 1;
    uint32_t lc[16], li[16], lg[16], rc[16], ri[16], rg[16];
    for (int t = 0; t < K; ++t) {
        if (scanf("%u %u %u %u %u %u", &lc[t], &li[t], &lg[t], &rc[t], &ri[t], &rg[t]) != 6) return 1;
    }
    uint32_t oc[3], oi[3], og[3];
    for (int s = 0; s < 3; ++s) {
        if (scanf("%u %u %u", &oc[s], &oi[s], &og[s]) != 3) return 1;
    }
    int fails = 0;
    int cex[16], ncex = 0;
    for (uint32_t z = 0; z < 4096; ++z) {
        uint32_t g[20];
        g[0] = ((z >> 1) & 1) & ((z >> 3) & 1); // a01 & a10
        g[1] = ((z >> 2) & 1) & ((z >> 6) & 1); // a02 & a20
        g[2] = ((z >> 5) & 1) & ((z >> 7) & 1); // a12 & a21
        for (int t = 0; t < K; ++t) {
            uint32_t L = lc[t] ^ (__builtin_popcount(li[t] & z) & 1);
            for (int j = 0; j < 3 + t; ++j) if ((lg[t] >> j) & 1) L ^= g[j];
            uint32_t R = rc[t] ^ (__builtin_popcount(ri[t] & z) & 1);
            for (int j = 0; j < 3 + t; ++j) if ((rg[t] >> j) & 1) R ^= g[j];
            g[3 + t] = L & R;
        }
        int bad = 0;
        for (int s = 0; s < 3; ++s) {
            uint32_t tgt = (((z>>(s*3+0))&1)&((z>>9)&1)) ^ (((z>>(s*3+1))&1)&((z>>10)&1)) ^ (((z>>(s*3+2))&1)&((z>>11)&1));
            uint32_t out = oc[s] ^ (__builtin_popcount(oi[s] & z) & 1);
            for (int j = 0; j < 3 + K; ++j) if ((og[s] >> j) & 1) out ^= g[j];
            if (out != tgt) bad = 1;
        }
        if (bad) {
            fails++;
            if (ncex < 16) cex[ncex++] = (int)z;
        }
    }
    printf("FAILS %d", fails);
    for (int i = 0; i < ncex; ++i) printf(" %d", cex[i]);
    printf("\n");
    return 0;
}
"""

VER12_BIN = "/tmp/verify_col12"

def ensure_ver12():
    if not os.path.exists(VER12_BIN):
        with open("/tmp/verify_col12.c", "w") as f: f.write(C_VERIFIER12_SRC)
        subprocess.run(["clang", "-O3", "/tmp/verify_col12.c", "-o", VER12_BIN], check=True)
        os.remove("/tmp/verify_col12.c")

class CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []
    def new_var(self):
        self.nvars += 1; return self.nvars
    def add(self, *lits):
        self.clauses.append(lits)
    def add_and(self, out, a, b):
        self.add(-out, a); self.add(-out, b); self.add(out, -a, -b)
    def add_xor2(self, out, a, b):
        self.add(-out, a, b); self.add(-out, -a, -b); self.add(out, -a, b); self.add(out, a, -b)
    def add_xor_chain(self, lits, target_val=None):
        if not lits:
            if target_val == 1: self.add()
            if target_val is not None: return None
            v = self.new_var(); self.add(-v); return v
        if len(lits) == 1:
            if target_val is not None:
                self.add(lits[0] if target_val == 1 else -lits[0]); return lits[0]
            return lits[0]
        cur = lits[0]
        for x in lits[1:-1]:
            nxt = self.new_var(); self.add_xor2(nxt, cur, x); cur = nxt
        last = lits[-1]
        if target_val is not None:
            if target_val == 0: self.add(-cur, last); self.add(cur, -last)
            else: self.add(cur, last); self.add(-cur, -last)
            return None
        out = self.new_var(); self.add_xor2(out, cur, last); return out

def verify_col12(gates_spec, out_specs):
    ensure_ver12()
    lines = [str(len(gates_spec))]
    for g in gates_spec: lines.append(" ".join(str(x) for x in g))
    for o in out_specs: lines.append(" ".join(str(x) for x in o))
    res = subprocess.run([VER12_BIN], input="\n".join(lines)+"\n", text=True, capture_output=True, check=True)
    parts = res.stdout.strip().split()
    return int(parts[1]), [int(x) for x in parts[2:]]

def solve_col12_cegis(frozen_col_gates, n_free, allow_feedback=True, timeout=20, init_samples=24, seed=1):
    """frozen_col_gates: list of (u, v) depth-1 gates on 12 vars (indices 3..3+F-1)."""
    F = len(frozen_col_gates)
    K = F + n_free
    rng = random.Random(seed)
    samples = [0]
    for i in range(3):
        for k in range(3):
            samples.append((1 << (i*3 + k)) | (1 << (9 + k)))
    while len(samples) < init_samples:
        z = rng.randrange(4096)
        if z not in samples: samples.append(z)

    for rnd in range(1, 25):
        cnf = CNF()
        Lc = [cnf.new_var() for _ in range(n_free)]
        Rc = [cnf.new_var() for _ in range(n_free)]
        Li = [[cnf.new_var() for _ in range(12)] for _ in range(n_free)]
        Ri = [[cnf.new_var() for _ in range(12)] for _ in range(n_free)]
        Lg = [[cnf.new_var() for _ in range(3 + F + r)] if allow_feedback else [] for r in range(n_free)]
        Rg = [[cnf.new_var() for _ in range(3 + F + r)] if allow_feedback else [] for r in range(n_free)]
        Oc = [cnf.new_var() for _ in range(3)]
        Oi = [[cnf.new_var() for _ in range(12)] for _ in range(3)]
        Og = [[cnf.new_var() for _ in range(3 + K)] for _ in range(3)]

        for z in samples:
            pvals = [
                ((z>>1)&1)&((z>>3)&1),
                ((z>>2)&1)&((z>>6)&1),
                ((z>>5)&1)&((z>>7)&1),
            ]
            for u, v in frozen_col_gates:
                pvals.append((((u & z).bit_count() & 1) & ((v & z).bit_count() & 1)))
            gvars = []
            for r in range(n_free):
                lt = [Lc[r]] + [Li[r][b] for b in range(12) if (z >> b) & 1]
                rt = [Rc[r]] + [Ri[r][b] for b in range(12) if (z >> b) & 1]
                if allow_feedback:
                    for j in range(3 + F):
                        if pvals[j]:
                            lt.append(Lg[r][j]); rt.append(Rg[r][j])
                    for j in range(r):
                        pv1 = cnf.new_var(); cnf.add_and(pv1, Lg[r][3+F+j], gvars[j]); lt.append(pv1)
                        pv2 = cnf.new_var(); cnf.add_and(pv2, Rg[r][3+F+j], gvars[j]); rt.append(pv2)
                lv = cnf.add_xor_chain(lt)
                rv = cnf.add_xor_chain(rt)
                gv = cnf.new_var(); cnf.add_and(gv, lv, rv)
                gvars.append(gv)
            for s in range(3):
                ot = [Oc[s]] + [Oi[s][b] for b in range(12) if (z >> b) & 1]
                for j in range(3 + F):
                    if pvals[j]: ot.append(Og[s][j])
                for r in range(n_free):
                    pv = cnf.new_var(); cnf.add_and(pv, Og[s][3+F+r], gvars[r]); ot.append(pv)
                tgt = (((z>>(s*3+0))&1)&((z>>9)&1)) ^ (((z>>(s*3+1))&1)&((z>>10)&1)) ^ (((z>>(s*3+2))&1)&((z>>11)&1))
                cnf.add_xor_chain(ot, target_val=tgt)

        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as tf:
            cp = tf.name
            tf.write(f"p cnf {cnf.nvars} {len(cnf.clauses)}\n")
            for cl in cnf.clauses: tf.write(" ".join(str(x) for x in cl) + " 0\n")
        try:
            proc = subprocess.run([CADICAL, "-q", cp], capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            os.remove(cp); return ("TIMEOUT", rnd, len(samples))
        os.remove(cp)
        if proc.returncode == 20: return ("UNSAT", rnd, len(samples))
        vals = {}
        for line in proc.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    lit = int(tok)
                    if lit != 0: vals[abs(lit)] = 1 if lit > 0 else 0
        gspec = [(0, u, 0, 0, v, 0) for u, v in frozen_col_gates]
        for r in range(n_free):
            li = sum(vals.get(Li[r][b], 0) << b for b in range(12))
            ri = sum(vals.get(Ri[r][b], 0) << b for b in range(12))
            lg = sum(vals.get(Lg[r][j], 0) << j for j in range(3+F+r)) if allow_feedback else 0
            rg = sum(vals.get(Rg[r][j], 0) << j for j in range(3+F+r)) if allow_feedback else 0
            gspec.append((vals.get(Lc[r], 0), li, lg, vals.get(Rc[r], 0), ri, rg))
        ospec = []
        for s in range(3):
            om = sum(vals.get(Oi[s][b], 0) << b for b in range(12))
            og = sum(vals.get(Og[s][j], 0) << j for j in range(3+K))
            ospec.append((vals.get(Oc[s], 0), om, og))
        nf, cexs = verify_col12(gspec, ospec)
        if nf == 0: return ("SAT_EXACT", gspec, ospec, rnd, len(samples))
        for cx in cexs[:6]:
            if cx not in samples: samples.append(cx)
    return ("MAX_ROUNDS", 24, len(samples))

if __name__ == "__main__":
    ensure_ver12()
    # Pair gates of GSU(3) col: (a01+b0, a10+b1), (a02+b0, a20+b2), (a12+b1, a21+b2)
    p01 = ((1<<1)|(1<<9), (1<<3)|(1<<10))
    p02 = ((1<<2)|(1<<9), (1<<6)|(1<<11))
    p12 = ((1<<5)|(1<<10), (1<<7)|(1<<11))
    # Positive control: freeze 3 pair gates, synthesize 3 diag gates (total 6) with feedback=True!
    t0 = time.time()
    r = solve_col12_cegis([p01, p02, p12], 3, allow_feedback=True, timeout=25)
    print(f"Positive control col12 (3 frozen + 3 free = 6, feedback=True): {r[0]} in {time.time()-t0:.2f}s (info={r[-2:]})")

    # Test 1: freeze 3 pair gates, ask if 2 arbitrary-depth gates can finish (total 5)!
    t0 = time.time()
    r = solve_col12_cegis([p01, p02, p12], 2, allow_feedback=True, timeout=25)
    print(f"Test col12 (3 frozen pair + 2 free = 5, feedback=True): {r[0]} in {time.time()-t0:.2f}s (info={r[-2:]})")

    # Test 2: freeze 2 pair gates, ask if 3 arbitrary-depth gates can finish (total 5)!
    t0 = time.time()
    r = solve_col12_cegis([p01, p02], 3, allow_feedback=True, timeout=25)
    print(f"Test col12 (2 frozen pair + 3 free = 5, feedback=True): {r[0]} in {time.time()-t0:.2f}s (info={r[-2:]})")

    # Test 3: freeze 2 diag gates, ask if 3 arbitrary-depth gates can finish (total 5)!
    d0 = ((1<<0)|(1<<3)|(1<<6)|(1<<10)|(1<<11), 1<<9)
    d1 = ((1<<4)|(1<<1)|(1<<7)|(1<<9)|(1<<11), 1<<10)
    t0 = time.time()
    r = solve_col12_cegis([d0, d1], 3, allow_feedback=True, timeout=25)
    print(f"Test col12 (2 frozen diag + 3 free = 5, feedback=True): {r[0]} in {time.time()-t0:.2f}s (info={r[-2:]})")
