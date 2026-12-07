#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

// Reproducible generator & self-verifier for the pure-kernel Lean 4 lower bound:
//   MC(A x, A' y | A' - A in F_4) = 8   (orbit O07, 2 spaces).
//
// Coordinates (10 bits):
//   0: a,  1: b,  2: c,  3: d         (A = [[a, b], [c, d]])
//   4: al, 5: be                      (Delta = A' ^ A = al*I ^ be*C, C = [[0,1],[1,1]])
//   6: x0, 7: x1                      (x = (x0, x1))
//   8: y0, 9: y1                      (y = (y0, y1))
//
// Shared invariants: s1 = b^c (0x6), s2 = a^b^d (0xb).
// Exact polar symmetry group of order 1728:
//   (GL_2(F_2) x F_4^* x F_4^* x Z_2) [108]  x  (F_4 x-shifts [4] x F_4 y-shifts [4]).
// All 1728 symmetries preserve o07Pol AND preserve the s-plane {0x6, 0xb, 0xd}!

namespace {

constexpr std::array<uint8_t, 6> kGL2 = {9, 6, 11, 13, 14, 7};
constexpr std::array<uint8_t, 3> kF4  = {9, 14, 7}; // {I, C, C^2}

static inline int popc(uint16_t x) { return __builtin_popcount(x); }
static inline int ctz(uint16_t x) { return __builtin_ctz(x); }

static uint8_t mul2(uint8_t x, uint8_t y) {
    int x0=(x>>0)&1, x1=(x>>1)&1, x2=(x>>2)&1, x3=(x>>3)&1;
    int y0=(y>>0)&1, y1=(y>>1)&1, y2=(y>>2)&1, y3=(y>>3)&1;
    return static_cast<uint8_t>(
        ((x0&y0)^(x1&y2)) | (((x0&y1)^(x1&y3))<<1) |
        (((x2&y0)^(x3&y2))<<2) | (((x2&y1)^(x3&y3))<<3));
}

static uint8_t inv2(uint8_t x) {
    for (uint8_t y = 1; y < 16; ++y) if (mul2(x, y) == 9) return y;
    assert(false);
    return 0;
}

static uint8_t mul_vec(uint8_t M, uint8_t v) {
    int v0 = v & 1, v1 = (v >> 1) & 1;
    return static_cast<uint8_t>(
        ((((M>>0)&1)&v0)^(((M>>1)&1)&v1)) |
        (((((M>>2)&1)&v0)^(((M>>3)&1)&v1))<<1));
}

static uint8_t eval_o07(uint16_t z) {
    uint8_t A = z & 15, al = (z>>4)&1, be = (z>>5)&1;
    uint8_t Ap = A ^ (al ? 9 : 0) ^ (be ? 14 : 0);
    uint8_t x = (z>>6)&3, y = (z>>8)&3;
    return mul_vec(A, x) | (mul_vec(Ap, y) << 2);
}

struct Pol4 {
    int n = 0;
    std::array<std::array<uint16_t, 10>, 4> P{};
};

static inline uint16_t act(const Pol4 &p, int mask, uint16_t v) {
    uint16_t r = 0;
    for (int o = 0; o < 4; ++o) if ((mask >> o) & 1)
        for (int i = 0; i < p.n; ++i) if ((v >> i) & 1) r ^= p.P[o][i];
    return r;
}

static inline Pol4 restrict_pol(const Pol4 &p, uint16_t w) {
    int piv = ctz(w);
    Pol4 q; q.n = p.n - 1;
    for (int o = 0; o < 4; ++o) {
        uint16_t rowP = p.P[o][piv];
        int ri = 0;
        for (int i = 0; i < p.n; ++i) {
            if (i == piv) continue;
            uint16_t r = p.P[o][i];
            int useP = (w >> i) & 1;
            int rp = useP ? (((r >> piv) ^ (rowP >> piv)) & 1) : ((r >> piv) & 1);
            uint16_t exp = 0; int cj = 0;
            for (int j = 0; j < p.n; ++j) {
                if (j == piv) continue;
                int raw = useP ? (((r >> j) ^ (rowP >> j)) & 1) : ((r >> j) & 1);
                if (raw ^ (((w >> j) & 1) & rp)) exp |= uint16_t(1u << cj);
                cj++;
            }
            q.P[o][ri++] = exp;
        }
    }
    return q;
}

static inline uint16_t restrict_form(int n, uint16_t w, uint16_t f) {
    int piv = ctz(w), fp = (f >> piv) & 1;
    uint16_t out = 0; int ci = 0;
    for (int i = 0; i < n; ++i) {
        if (i == piv) continue;
        if (((f >> i) & 1) ^ (fp & ((w >> i) & 1))) out |= uint16_t(1u << ci);
        ci++;
    }
    return out;
}

static inline uint16_t lift_form(int n, uint16_t w, uint16_t f_sub) {
    int piv = ctz(w);
    uint16_t out = 0; int ci = 0;
    for (int i = 0; i < n; ++i) {
        if (i == piv) continue;
        if ((f_sub >> ci) & 1) out |= uint16_t(1u << i);
        ci++;
    }
    return out;
}

struct Sym10 {
    int id = 0;
    int parent = -1;
    int genIdx = 0;
    std::array<uint16_t, 10> rows{}; // (M x)_i = <rows[i], x>
    std::array<uint8_t, 4> outM{};   // output masks m0, m1, m2, m3
};

static uint16_t mat_apply_rows(const std::array<uint16_t, 10> &rows, uint16_t x) {
    uint16_t out = 0;
    for (int i = 0; i < 10; ++i) if (__builtin_parity(rows[i] & x)) out |= uint16_t(1u << i);
    return out;
}

// Dual action: actMat rows w = XOR_{i in w} rows[i]
static uint16_t dual_apply(const std::array<uint16_t, 10> &rows, uint16_t w) {
    uint16_t out = 0;
    for (int i = 0; i < 10; ++i) if ((w >> i) & 1) out ^= rows[i];
    return out;
}

static std::array<uint16_t, 10> mul_rows(const std::array<uint16_t, 10> &A, const std::array<uint16_t, 10> &B) {
    std::array<uint16_t, 10> C{};
    for (int i = 0; i < 10; ++i) C[i] = dual_apply(B, A[i]);
    return C;
}

static Sym10 make_o07_gen(const Pol4 &base, uint8_t P, uint8_t L1, int sw, int sx) {
    uint8_t Pi = inv2(P), L1i = inv2(L1);
    std::array<uint16_t, 10> cols{};
    for (int bit = 0; bit < 10; ++bit) {
        uint16_t z = 1u << bit;
        uint8_t A = z & 15, al = (z>>4)&1, be = (z>>5)&1;
        int x0 = (z>>6)&1, x1 = (z>>7)&1, y0 = (z>>8)&1, y1 = (z>>9)&1;
        if (sx) {
            int lx = x0, mx = x1;
            A ^= (lx ? 9 : 0) ^ (mx ? 14 : 0);
            al ^= lx; be ^= mx;
        }
        uint8_t Ap = A ^ (al ? 9 : 0) ^ (be ? 14 : 0);
        uint8_t x = static_cast<uint8_t>(x0 | (x1 << 1));
        uint8_t y = static_cast<uint8_t>(y0 | (y1 << 1));
        uint8_t A1 = mul2(mul2(L1, mul2(mul2(P, A), Pi)), L1);
        uint8_t xv = mul_vec(L1i, mul_vec(P, x));
        uint8_t A2 = mul2(mul2(P, Ap), Pi);
        uint8_t yv = mul_vec(P, y);
        if (sw) { std::swap(A1, A2); std::swap(xv, yv); }
        uint8_t D = A1 ^ A2;
        uint8_t nal = (D == 9 || D == 7) ? 1 : 0;
        uint8_t nbe = (D == 14 || D == 7) ? 1 : 0;
        assert(((nal ? 9 : 0) ^ (nbe ? 14 : 0)) == D);
        cols[bit] = A1 | (nal<<4) | (nbe<<5) | (xv<<6) | (yv<<8);
    }
    Sym10 s;
    for (int r = 0; r < 10; ++r) {
        uint16_t row = 0;
        for (int c = 0; c < 10; ++c) if ((cols[c] >> r) & 1) row |= uint16_t(1u << c);
        s.rows[r] = row;
    }
    uint8_t inv1 = inv2(mul2(L1, P));
    uint8_t inv2m = inv2(P);
    auto rowMask = [](uint8_t M, int row, int shift) -> uint8_t {
        uint8_t r0 = (M >> (2*row)) & 1, r1 = (M >> (2*row + 1)) & 1;
        return static_cast<uint8_t>((r0 | (r1 << 1)) << shift);
    };
    s.outM[0] = rowMask(inv1, 0, sw ? 2 : 0);
    s.outM[1] = rowMask(inv1, 1, sw ? 2 : 0);
    s.outM[2] = rowMask(inv2m, 0, sw ? 0 : 2);
    s.outM[3] = rowMask(inv2m, 1, sw ? 0 : 2);
    for (int o = 0; o < 4; ++o)
        for (int i = 0; i < 10; ++i) {
            uint16_t av = act(base, s.outM[o], cols[i]);
            for (int j = 0; j < 10; ++j)
                assert((popc(av & cols[j]) & 1) == ((base.P[o][i] >> j) & 1));
        }
    uint16_t a = dual_apply(s.rows, 0x6), b = dual_apply(s.rows, 0xb);
    assert((a==0x6||a==0xb||a==0xd) && (b==0x6||b==0xb||b==0xd) && a != b);
    return s;
}

static void build_o07_syms_1728(const Pol4 &base, std::vector<Sym10> &gens, std::vector<Sym10> &syms) {
    gens.clear();
    gens.push_back(make_o07_gen(base, 6, 9, 0, 0));   // P = [[0,1],[1,0]]
    gens.push_back(make_o07_gen(base, 11, 9, 0, 0));  // P = [[1,1],[0,1]]
    gens.push_back(make_o07_gen(base, 9, 14, 0, 0));  // L1 = C
    gens.push_back(make_o07_gen(base, 9, 9, 1, 0));   // swap Ax <-> A'y
    gens.push_back(make_o07_gen(base, 9, 9, 0, 1));   // x-shift (x0, x1)

    std::array<uint16_t, 10> idRows{};
    for (int i = 0; i < 10; ++i) idRows[i] = uint16_t(1u << i);
    std::map<std::array<uint16_t, 10>, int> seen;
    syms.clear();
    Sym10 root; root.id = 0; root.parent = -1; root.genIdx = 0; root.rows = idRows;
    syms.push_back(root);
    seen[idRows] = 0;
    std::queue<int> q;
    q.push(0);
    while (!q.empty()) {
        int cur = q.front(); q.pop();
        for (int g = 0; g < (int)gens.size(); ++g) {
            auto nxt = mul_rows(syms[cur].rows, gens[g].rows);
            if (!seen.count(nxt)) {
                int nid = (int)syms.size();
                seen[nxt] = nid;
                Sym10 s; s.id = nid; s.parent = cur; s.genIdx = g; s.rows = nxt;
                uint16_t a = dual_apply(s.rows, 0x6), b = dual_apply(s.rows, 0xb);
                assert((a==0x6||a==0xb||a==0xd) && (b==0x6||b==0xb||b==0xd) && a != b);
                syms.push_back(s);
                q.push(nid);
            }
        }
    }
    assert(syms.size() == 1728);
}

struct SubspaceTable {
    std::vector<uint16_t> subs;
    std::unordered_map<uint16_t, int> id;
    std::vector<std::vector<int>> hps;
    std::vector<int> dim;
    std::vector<std::vector<int>> basis;
    SubspaceTable() {
        std::vector<uint16_t> cur = {1}; id[1] = 0;
        for (int d = 0; d < 4; ++d) {
            std::vector<uint16_t> nxt;
            for (uint16_t s : cur) for (int v = 1; v < 16; ++v) if (!((s>>v)&1)) {
                uint16_t ns = s; for (int u = 0; u < 16; ++u) if ((s>>u)&1) ns |= uint16_t(1u<<(u^v));
                if (!id.count(ns)) { id[ns] = (int)id.size(); nxt.push_back(ns); }
            }
            cur.insert(cur.end(), nxt.begin(), nxt.end());
        }
        subs.resize(id.size()); for (auto &kv : id) subs[kv.second] = kv.first;
        std::sort(subs.begin(), subs.end(), [](uint16_t a, uint16_t b){
            return popc(a) != popc(b) ? popc(a) < popc(b) : a < b;
        });
        id.clear(); for (int i = 0; i < (int)subs.size(); ++i) id[subs[i]] = i;
        dim.resize(subs.size()); hps.resize(subs.size()); basis.resize(subs.size());
        for (int i = 0; i < (int)subs.size(); ++i) {
            dim[i] = __builtin_ctz(popc(subs[i]));
            for (int j = 0; j < i; ++j)
                if (dim[j] == dim[i] - 1 && (subs[j] & subs[i]) == subs[j]) hps[i].push_back(j);
            uint16_t sp = 1;
            for (int v = 1; v < 16; ++v) if (((subs[i]>>v)&1) && !((sp>>v)&1)) {
                basis[i].push_back(v);
                uint16_t nsp = sp; for (int u = 0; u < 16; ++u) if ((sp>>u)&1) nsp |= uint16_t(1u<<(u^v));
                sp = nsp;
            }
        }
    }
};
static SubspaceTable ST;

struct Cert4O {
    int kind = 0; // 0 = zero, 1 = elim, 2 = cut
    int bound = 0;
    int extraMask = 0;
    std::vector<int> childMasks;
    std::vector<uint16_t> vs, us;
    uint16_t witnessV = 0;
    std::vector<Cert4O> children;
};

static uint8_t xor_mask4(const std::vector<int> &gens, int mask) {
    uint8_t r = 0;
    for (int i = 0; i < (int)gens.size(); ++i) if ((mask >> i) & 1) r ^= (uint8_t)gens[i];
    return r;
}

static std::vector<int> hp_gens4(const std::vector<int> &gens, int norm) {
    std::vector<int> out;
    int piv = -1;
    for (int i = 0; i < (int)gens.size(); ++i) {
        if ((norm >> i) & 1) {
            if (piv == -1) piv = gens[i];
            else out.push_back(gens[i] ^ piv);
        } else {
            out.push_back(gens[i]);
        }
    }
    return out;
}

static int span_of(const std::vector<int> &gens) {
    uint16_t s = 1;
    for (int g : gens) {
        uint16_t ns = s;
        for (int u = 0; u < 16; ++u) if ((s >> u) & 1) ns |= uint16_t(1u << (u ^ g));
        s = ns;
    }
    return ST.id.at(s);
}

static int find_mask(const std::vector<int> &gens, int target) {
    int sz = 1 << gens.size();
    for (int m = 0; m < sz; ++m) if (xor_mask4(gens, m) == target) return m;
    assert(false);
    return 0;
}

struct DPResult {
    int lb = 0;
    std::vector<int> dp;
    std::vector<std::vector<uint16_t>> rad;
};

static DPResult run_dp(const Pol4 &p, const std::vector<uint16_t> &P_forms) {
    int N = (int)ST.subs.size();
    DPResult res;
    res.rad.resize(N);
    res.dp.assign(N, 0);
    for (int i = 0; i < N; ++i) {
        uint16_t piv[10] = {0};
        for (uint16_t w : P_forms) {
            uint16_t row = w;
            for (int b = p.n-1; b >= 0; --b) if ((row>>b)&1) { if (piv[b]) row ^= piv[b]; else { piv[b] = row; break; } }
        }
        for (int v : ST.basis[i]) {
            for (int j = 0; j < p.n; ++j) {
                uint16_t row = act(p, v, uint16_t(1u<<j));
                for (int b = p.n-1; b >= 0; --b) if ((row>>b)&1) { if (piv[b]) row ^= piv[b]; else { piv[b] = row; break; } }
            }
        }
        for (int b = 0; b < p.n; ++b) if (piv[b]) for (int c = b+1; c < p.n; ++c) if ((piv[c]>>b)&1) piv[c] ^= piv[b];
        for (int f = 0; f < p.n; ++f) if (!piv[f]) {
            uint16_t vec = uint16_t(1u<<f);
            for (int b = 0; b < p.n; ++b) if (piv[b] && ((piv[b]>>f)&1)) vec |= uint16_t(1u<<b);
            res.rad[i].push_back(vec);
        }
    }
    for (int i = 1; i < N; ++i) {
        int best = 0;
        bool nonzero = false;
        for (int m = 1; m < 16 && !nonzero; ++m) if ((ST.subs[i]>>m)&1)
            for (uint16_t v : res.rad[0]) if (act(p, m, v)) { nonzero = true; break; }
        if (nonzero) {
            int mn = 100;
            for (int h : ST.hps[i]) mn = std::min(mn, res.dp[h]);
            best = std::max(best, 1 + mn);
        }
        int dS = (int)res.rad[i].size();
        for (int h : ST.hps[i]) {
            int dH = (int)res.rad[h].size();
            if (dH <= dS) { best = std::max(best, res.dp[h]); continue; }
            int extra = 0;
            for (int m = 1; m < 16; ++m) if (((ST.subs[i]>>m)&1) && !((ST.subs[h]>>m)&1)) { extra = m; break; }
            uint16_t piv[10] = {0}; int rk = 0;
            for (int a = 0; a < dH; ++a) {
                uint16_t av = act(p, extra, res.rad[h][a]), row = 0;
                for (int b = 0; b < dH; ++b) if (popc(av & res.rad[h][b]) & 1) row |= uint16_t(1u<<b);
                for (int c = dH-1; c >= 0; --c) if ((row>>c)&1) { if (piv[c]) row ^= piv[c]; else { piv[c] = row; rk++; break; } }
            }
            best = std::max(best, res.dp[h] + dH - dS - rk/2);
        }
        res.dp[i] = best;
    }
    res.lb = res.dp[N-1];
    return res;
}

static Cert4O build_cert(const Pol4 &p, const std::vector<uint16_t> &P_forms,
                         const DPResult &dp, const std::vector<int> &gens, int target) {
    if (target <= 0) { Cert4O c; c.kind = 0; c.bound = 0; return c; }
    int si = span_of(gens);
    assert(dp.dp[si] >= target);
    int dS = (int)dp.rad[si].size();
    for (int h : ST.hps[si]) {
        int dH = (int)dp.rad[h].size();
        int extra = 0;
        for (int m = 1; m < 16; ++m) if (((ST.subs[si]>>m)&1) && !((ST.subs[h]>>m)&1)) { extra = m; break; }
        int rk = 0;
        if (dH > dS) {
            uint16_t piv[10] = {0};
            for (int a = 0; a < dH; ++a) {
                uint16_t av = act(p, extra, dp.rad[h][a]), row = 0;
                for (int b = 0; b < dH; ++b) if (popc(av & dp.rad[h][b]) & 1) row |= uint16_t(1u<<b);
                for (int c = dH-1; c >= 0; --c) if ((row>>c)&1) { if (piv[c]) row ^= piv[c]; else { piv[c] = row; rk++; break; } }
            }
        }
        int gain = std::max(0, dH - dS - rk/2);
        if (dp.dp[h] + gain >= target) {
            std::vector<uint16_t> comp;
            {
                uint16_t piv[10] = {0};
                auto insert = [&](uint16_t v) -> bool {
                    for (int b = p.n-1; b >= 0; --b) if ((v>>b)&1) {
                        if (piv[b]) v ^= piv[b]; else { piv[b] = v; return true; }
                    }
                    return false;
                };
                for (uint16_t v : dp.rad[si]) insert(v);
                for (uint16_t v : dp.rad[h]) if (insert(v)) comp.push_back(v);
            }
            assert((int)comp.size() == dH - dS);
            std::vector<uint16_t> rem = comp;
            std::vector<uint16_t> vs;
            while (!rem.empty()) {
                uint16_t v = rem[0];
                rem.erase(rem.begin());
                int partner = -1;
                for (int j = 0; j < (int)rem.size(); ++j)
                    if (popc(act(p, extra, v) & rem[j]) & 1) { partner = j; break; }
                if (partner == -1) {
                    vs.push_back(v);
                } else {
                    uint16_t w = rem[partner];
                    rem.erase(rem.begin() + partner);
                    for (uint16_t &z : rem) {
                        int a1 = popc(act(p, extra, v) & z) & 1;
                        int a2 = popc(act(p, extra, w) & z) & 1;
                        if (a1) z ^= w;
                        if (a2) z ^= v;
                    }
                    vs.push_back(v);
                }
            }
            assert((int)vs.size() == gain);
            int gsz = (int)vs.size();
            std::vector<uint16_t> rows(gsz);
            for (int i = 0; i < gsz; ++i) rows[i] = act(p, extra, vs[i]);
            std::vector<uint16_t> us(gsz, 0);
            for (int target_i = 0; target_i < gsz; ++target_i) {
                std::vector<uint32_t> aug(gsz);
                for (int r = 0; r < gsz; ++r) aug[r] = rows[r] | ((r == target_i ? 1u : 0u) << p.n);
                std::vector<int> pivCol(gsz, -1);
                int row_idx = 0;
                for (int col = 0; col < p.n && row_idx < gsz; ++col) {
                    int sel = -1;
                    for (int r = row_idx; r < gsz; ++r) if ((aug[r] >> col) & 1) { sel = r; break; }
                    if (sel == -1) continue;
                    std::swap(aug[row_idx], aug[sel]);
                    pivCol[row_idx] = col;
                    for (int r = 0; r < gsz; ++r) if (r != row_idx && ((aug[r] >> col) & 1)) aug[r] ^= aug[row_idx];
                    row_idx++;
                }
                assert(row_idx == gsz);
                uint16_t u = 0;
                for (int r = 0; r < gsz; ++r) if ((aug[r] >> p.n) & 1) u |= uint16_t(1u << pivCol[r]);
                us[target_i] = u;
                for (int r = 0; r < gsz; ++r) assert((popc(rows[r] & u) & 1) == (r == target_i ? 1 : 0));
            }
            Cert4O c;
            c.kind = 1; c.bound = target; c.extraMask = find_mask(gens, extra);
            std::vector<int> hGens;
            for (int g : ST.basis[h]) {
                c.childMasks.push_back(find_mask(gens, g));
                hGens.push_back(g);
            }
            c.vs = vs; c.us = us;
            c.children.push_back(build_cert(p, P_forms, dp, hGens, std::max(0, target - gain)));
            return c;
        }
    }
    assert(target >= 2);
    uint16_t wv = 0; bool foundW = false;
    for (uint16_t v : dp.rad[0]) {
        for (int g : gens) if (act(p, g, v) != 0) { wv = v; foundW = true; break; }
        if (foundW) break;
    }
    assert(foundW);
    Cert4O c; c.kind = 2; c.bound = target; c.witnessV = wv;
    int numB = (1 << gens.size()) - 1;
    for (int norm = 1; norm <= numB; ++norm) {
        auto hg = hp_gens4(gens, norm);
        c.children.push_back(build_cert(p, P_forms, dp, hg, target - 1));
    }
    return c;
}

static bool peel_restrict_find(const Pol4 &p, uint16_t u, uint16_t v, int target_after_peel,
                               uint16_t &out_d, uint16_t &out_w, int &out_cmask) {
    uint16_t ws[3] = {u, v, static_cast<uint16_t>(u ^ v)};
    int M = 1 << p.n;
    for (int d = 1; d < M; ++d) {
        if ((popc(u & d) & 1) || (popc(v & d) & 1)) continue;
        for (uint16_t w : ws) {
            bool ok = true; int cmask = 0;
            for (int o = 0; o < 4; ++o) {
                uint16_t row = act(p, 1 << o, (uint16_t)d);
                if (row == w) cmask |= (1 << o);
                else if (row != 0) { ok = false; break; }
            }
            if (ok && cmask != 0) {
                auto dp = run_dp(restrict_pol(p, w), {});
                if (dp.lb >= target_after_peel) {
                    out_d = (uint16_t)d; out_w = w; out_cmask = cmask;
                    return true;
                }
            }
        }
    }
    return false;
}

static void emit_pol(std::ostream &os, const Pol4 &p) {
    os << "⟨";
    for (int o = 0; o < 4; ++o) {
        if (o) os << ",";
        os << "[";
        for (int i = 0; i < p.n; ++i) {
            if (i) os << ",";
            os << p.P[o][i];
        }
        os << "]";
    }
    os << "⟩";
}

static void emit_cert(std::ostream &os, const Cert4O &c) {
    if (c.kind == 0) {
        os << ".zero";
    } else if (c.kind == 1) {
        os << "(.elim " << c.bound << " " << c.extraMask << " [";
        for (size_t i = 0; i < c.childMasks.size(); ++i) { if (i) os << ","; os << c.childMasks[i]; }
        os << "] [";
        for (size_t i = 0; i < c.vs.size(); ++i) { if (i) os << ","; os << c.vs[i]; }
        os << "] [";
        for (size_t i = 0; i < c.us.size(); ++i) { if (i) os << ","; os << c.us[i]; }
        os << "] ";
        emit_cert(os, c.children[0]);
        os << ")";
    } else {
        os << "(.cut " << c.bound << " " << c.witnessV << " [";
        for (size_t i = 0; i < c.children.size(); ++i) { if (i) os << ","; emit_cert(os, c.children[i]); }
        os << "])";
    }
}

static void emit_nattree(std::ostream &os, const std::vector<uint32_t> &vals, size_t lo, size_t hi) {
    if (hi - lo == 1) {
        os << "(.leaf " << vals[lo] << ")";
        return;
    }
    size_t mid = lo + (hi - lo) / 2;
    os << "(.node ";
    emit_nattree(os, vals, lo, mid);
    os << " ";
    emit_nattree(os, vals, mid, hi);
    os << ")";
}

static void emit_bin_dispatch(std::ostream &os, const std::string &prefix, int lo, int hi, int indent) {
    std::string sp(indent, ' ');
    if (hi - lo == 1) {
        os << sp << prefix << lo << "\n";
        return;
    }
    int mid = lo + (hi - lo) / 2;
    os << sp << "if i < " << mid << " then\n";
    emit_bin_dispatch(os, prefix, lo, mid, indent + 2);
    os << sp << "else\n";
    emit_bin_dispatch(os, prefix, mid, hi, indent + 2);
}

using Plane2 = std::array<uint16_t, 3>;
using Plane3 = std::array<uint16_t, 7>;

} // namespace

int main(int argc, char **argv) {
    std::string cert_path, check_path;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--lean-cert") == 0 && i + 1 < argc) cert_path = argv[++i];
        else if (std::strcmp(argv[i], "--lean-check") == 0 && i + 1 < argc) check_path = argv[++i];
    }

    Pol4 base; base.n = 10;
    uint8_t f0 = eval_o07(0);
    for (int i = 0; i < 10; ++i) for (int j = 0; j < 10; ++j) {
        uint8_t v = eval_o07((1u<<i)^(1u<<j)) ^ eval_o07(1u<<i) ^ eval_o07(1u<<j) ^ f0;
        for (int o = 0; o < 4; ++o) if ((v>>o)&1) base.P[o][i] |= uint16_t(1u<<j);
    }
    std::vector<Sym10> gens, syms;
    build_o07_syms_1728(base, gens, syms);
    std::cout << "O07 symmetries verified: " << syms.size() << " from " << gens.size() << " generators\n";

    // Track ONLY symmetries actually used (parent-closed BFS tree rooted at sym0 = id)!
    std::map<int, int> compactSymId;
    std::vector<int> usedSyms;
    std::function<int(int)> useSym = [&](int full_sid) -> int {
        auto it = compactSymId.find(full_sid);
        if (it != compactSymId.end()) return it->second;
        if (syms[full_sid].parent >= 0) useSym(syms[full_sid].parent);
        int cid = (int)usedSyms.size();
        compactSymId[full_sid] = cid;
        usedSyms.push_back(full_sid);
        return cid;
    };
    useSym(0); // ensure sym0 = identity!

    // 1. Level-1 orbits (11 reps)
    std::vector<int> rep1Of(1024, -1), sym1Of(1024, 0);
    std::vector<uint16_t> reps1;
    for (int w = 1; w < 1024; ++w) if (rep1Of[w] == -1) {
        int rid = (int)reps1.size(); reps1.push_back((uint16_t)w);
        for (const auto &s : syms) {
            uint16_t nw = dual_apply(s.rows, (uint16_t)w);
            if (rep1Of[nw] == -1) {
                int inv_id = -1;
                for (const auto &s2 : syms) if (dual_apply(s2.rows, nw) == (uint16_t)w) {
                    if (inv_id == -1 || compactSymId.count(s2.id)) {
                        inv_id = s2.id;
                        if (compactSymId.count(s2.id)) break;
                    }
                }
                assert(inv_id != -1);
                rep1Of[nw] = rid;
                sym1Of[nw] = useSym(inv_id);
            }
        }
    }
    assert(reps1.size() == 11);

    auto canon_plane2 = [&](uint16_t u, uint16_t v, int &best_sid) -> Plane2 {
        Plane2 best = {1024, 1024, 1024};
        best_sid = -1;
        for (const auto &s : syms) {
            uint16_t a = dual_apply(s.rows, u), b = dual_apply(s.rows, v), c = a ^ b;
            Plane2 p = {a, b, c};
            std::sort(p.begin(), p.end());
            if (p < best || (p == best && compactSymId.count(s.id) && !compactSymId.count(best_sid))) {
                best = p; best_sid = s.id;
            }
        }
        return best;
    };

    auto canon_plane3 = [&](uint16_t u, uint16_t v, uint16_t w, int &best_sid) -> Plane3 {
        Plane3 best; best.fill(1024);
        best_sid = -1;
        for (const auto &s : syms) {
            uint16_t a = dual_apply(s.rows, u), b = dual_apply(s.rows, v), c = dual_apply(s.rows, w);
            Plane3 p = {a, b, uint16_t(a^b), c, uint16_t(a^c), uint16_t(b^c), uint16_t(a^b^c)};
            std::sort(p.begin(), p.end());
            if (p < best || (p == best && compactSymId.count(s.id) && !compactSymId.count(best_sid))) {
                best = p; best_sid = s.id;
            }
        }
        return best;
    };

    std::map<Plane2, int> d1_cache;
    auto is_d1 = [&](const Plane2 &pl) -> int {
        auto it = d1_cache.find(pl);
        if (it != d1_cache.end()) return it->second;
        Pol4 q1 = restrict_pol(base, pl[0]);
        Pol4 q2 = restrict_pol(q1, restrict_form(10, pl[0], pl[1]));
        if (run_dp(q2, {}).lb >= 6) return d1_cache[pl] = 2;
        std::vector<int> k(256, 0);
        for (int w3 = 1; w3 < 256; ++w3) if (run_dp(restrict_pol(q2, (uint16_t)w3), {}).lb >= 5) k[w3] = 1;
        for (int u = 1; u < 256; ++u) if (!k[u])
            for (int v = u+1; v < 256; ++v) {
                int uv = u ^ v;
                if (uv <= v || k[v] || k[uv]) continue;
                if (run_dp(q2, {(uint16_t)u, (uint16_t)v}).lb >= 5) continue;
                uint16_t pd, pw; int pcm;
                if (peel_restrict_find(q2, (uint16_t)u, (uint16_t)v, 4, pd, pw, pcm)) continue;
                return d1_cache[pl] = 0;
            }
        return d1_cache[pl] = 1;
    };

    // 2. Claim 1: build d0 2-plane table + minimum d1 2-plane table + Level-1->2 routes + Level-1 oracle planes!
    std::map<Plane2, int> d2IdMap;
    struct D2SurvPlane {
        uint16_t u, v;
        bool is_pr; // false = dp>=5, true = peelRestrict -> target 4
        Cert4O cert;
        uint16_t pr_d = 0, pr_w = 0; int pr_cm = 0; Pol4 pr_q;
    };
    struct D2Entry {
        uint16_t a, b; // canonical 10-bit basis (a = pl[0], b = pl[1])
        uint16_t b9;   // restrict_form(10, a, b)
        Pol4 q1, q2;
        bool is_d0;
        Cert4O cert;   // valid if is_d0
        std::vector<uint32_t> route2; // length 256 if !is_d0: 0 or ((d3id+1)<<11) | csid
        std::vector<D2SurvPlane> planes2;
    };
    std::vector<D2Entry> d2Entries;
    auto get_or_add_d2 = [&](const Plane2 &pl, bool is_d0) -> int {
        auto it = d2IdMap.find(pl);
        if (it != d2IdMap.end()) return it->second;
        int id = (int)d2Entries.size();
        d2IdMap[pl] = id;
        D2Entry e;
        e.a = pl[0]; e.b = pl[1];
        e.b9 = restrict_form(10, e.a, e.b);
        e.q1 = restrict_pol(base, e.a);
        e.q2 = restrict_pol(e.q1, e.b9);
        e.is_d0 = is_d0;
        if (is_d0) {
            auto dp = run_dp(e.q2, {});
            assert(dp.lb >= 6);
            e.cert = build_cert(e.q2, {}, dp, {1, 2, 4, 8}, 6);
        }
        d2Entries.push_back(std::move(e));
        return id;
    };

    // Also include Claim 3B's special collapse for rep=0x1 (`w = 0x1`, oracle `{r1, r2}`):
    // Wait: let's check Claim 3B for ALL 11 reps FIRST!
    struct Claim3BEntry {
        int rid;
        uint16_t rep;
        Pol4 q1;
        int kind; // 0 = dp>=6, 1 = singleCol (0x40), 2 = peelRestrict on (q1, [r1, r2]), 3 = collapse w2 -> d2Entry!
        Cert4O cert;
        uint16_t pr_d = 0, pr_w = 0; int pr_cm = 0; Pol4 pr_q;
        uint16_t col_w2 = 0; int col_d2id = -1; int col_csid = -1;
    };
    std::vector<Claim3BEntry> claim3B;
    for (int rid = 0; rid < (int)reps1.size(); ++rid) {
        uint16_t w = reps1[rid];
        Claim3BEntry e; e.rid = rid; e.rep = w; e.q1 = restrict_pol(base, w);
        if (w == 0x40) {
            e.kind = 1;
            claim3B.push_back(std::move(e));
            continue;
        }
        uint16_t r1 = restrict_form(10, w, 0x6), r2 = restrict_form(10, w, 0xb);
        std::vector<uint16_t> pf;
        if (r1 && r2 && r1 != r2) pf = {r1, r2};
        auto dp = run_dp(e.q1, pf);
        if (dp.lb >= 6) {
            e.kind = 0;
            e.cert = build_cert(e.q1, pf, dp, {1, 2, 4, 8}, 6);
        } else {
            // Try peelRestrict on (q1, [r1, r2]) -> target 5!
            uint16_t pd = 0, pw = 0; int pcm = 0;
            if (peel_restrict_find(e.q1, r1, r2, 5, pd, pw, pcm)) {
                e.kind = 2; e.pr_d = pd; e.pr_w = pw; e.pr_cm = pcm;
                e.pr_q = restrict_pol(e.q1, pw);
                auto dpq = run_dp(e.pr_q, {});
                assert(dpq.lb >= 5);
                e.cert = build_cert(e.pr_q, {}, dpq, {1, 2, 4, 8}, 5);
            } else {
                // Collapse w2 in {r1, r2, r1^r2} -> check if (w, lift(w2)) is d1!
                bool ok = false;
                for (uint16_t w2 : {r1, r2, static_cast<uint16_t>(r1 ^ r2)}) {
                    if (!w2) continue;
                    int fsid = -1;
                    Plane2 pl = canon_plane2(w, lift_form(10, w, w2), fsid);
                    int st = is_d1(pl);
                    if (st == 2 || st == 1) {
                        e.kind = 3; e.col_w2 = w2;
                        e.col_d2id = get_or_add_d2(pl, st == 2);
                        e.col_csid = useSym(fsid);
                        ok = true; break;
                    }
                }
                if (!ok) {
                    // Check if restricting w2 = r1 gives q2 (8-var) killed by peelRestrict on its 1 surviving plane!
                    Pol4 q2 = restrict_pol(e.q1, r1);
                    std::cout << "NOTE: Claim 3B rep=0x" << std::hex << w << " w2=0x" << r1 << std::dec
                              << " q2 dp=" << run_dp(q2, {}).lb << "\n";
                    assert(false);
                }
            }
        }
        claim3B.push_back(std::move(e));
    }
    std::cout << "Claim 3B built for all 11 reps: ";
    for (auto &e : claim3B) std::cout << "(0x" << std::hex << e.rep << std::dec << ":k" << e.kind << ") ";
    std::cout << "\n";

    // Build Claim 1 for all 9 non-{0x6, 0x40} reps!
    struct Claim1Entry {
        int rid;
        uint16_t rep;
        Pol4 q1;
        bool is_d0;
        Cert4O cert; // if is_d0
        std::vector<uint32_t> route1; // length 512 if !is_d0: 0 or ((d2id+1)<<11) | csid
        struct SurvPlane { uint16_t u, v; bool is_splane; Cert4O cert; };
        std::vector<SurvPlane> planes;
    };
    std::vector<Claim1Entry> claim1;
    std::set<Plane2> chosen_d1;
    for (auto &de : d2Entries) if (!de.is_d0) chosen_d1.insert({de.a, de.b, static_cast<uint16_t>(de.a ^ de.b)});

    for (int rid = 0; rid < (int)reps1.size(); ++rid) {
        uint16_t w = reps1[rid];
        if (w == 0x6 || w == 0x40) continue;
        Claim1Entry e; e.rid = rid; e.rep = w; e.q1 = restrict_pol(base, w);
        auto dp1 = run_dp(e.q1, {});
        if (dp1.lb >= 7) {
            e.is_d0 = true;
            e.cert = build_cert(e.q1, {}, dp1, {1, 2, 4, 8}, 7);
            claim1.push_back(std::move(e));
            continue;
        }
        e.is_d0 = false;
        e.route1.assign(512, 0);
        uint16_t s1 = restrict_form(10, w, 0x6), s2 = restrict_form(10, w, 0xb), s3 = s1 ^ s2;
        std::vector<int> k(512, 0);
        std::vector<Plane2> plOf(512);
        std::vector<int> sidOf(512, -1);
        for (int w2 = 1; w2 < 512; ++w2) {
            plOf[w2] = canon_plane2(w, lift_form(10, w, (uint16_t)w2), sidOf[w2]);
            int st = is_d1(plOf[w2]);
            if (st == 2) {
                int id2 = get_or_add_d2(plOf[w2], true);
                int csid = useSym(sidOf[w2]);
                k[w2] = 1; e.route1[w2] = ((uint32_t)(id2 + 1) << 11) | (uint32_t)csid;
            } else if (chosen_d1.count(plOf[w2])) {
                int id2 = get_or_add_d2(plOf[w2], false);
                int csid = useSym(sidOf[w2]);
                k[w2] = 1; e.route1[w2] = ((uint32_t)(id2 + 1) << 11) | (uint32_t)csid;
            }
        }
        while (true) {
            std::map<Plane2, int> hits; int nfail = 0;
            for (int u = 1; u < 512; ++u) if (!k[u])
                for (int v = u+1; v < 512; ++v) {
                    int uv = u ^ v;
                    if (uv <= v || k[v] || k[uv]) continue;
                    if ((u==s1||u==s2||u==s3) && (v==s1||v==s2||v==s3)) continue;
                    if (run_dp(e.q1, {(uint16_t)u, (uint16_t)v}).lb >= 6) continue;
                    nfail++;
                    std::set<Plane2> cands;
                    for (int x : {u, v, uv}) if (is_d1(plOf[x]) == 1) cands.insert(plOf[x]);
                    assert(!cands.empty());
                    for (auto &c : cands) hits[c]++;
                }
            if (nfail == 0) break;
            Plane2 bestP; int bestCnt = -1;
            for (auto &[p, cnt] : hits) if (cnt > bestCnt) { bestCnt = cnt; bestP = p; }
            chosen_d1.insert(bestP);
            int id2 = get_or_add_d2(bestP, false);
            for (int w2 = 1; w2 < 512; ++w2) if (plOf[w2] == bestP) {
                int csid = useSym(sidOf[w2]);
                k[w2] = 1; e.route1[w2] = ((uint32_t)(id2 + 1) << 11) | (uint32_t)csid;
            }
        }
        for (int u = 1; u < 512; ++u) if (!k[u])
            for (int v = u+1; v < 512; ++v) {
                int uv = u ^ v;
                if (uv <= v || k[v] || k[uv]) continue;
                Claim1Entry::SurvPlane sp;
                sp.u = (uint16_t)u; sp.v = (uint16_t)v;
                if ((u==s1||u==s2||u==s3) && (v==s1||v==s2||v==s3)) {
                    sp.is_splane = true;
                } else {
                    sp.is_splane = false;
                    auto dp = run_dp(e.q1, {(uint16_t)u, (uint16_t)v});
                    assert(dp.lb >= 6);
                    sp.cert = build_cert(e.q1, {(uint16_t)u, (uint16_t)v}, dp, {1, 2, 4, 8}, 6);
                }
                e.planes.push_back(std::move(sp));
            }
        claim1.push_back(std::move(e));
    }

    // 3. Level-2 -> Level-3 routes + d3Entries (for all !is_d0 in d2Entries!)
    std::map<Plane3, int> d3IdMap;
    struct D3Entry {
        uint16_t a, b, c; // canonical 10-bit independent basis of 3-plane!
        uint16_t b9, c8;
        Pol4 q1, q2, q3;
        Cert4O cert;
    };
    std::vector<D3Entry> d3Entries;
    auto get_or_add_d3 = [&](const Plane3 &pl3) -> int {
        auto it = d3IdMap.find(pl3);
        if (it != d3IdMap.end()) return it->second;
        int id = (int)d3Entries.size();
        d3IdMap[pl3] = id;
        D3Entry e;
        // Pick 3 independent basis elements from sorted 7-element non-zero span pl3:
        e.a = pl3[0]; e.b = pl3[1];
        uint16_t ab = e.a ^ e.b;
        e.c = 0;
        for (uint16_t x : pl3) if (x != e.a && x != e.b && x != ab) { e.c = x; break; }
        assert(e.c != 0);
        e.b9 = restrict_form(10, e.a, e.b);
        e.c8 = restrict_form(9, e.b9, restrict_form(10, e.a, e.c));
        assert(e.b9 != 0 && e.c8 != 0);
        e.q1 = restrict_pol(base, e.a);
        e.q2 = restrict_pol(e.q1, e.b9);
        e.q3 = restrict_pol(e.q2, e.c8);
        auto dp = run_dp(e.q3, {});
        assert(dp.lb >= 5);
        e.cert = build_cert(e.q3, {}, dp, {1, 2, 4, 8}, 5);
        d3Entries.push_back(std::move(e));
        return id;
    };

    int num_d1_2planes = 0;
    for (auto &de : d2Entries) {
        if (de.is_d0) continue;
        num_d1_2planes++;
        de.route2.assign(256, 0);
        std::vector<int> k(256, 0);
        for (int w3 = 1; w3 < 256; ++w3) {
            if (run_dp(restrict_pol(de.q2, (uint16_t)w3), {}).lb < 5) continue;
            uint16_t w3_10 = lift_form(10, de.a, lift_form(9, de.b9, (uint16_t)w3));
            int fsid = -1;
            Plane3 pl3 = canon_plane3(de.a, de.b, w3_10, fsid);
            int id3 = get_or_add_d3(pl3);
            int csid = useSym(fsid);
            k[w3] = 1;
            de.route2[w3] = ((uint32_t)(id3 + 1) << 11) | (uint32_t)csid;
        }
        // Handle any surviving 2-planes on q2 (via dp>=5 or peelRestrict>=4)!
        for (int u = 1; u < 256; ++u) if (!k[u])
            for (int v = u+1; v < 256; ++v) {
                int uv = u ^ v;
                if (uv <= v || k[v] || k[uv]) continue;
                D2SurvPlane sp; sp.u = (uint16_t)u; sp.v = (uint16_t)v;
                auto dpp = run_dp(de.q2, {(uint16_t)u, (uint16_t)v});
                if (dpp.lb >= 5) {
                    sp.is_pr = false;
                    sp.cert = build_cert(de.q2, {(uint16_t)u, (uint16_t)v}, dpp, {1, 2, 4, 8}, 5);
                } else {
                    sp.is_pr = true;
                    bool ok = peel_restrict_find(de.q2, (uint16_t)u, (uint16_t)v, 4, sp.pr_d, sp.pr_w, sp.pr_cm);
                    assert(ok);
                    sp.pr_q = restrict_pol(de.q2, sp.pr_w);
                    auto dpq = run_dp(sp.pr_q, {});
                    assert(dpq.lb >= 4);
                    sp.cert = build_cert(sp.pr_q, {}, dpq, {1, 2, 4, 8}, 4);
                }
                de.planes2.push_back(std::move(sp));
            }
    }

    // Claim 2 & Claim 3A
    auto dpX = run_dp(base, {0x40, 0x80}); assert(dpX.lb >= 7);
    Cert4O certX = build_cert(base, {0x40, 0x80}, dpX, {1, 2, 4, 8}, 7);
    auto dpBase = run_dp(base, {}); assert(dpBase.lb >= 7);
    Cert4O certBase = build_cert(base, {}, dpBase, {1, 2, 4, 8}, 7);

    std::cout << "=== O07 COMPRESSED CERTIFICATE SUMMARY ===\n";
    std::cout << "  Used symmetries: " << usedSyms.size() << " / 1728\n";
    std::cout << "  Level-1 reps: " << reps1.size() << " (Claim 1: " << claim1.size() << ", Claim 3B: " << claim3B.size() << ")\n";
    std::cout << "  Level-2 orbits: " << d2Entries.size() << " (d0=" << (d2Entries.size()-num_d1_2planes)
              << ", d1=" << num_d1_2planes << ")\n";
    std::cout << "  Level-3 orbits: " << d3Entries.size() << "\n";

    if (cert_path.empty()) return 0;

    // Emit O07ColCert.lean
    {
        std::ofstream os(cert_path);
        os << "import PolarOracleEngine\n\n";
        os << "/-! Auto-generated 1728-symmetry-compressed certificate for the O07 (F_4) space\n";
        os << "    `L = span(I, C)`, proving exact unrestricted multiplicative complexity 8.\n";
        os << "    Generated by `experiments/o07_col_cert.cpp`. -/\n\n";
        os << "namespace BeyondStrassen.O07ColCert\n\n";
        os << "open BeyondStrassen.SharedTraceColCert\n";
        os << "open BeyondStrassen.PolarOracleEngine\n\n";

        os << "def o07Pol : Pol4Data := "; emit_pol(os, base); os << "\n";
        os << "def certO07Base : Cert4O := "; emit_cert(os, certBase); os << "\n";
        os << "def certO07XPlane : Cert4O := "; emit_cert(os, certX); os << "\n\n";

        os << "def numUsedSyms : Nat := " << usedSyms.size() << "\n";
        os << "def numD2Orbs : Nat := " << d2Entries.size() << "\n";
        os << "def numD3Orbs : Nat := " << d3Entries.size() << "\n\n";

        // 5 generators: PolSym (rows, m0, m1, m2, m3)
        os << "structure PolSym where\n";
        os << "  rows : List Nat\n  m0 : Nat\n  m1 : Nat\n  m2 : Nat\n  m3 : Nat\n\n";
        for (size_t i = 0; i < gens.size(); ++i) {
            const auto &g = gens[i];
            os << "def gen" << i << " : PolSym := ⟨[";
            for (int r = 0; r < 10; ++r) { if (r) os << ","; os << g.rows[r]; }
            os << "]," << (int)g.outM[0] << "," << (int)g.outM[1] << "," << (int)g.outM[2] << "," << (int)g.outM[3] << "⟩\n";
        }
        os << "\ndef getGen (i : Nat) : PolSym :=\n";
        emit_bin_dispatch(os, "gen", 0, (int)gens.size(), 2);
        os << "\n";

        // Parent-closed BFS tree of used symmetries!
        os << "structure SymNode where\n";
        os << "  parent : Nat\n  genIdx : Nat\n  rows : List Nat\n\n";
        for (size_t i = 0; i < usedSyms.size(); ++i) {
            const auto &s = syms[usedSyms[i]];
            int cp = (s.parent >= 0) ? compactSymId.at(s.parent) : 0;
            os << "def sym" << i << " : SymNode := ⟨" << cp << "," << s.genIdx << ",[";
            for (int r = 0; r < 10; ++r) { if (r) os << ","; os << s.rows[r]; }
            os << "]⟩\n";
        }
        os << "\ndef getSym (i : Nat) : SymNode :=\n";
        emit_bin_dispatch(os, "sym", 0, (int)usedSyms.size(), 2);
        os << "\n";

        // Level-1 reps + orb1Tree (packed (rid << 11) | csid)
        os << "def reps1 : List Nat := [";
        for (size_t i = 0; i < reps1.size(); ++i) { if (i) os << ","; os << reps1[i]; }
        os << "]\n";
        std::vector<uint32_t> orb1Vals(1024, 0);
        for (int w = 1; w < 1024; ++w) orb1Vals[w] = ((uint32_t)rep1Of[w] << 11) | (uint32_t)sym1Of[w];
        os << "def orb1Tree : NatTree := "; emit_nattree(os, orb1Vals, 0, 1024); os << "\n\n";

        // Level-3 entries: (a, b, c, b9, c8, q1, q2, q3, cert)
        os << "structure D3Entry where\n";
        os << "  a : Nat\n  b : Nat\n  c : Nat\n  b9 : Nat\n  c8 : Nat\n";
        os << "  q1 : Pol4Data\n  q2 : Pol4Data\n  q3 : Pol4Data\n  cert : Cert4O\n\n";
        for (size_t i = 0; i < d3Entries.size(); ++i) {
            const auto &e = d3Entries[i];
            os << "def d3_" << i << " : D3Entry := ⟨" << e.a << "," << e.b << "," << e.c << "," << e.b9 << "," << e.c8 << ",";
            emit_pol(os, e.q1); os << ","; emit_pol(os, e.q2); os << ","; emit_pol(os, e.q3); os << ",";
            emit_cert(os, e.cert); os << "⟩\n";
        }
        os << "\ndef getD3 (i : Nat) : D3Entry :=\n";
        emit_bin_dispatch(os, "d3_", 0, (int)d3Entries.size(), 2);
        os << "\n";

        // Level-2 entries
        os << "structure D2SurvPlane where\n";
        os << "  u : Nat\n  v : Nat\n  isPR : Bool\n  cert : Cert4O\n";
        os << "  prD : Nat\n  prW : Nat\n  prCm : Nat\n  prQ : Pol4Data\n\n";
        os << "structure D2Entry where\n";
        os << "  a : Nat\n  b : Nat\n  b9 : Nat\n";
        os << "  q1 : Pol4Data\n  q2 : Pol4Data\n";
        os << "  isD0 : Bool\n  cert : Cert4O\n  route2 : NatTree\n  planes2 : List D2SurvPlane\n\n";
        for (size_t i = 0; i < d2Entries.size(); ++i) {
            const auto &e = d2Entries[i];
            os << "def d2_" << i << " : D2Entry := ⟨" << e.a << "," << e.b << "," << e.b9 << ",";
            emit_pol(os, e.q1); os << ","; emit_pol(os, e.q2); os << ","
               << (e.is_d0 ? "true" : "false") << ",";
            if (e.is_d0) { emit_cert(os, e.cert); os << ",.leaf 0,[]"; }
            else {
                os << ".zero,"; emit_nattree(os, e.route2, 0, 256); os << ",[";
                for (size_t j = 0; j < e.planes2.size(); ++j) {
                    if (j) os << ",";
                    const auto &p = e.planes2[j];
                    os << "⟨" << p.u << "," << p.v << "," << (p.is_pr ? "true" : "false") << ",";
                    emit_cert(os, p.cert); os << "," << p.pr_d << "," << p.pr_w << "," << p.pr_cm << ",";
                    if (p.is_pr) emit_pol(os, p.pr_q); else os << "⟨[],[],[],[]⟩";
                    os << "⟩";
                }
                os << "]";
            }
            os << "⟩\n";
        }
        os << "\ndef getD2 (i : Nat) : D2Entry :=\n";
        emit_bin_dispatch(os, "d2_", 0, (int)d2Entries.size(), 2);
        os << "\n";

        // Claim 1 entries (9 entries)
        os << "structure Claim1Entry where\n";
        os << "  rid : Nat\n  rep : Nat\n  q1 : Pol4Data\n  isD0 : Bool\n  cert : Cert4O\n";
        os << "  route1 : NatTree\n  planes : List (Nat × Nat × Bool × Cert4O)\n\n";
        for (size_t i = 0; i < claim1.size(); ++i) {
            const auto &e = claim1[i];
            os << "def c1_" << i << " : Claim1Entry := ⟨" << e.rid << "," << e.rep << ",";
            emit_pol(os, e.q1); os << "," << (e.is_d0 ? "true" : "false") << ",";
            if (e.is_d0) { emit_cert(os, e.cert); os << ",.leaf 0,[]"; }
            else {
                os << ".zero,"; emit_nattree(os, e.route1, 0, 512); os << ",[";
                for (size_t j = 0; j < e.planes.size(); ++j) {
                    if (j) os << ",";
                    const auto &p = e.planes[j];
                    os << "(" << p.u << "," << p.v << "," << (p.is_splane ? "true" : "false") << ",";
                    if (p.is_splane) os << ".zero"; else emit_cert(os, p.cert);
                    os << ")";
                }
                os << "]";
            }
            os << "⟩\n";
        }
        os << "def claim1List : List Claim1Entry := [";
        for (size_t i = 0; i < claim1.size(); ++i) { if (i) os << ","; os << "c1_" << i; }
        os << "]\n\n";

        // Claim 3B entries (11 entries)
        os << "structure Claim3BEntry where\n";
        os << "  rid : Nat\n  rep : Nat\n  q1 : Pol4Data\n  kind : Nat\n  cert : Cert4O\n";
        os << "  prD : Nat\n  prW : Nat\n  prCm : Nat\n  prQ : Pol4Data\n";
        os << "  colW2 : Nat\n  colD2Id : Nat\n  colSym : Nat\n\n";
        for (size_t i = 0; i < claim3B.size(); ++i) {
            const auto &e = claim3B[i];
            os << "def c3b_" << i << " : Claim3BEntry := ⟨" << e.rid << "," << e.rep << ",";
            emit_pol(os, e.q1); os << "," << e.kind << ",";
            if (e.kind == 0 || e.kind == 2) emit_cert(os, e.cert); else os << ".zero";
            os << "," << e.pr_d << "," << e.pr_w << "," << e.pr_cm << ",";
            if (e.kind == 2) emit_pol(os, e.pr_q); else os << "⟨[],[],[],[]⟩";
            os << "," << e.col_w2 << "," << (e.col_d2id >= 0 ? e.col_d2id : 0) << "," << (e.col_csid >= 0 ? e.col_csid : 0) << "⟩\n";
        }
        os << "def claim3BList : List Claim3BEntry := [";
        for (size_t i = 0; i < claim3B.size(); ++i) { if (i) os << ","; os << "c3b_" << i; }
        os << "]\n\n";

        os << "end BeyondStrassen.O07ColCert\n";
        std::cout << "Wrote " << cert_path << "\n";
    }

    // Emit O07ColCheck.lean (pure-kernel rfl checkers!)
    if (!check_path.empty()) {
        std::ofstream os(check_path);
        os << "import O07ColCert\n\n";
        os << "/-! Pure-kernel `rfl` verification of the 1728-symmetry-compressed O07 certificate.\n";
        os << "    Generated by `experiments/o07_col_cert.cpp`. -/\n\n";
        os << "namespace BeyondStrassen.O07ColCheck\n\n";
        os << "open BeyondStrassen.SharedTraceColCert\n";
        os << "open BeyondStrassen.SharedTraceColCheck\n";
        os << "open BeyondStrassen.PolarOracleEngine\n";
        os << "open BeyondStrassen.O07ColCert\n\n";

        os << "def treeLookup (t : NatTree) (depth idx : Nat) : Nat :=\n";
        os << "  match depth, t with\n";
        os << "  | 0, .leaf v => v\n";
        os << "  | d + 1, .node l r =>\n";
        os << "    let half := pow2 d\n";
        os << "    if idx < half then treeLookup l d idx else treeLookup r d (idx - half)\n";
        os << "  | _, _ => 0\n\n";

        os << "def inSpan2 (a b x : Nat) : Bool :=\n";
        os << "  (x == a) || (x == b) || (x == xor11 a b)\n\n";

        os << "def inSpan3 (a b c x : Nat) : Bool :=\n";
        os << "  let ab := xor11 a b\n";
        os << "  (x == a) || (x == b) || (x == ab) || (x == c) || (x == xor11 a c) || (x == xor11 b c) || (x == xor11 ab c)\n\n";

        os << "def liftFormAux (piv f : Nat) : Nat → Nat → Nat → Nat → Nat\n";
        os << "  | 0, _, _, acc => acc\n";
        os << "  | rem + 1, i, ci, acc =>\n";
        os << "    if i == piv then liftFormAux piv f rem (i + 1) ci acc\n";
        os << "    else liftFormAux piv f rem (i + 1) (ci + 1) (if bit11 f ci then acc + pow2 i else acc)\n\n";

        os << "def liftForm (n w f : Nat) : Nat := liftFormAux (ctz11 w) f n 0 0 0\n\n";

        os << "def checkPeelRestrict (n : Nat) (P : Pol4Data) (u v d w cm : Nat) : Bool :=\n";
        os << "  !dot11 u d && !dot11 v d &&\n";
        os << "  checkPolRowEq n P 0 d (if b0 cm then w else 0) &&\n";
        os << "  checkPolRowEq n P 1 d (if b1 cm then w else 0) &&\n";
        os << "  checkPolRowEq n P 2 d (if b2 cm then w else 0) &&\n";
        os << "  checkPolRowEq n P 3 d (if b3 cm then w else 0)\n\n";

        os << "def checkRangeBin (P : Nat → Bool) (lo hi : Nat) : Nat → Bool\n";
        os << "  | 0 => if lo < hi then P lo else true\n";
        os << "  | fuel + 1 =>\n";
        os << "    if hi <= lo then true\n";
        os << "    else if lo + 1 == hi then P lo\n";
        os << "    else\n";
        os << "      let mid := (lo + hi) / 2\n";
        os << "      checkRangeBin P lo mid fuel && checkRangeBin P mid hi fuel\n\n";

        os << "theorem checkRangeBin_sound (P : Nat → Bool) (fuel lo hi i : Nat)\n";
        os << "    (hf : hi - lo ≤ pow2 fuel) (h : checkRangeBin P lo hi fuel = true)\n";
        os << "    (h1 : lo ≤ i) (h2 : i < hi) : P i = true := by\n";
        os << "  induction fuel generalizing lo hi with\n";
        os << "  | zero =>\n";
        os << "    have hle : hi - lo ≤ 1 := by simpa [pow2] using hf\n";
        os << "    have hlt : lo < hi := by omega\n";
        os << "    have heq : i = lo := by omega\n";
        os << "    subst heq; simpa [checkRangeBin, hlt] using h\n";
        os << "  | succ d ih =>\n";
        os << "    unfold checkRangeBin at h\n";
        os << "    have hnotle : ¬ (hi ≤ lo) := by omega\n";
        os << "    simp only [hnotle, ↓reduceIte] at h\n";
        os << "    by_cases heq1 : lo + 1 = hi\n";
        os << "    · simp only [heq1, beq_self_eq_true, ↓reduceIte] at h\n";
        os << "      have : i = lo := by omega\n";
        os << "      subst this; exact h\n";
        os << "    · have hne1 : (lo + 1 == hi) = false := beq_eq_false_iff_ne.mpr heq1\n";
        os << "      simp only [hne1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h\n";
        os << "      have hp2 : pow2 (d + 1) = 2 * pow2 d := by\n";
        os << "        rw [PolarOracleEngine.pow2_eq, PolarOracleEngine.pow2_eq, Nat.pow_succ]; omega\n";
        os << "      rw [hp2] at hf\n";
        os << "      by_cases hlt : i < (lo + hi) / 2\n";
        os << "      · exact ih lo ((lo + hi) / 2) (by omega) h.1 h1 hlt\n";
        os << "      · exact ih ((lo + hi) / 2) hi (by omega) h.2 (by omega) h2\n\n";

        os << "def idRows10 : List Nat := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]\n\n";

        os << "def checkGenSPlane (i : Nat) : Bool :=\n";
        os << "  let s := getGen i\n";
        os << "  checkPolSym 10 o07Pol s.rows s.m0 s.m1 s.m2 s.m3 &&\n";
        os << "  let a := actMat s.rows 6\n";
        os << "  let b := actMat s.rows 11\n";
        os << "  inSpan2 6 11 a && inSpan2 6 11 b && (a != b)\n\n";

        os << "def checkSymNode (i : Nat) : Bool :=\n";
        os << "  let s := getSym i\n";
        os << "  if i == 0 then s.rows == idRows10\n";
        os << "  else (s.parent < i) && (s.genIdx < 5) &&\n";
        os << "       (s.rows == (getSym s.parent).rows.map (actMat (getGen s.genIdx).rows))\n\n";

        os << "def checkOrb1Entry (w : Nat) : Bool :=\n";
        os << "  let packed := treeLookup orb1Tree 10 w\n";
        os << "  let rid := packed / 2048\n";
        os << "  let sid := packed % 2048\n";
        os << "  let rep := reps1.getD rid 0\n";
        os << "  (rid < 11) && (sid < numUsedSyms) && (actMat (getSym sid).rows w == rep)\n\n";

        os << "def checkD3Entry (i : Nat) : Bool :=\n";
        os << "  let e := getD3 i\n";
        os << "  (0 < e.a) && (e.a < 1024) && (0 < e.b) && (e.b < 1024) && (0 < e.c) && (e.c < 1024) &&\n";
        os << "  (e.b9 == restrictForm 10 e.a e.b) && (0 < e.b9) && (e.b9 < 512) &&\n";
        os << "  (e.c8 == restrictForm 9 e.b9 (restrictForm 10 e.a e.c)) && (0 < e.c8) && (e.c8 < 256) &&\n";
        os << "  checkRestrictPol 10 o07Pol e.q1 e.a &&\n";
        os << "  checkRestrictPol 9 e.q1 e.q2 e.b9 &&\n";
        os << "  checkRestrictPol 8 e.q2 e.q3 e.c8 &&\n";
        os << "  (certOBound e.cert == 5) && checkCert4O 7 e.q3 [] 4 [1, 2, 4, 8] e.cert\n\n";

        os << "def checkRoute2Norm (a b b9 : Nat) (rt : NatTree) (w : Nat) : Bool :=\n";
        os << "  let pk := treeLookup rt 8 w\n";
        os << "  if pk == 0 then true else\n";
        os << "    let id3 := pk / 2048 - 1\n";
        os << "    let sid := pk % 2048\n";
        os << "    let d3 := getD3 id3\n";
        os << "    let s := getSym sid\n";
        os << "    let w10 := liftForm 10 a (liftForm 9 b9 w)\n";
        os << "    let ma := actMat s.rows a\n";
        os << "    let mb := actMat s.rows b\n";
        os << "    let mw := actMat s.rows w10\n";
        os << "    (id3 < numD3Orbs) && (sid < numUsedSyms) &&\n";
        os << "    inSpan3 d3.a d3.b d3.c ma && inSpan3 d3.a d3.b d3.c mb && inSpan3 d3.a d3.b d3.c mw &&\n";
        os << "    (ma != mb) && (mw != ma) && (mw != mb) && (mw != xor11 ma mb)\n\n";

        os << "def hasPlane2 (ps : List D2SurvPlane) (u v : Nat) : Bool :=\n";
        os << "  ps.any (fun p => (p.u == u) && (p.v == v))\n\n";

        os << "def checkRoute2PlaneRow (rt : NatTree) (ps : List D2SurvPlane) (u : Nat) : Bool :=\n";
        os << "  if treeLookup rt 8 u == 0 then\n";
        os << "    checkRangeBin (fun v =>\n";
        os << "      let uv := xor11 u v\n";
        os << "      if (v < uv) && (treeLookup rt 8 v == 0) && (treeLookup rt 8 uv == 0) then hasPlane2 ps u v else true)\n";
        os << "      (u + 1) 256 8\n";
        os << "  else true\n\n";

        os << "def checkD2Entry (i : Nat) : Bool :=\n";
        os << "  let e := getD2 i\n";
        os << "  (0 < e.a) && (e.a < 1024) && (0 < e.b) && (e.b < 1024) &&\n";
        os << "  (e.b9 == restrictForm 10 e.a e.b) && (0 < e.b9) && (e.b9 < 512) &&\n";
        os << "  checkRestrictPol 10 o07Pol e.q1 e.a &&\n";
        os << "  checkRestrictPol 9 e.q1 e.q2 e.b9 &&\n";
        os << "  if e.isD0 then\n";
        os << "    (certOBound e.cert == 6) && checkCert4O 8 e.q2 [] 4 [1, 2, 4, 8] e.cert\n";
        os << "  else\n";
        os << "    checkRangeBin (checkRoute2Norm e.a e.b e.b9 e.route2) 1 256 8 &&\n";
        os << "    checkRangeBin (checkRoute2PlaneRow e.route2 e.planes2) 1 256 8 &&\n";
        os << "    e.planes2.all (fun p =>\n";
        os << "      (0 < p.u) && (p.u < 256) && (0 < p.v) && (p.v < 256) && (p.u != p.v) &&\n";
        os << "      if p.isPR then\n";
        os << "        (0 < p.prW) && (p.prW < 256) && inSpan2 p.u p.v p.prW &&\n";
        os << "        (0 < p.prD) && (p.prD < 256) && (0 < p.prCm) && (p.prCm < 16) &&\n";
        os << "        checkPeelRestrict 8 e.q2 p.u p.v p.prD p.prW p.prCm &&\n";
        os << "        checkRestrictPol 8 e.q2 p.prQ p.prW &&\n";
        os << "        (certOBound p.cert == 4) && checkCert4O 7 p.prQ [] 4 [1, 2, 4, 8] p.cert\n";
        os << "      else\n";
        os << "        (certOBound p.cert == 5) && checkCert4O 8 e.q2 [p.u, p.v] 4 [1, 2, 4, 8] p.cert)\n\n";

        os << "def checkRoute1Norm (rep : Nat) (rt : NatTree) (w : Nat) : Bool :=\n";
        os << "  let pk := treeLookup rt 9 w\n";
        os << "  if pk == 0 then true else\n";
        os << "    let id2 := pk / 2048 - 1\n";
        os << "    let sid := pk % 2048\n";
        os << "    let d2 := getD2 id2\n";
        os << "    let s := getSym sid\n";
        os << "    let w10 := liftForm 10 rep w\n";
        os << "    let mr := actMat s.rows rep\n";
        os << "    let mw := actMat s.rows w10\n";
        os << "    (id2 < numD2Orbs) && (sid < numUsedSyms) &&\n";
        os << "    inSpan2 d2.a d2.b mr && inSpan2 d2.a d2.b mw && (mr != mw)\n\n";

        os << "def hasPlane (ps : List (Nat × Nat × Bool × Cert4O)) (u v : Nat) : Bool :=\n";
        os << "  ps.any (fun p => (p.1 == u) && (p.2.1 == v))\n\n";

        os << "def checkRoute1PlaneRow (rt : NatTree) (ps : List (Nat × Nat × Bool × Cert4O)) (u : Nat) : Bool :=\n";
        os << "  if treeLookup rt 9 u == 0 then\n";
        os << "    checkRangeBin (fun v =>\n";
        os << "      let uv := xor11 u v\n";
        os << "      if (v < uv) && (treeLookup rt 9 v == 0) && (treeLookup rt 9 uv == 0) then hasPlane ps u v else true)\n";
        os << "      (u + 1) 512 9\n";
        os << "  else true\n\n";

        os << "def checkClaim1Entry (e : Claim1Entry) : Bool :=\n";
        os << "  (e.rid < 11) && (reps1.getD e.rid 0 == e.rep) && (0 < e.rep) && (e.rep < 1024) &&\n";
        os << "  checkRestrictPol 10 o07Pol e.q1 e.rep &&\n";
        os << "  if e.isD0 then\n";
        os << "    (certOBound e.cert == 7) && checkCert4O 9 e.q1 [] 4 [1, 2, 4, 8] e.cert\n";
        os << "  else\n";
        os << "    let s1 := restrictForm 10 e.rep 6\n";
        os << "    let s2 := restrictForm 10 e.rep 11\n";
        os << "    checkRangeBin (checkRoute1Norm e.rep e.route1) 1 512 9 &&\n";
        os << "    checkRangeBin (checkRoute1PlaneRow e.route1 e.planes) 1 512 9 &&\n";
        os << "    e.planes.all (fun p =>\n";
        os << "      let (u, v, isS, c) := p\n";
        os << "      (0 < u) && (u < 512) && (0 < v) && (v < 512) && (u != v) &&\n";
        os << "      if isS then inSpan2 s1 s2 u && inSpan2 s1 s2 v\n";
        os << "      else (certOBound c == 6) && checkCert4O 9 e.q1 [u, v] 4 [1, 2, 4, 8] c)\n\n";

        os << "def checkClaim3BEntry (e : Claim3BEntry) : Bool :=\n";
        os << "  (e.rid < 11) && (reps1.getD e.rid 0 == e.rep) && (0 < e.rep) && (e.rep < 1024) &&\n";
        os << "  checkRestrictPol 10 o07Pol e.q1 e.rep &&\n";
        os << "  let r1 := restrictForm 10 e.rep 6\n";
        os << "  let r2 := restrictForm 10 e.rep 11\n";
        os << "  if e.kind == 0 then\n";
        os << "    let pf := if (r1 != 0) && (r2 != 0) && (r1 != r2) then [r1, r2] else []\n";
        os << "    (certOBound e.cert == 6) && checkCert4O 9 e.q1 pf 4 [1, 2, 4, 8] e.cert\n";
        os << "  else if e.kind == 1 then\n";
        os << "    e.rep == 64\n";
        os << "  else if e.kind == 2 then\n";
        os << "    (0 < e.prW) && (e.prW < 512) && inSpan2 r1 r2 e.prW &&\n";
        os << "    (0 < e.prD) && (e.prD < 512) && (0 < e.prCm) && (e.prCm < 16) &&\n";
        os << "    checkPeelRestrict 9 e.q1 r1 r2 e.prD e.prW e.prCm &&\n";
        os << "    checkRestrictPol 9 e.q1 e.prQ e.prW &&\n";
        os << "    (certOBound e.cert == 5) && checkCert4O 8 e.prQ [] 4 [1, 2, 4, 8] e.cert\n";
        os << "  else if e.kind == 3 then\n";
        os << "    let d2 := getD2 e.colD2Id\n";
        os << "    let s := getSym e.colSym\n";
        os << "    let w10 := liftForm 10 e.rep e.colW2\n";
        os << "    let mr := actMat s.rows e.rep\n";
        os << "    let mw := actMat s.rows w10\n";
        os << "    (0 < e.colW2) && (e.colW2 < 512) && inSpan2 r1 r2 e.colW2 &&\n";
        os << "    (e.colD2Id < numD2Orbs) && (e.colSym < numUsedSyms) &&\n";
        os << "    inSpan2 d2.a d2.b mr && inSpan2 d2.a d2.b mw && (mr != mw)\n";
        os << "  else false\n\n";

        os << "theorem o07Base_ok : certOBound certO07Base = 7 ∧ checkCert4O 10 o07Pol [] 4 [1, 2, 4, 8] certO07Base = true := ⟨rfl, rfl⟩\n";
        os << "theorem o07XPlane_ok : certOBound certO07XPlane = 7 ∧ checkCert4O 10 o07Pol [64, 128] 4 [1, 2, 4, 8] certO07XPlane = true := ⟨rfl, rfl⟩\n\n";

        os << "theorem gens_ok : checkRangeBin checkGenSPlane 0 5 3 = true := rfl\n\n";

        int nS = (int)usedSyms.size();
        int stepS = 128;
        for (int lo = 0; lo < nS; lo += stepS) {
            int hi = std::min(nS, lo + stepS);
            os << "theorem syms_ok_" << lo << " : checkRangeBin checkSymNode " << lo << " " << hi << " 7 = true := rfl\n";
        }
        os << "theorem orb1_ok : checkRangeBin checkOrb1Entry 1 1024 10 = true := rfl\n\n";

        int nD3 = (int)d3Entries.size();
        int step3 = 64;
        for (int lo = 0; lo < nD3; lo += step3) {
            int hi = std::min(nD3, lo + step3);
            os << "theorem d3_ok_" << lo << " : checkRangeBin checkD3Entry " << lo << " " << hi << " 6 = true := rfl\n";
        }
        os << "\n";

        int nD2 = (int)d2Entries.size();
        // Emit each d1 entry individually (keeps every theorem comfortably under 200k heartbeats),
        // and group contiguous d0 entries in chunks of up to 16!
        std::vector<std::pair<int, int>> d2Chunks;
        {
            int i = 0;
            while (i < nD2) {
                if (!d2Entries[i].is_d0) {
                    d2Chunks.push_back({i, i + 1});
                    i++;
                } else {
                    int j = i;
                    while (j < nD2 && d2Entries[j].is_d0 && j - i < 16) j++;
                    d2Chunks.push_back({i, j});
                    i = j;
                }
            }
        }
        for (auto [lo, hi] : d2Chunks) {
            os << "theorem d2_ok_" << lo << " : checkRangeBin checkD2Entry " << lo << " " << hi << " 4 = true := rfl\n";
        }
        os << "\n";

        for (size_t i = 0; i < claim1.size(); ++i) {
            os << "theorem c1_ok_" << i << " : checkClaim1Entry c1_" << i << " = true := rfl\n";
        }
        os << "\n";
        for (size_t i = 0; i < claim3B.size(); ++i) {
            os << "theorem c3b_ok_" << i << " : checkClaim3BEntry c3b_" << i << " = true := rfl\n";
        }
        os << "\n";

        os << "theorem allGens_ok : ∀ i < 5, checkGenSPlane i = true := fun i hi =>\n";
        os << "  checkRangeBin_sound checkGenSPlane 3 0 5 i (by decide) gens_ok (Nat.zero_le i) hi\n\n";

        os << "theorem allSyms_ok : ∀ i < numUsedSyms, checkSymNode i = true := by\n";
        os << "  intro i hi\n";
        {
            for (int lo = 0; lo < nS; lo += stepS) {
                int hi = std::min(nS, lo + stepS);
                if (hi < nS) {
                    os << "  if h" << lo << " : i < " << hi << " then\n";
                    os << "    exact checkRangeBin_sound checkSymNode 7 " << lo << " " << hi << " i (by decide) syms_ok_" << lo << " (by omega) h" << lo << "\n";
                    os << "  else\n";
                } else {
                    os << "  exact checkRangeBin_sound checkSymNode 7 " << lo << " " << hi << " i (by decide) syms_ok_" << lo << " (by omega) hi\n";
                }
            }
            os << "\n";
        }

        os << "theorem allOrb1_ok : ∀ w, 1 ≤ w → w < 1024 → checkOrb1Entry w = true := fun w h1 h2 =>\n";
        os << "  checkRangeBin_sound checkOrb1Entry 10 1 1024 w (by decide) orb1_ok h1 h2\n\n";

        os << "theorem allD3_ok : ∀ i < numD3Orbs, checkD3Entry i = true := by\n";
        os << "  intro i hi\n";
        {
            for (int lo = 0; lo < nD3; lo += step3) {
                int hi = std::min(nD3, lo + step3);
                if (hi < nD3) {
                    os << "  if h" << lo << " : i < " << hi << " then\n";
                    os << "    exact checkRangeBin_sound checkD3Entry 6 " << lo << " " << hi << " i (by decide) d3_ok_" << lo << " (by omega) h" << lo << "\n";
                    os << "  else\n";
                } else {
                    os << "  exact checkRangeBin_sound checkD3Entry 6 " << lo << " " << hi << " i (by decide) d3_ok_" << lo << " (by omega) hi\n";
                }
            }
            os << "\n";
        }

        os << "theorem allD2_ok : ∀ i < numD2Orbs, checkD2Entry i = true := by\n";
        os << "  intro i hi\n";
        {
            for (size_t ci = 0; ci < d2Chunks.size(); ++ci) {
                auto [lo, hi] = d2Chunks[ci];
                if (ci + 1 < d2Chunks.size()) {
                    os << "  if h" << lo << " : i < " << hi << " then\n";
                    os << "    exact checkRangeBin_sound checkD2Entry 4 " << lo << " " << hi << " i (by decide) d2_ok_" << lo << " (by omega) h" << lo << "\n";
                    os << "  else\n";
                } else {
                    os << "  exact checkRangeBin_sound checkD2Entry 4 " << lo << " " << hi << " i (by decide) d2_ok_" << lo << " (by omega) hi\n";
                }
            }
            os << "\n";
        }

        os << "theorem allClaim1_ok : claim1List.all checkClaim1Entry = true := by\n";
        os << "  simp [claim1List";
        for (size_t i = 0; i < claim1.size(); ++i) os << ", c1_ok_" << i;
        os << "]\n\n";

        os << "theorem allClaim3B_ok : claim3BList.all checkClaim3BEntry = true := by\n";
        os << "  simp [claim3BList";
        for (size_t i = 0; i < claim3B.size(); ++i) os << ", c3b_ok_" << i;
        os << "]\n\n";

        os << "end BeyondStrassen.O07ColCheck\n";
        std::cout << "Wrote " << check_path << "\n";
    }
    return 0;
}
