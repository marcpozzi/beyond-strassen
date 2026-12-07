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
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

// Reproducible generator & self-verifier for the pure-kernel Lean 4 lower bound:
//   MC(A x, A' y | A' - A in span(I, E12)) = 8   (orbit O05, 9 spaces).
//
// Coordinates (10 bits):
//   0: a,  1: b,  2: c,  3: d         (A = [[a, b], [c, d]])
//   4: al, 5: be                      (Delta = A' ^ A = al*I ^ be*E12)
//   6: x0, 7: x1                      (x = (x0, x1))
//   8: y0, 9: y1                      (y = (y0, y1))
//
// Shared invariants: s1 = c (0x4), s2 = a^d (0x9).
// Exact polar symmetry group of order 256 (6 generators, BFS tree).
// All 256 symmetries preserve o05Pol AND preserve the s-plane {0x4, 0x9, 0xd}!

namespace {

static inline int popc(uint16_t x) { return __builtin_popcount(x); }
static inline int ctz(uint16_t x) { return __builtin_ctz(x); }

static inline uint8_t eval_o05(uint16_t z) {
    uint8_t a=(z>>0)&1, b=(z>>1)&1, c=(z>>2)&1, d=(z>>3)&1;
    uint8_t al=(z>>4)&1, be=(z>>5)&1, x0=(z>>6)&1, x1=(z>>7)&1, y0=(z>>8)&1, y1=(z>>9)&1;
    uint8_t o0 = (a&x0) ^ (b&x1);
    uint8_t o1 = (c&x0) ^ (d&x1);
    uint8_t o2 = ((a^al)&y0) ^ ((b^be)&y1);
    uint8_t o3 = (c&y0) ^ ((d^al)&y1);
    return static_cast<uint8_t>(o0 | (o1<<1) | (o2<<2) | (o3<<3));
}

struct Pol4 {
    int n = 0;
    std::array<std::array<uint16_t, 10>, 4> P{};
};

static inline Pol4 make_pol_from_eval(int n, std::function<uint8_t(uint16_t)> fn) {
    Pol4 p{}; p.n = n;
    uint8_t f0 = fn(0);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            uint8_t v = fn(static_cast<uint16_t>((1u << i) ^ (1u << j))) ^
                        fn(static_cast<uint16_t>(1u << i)) ^
                        fn(static_cast<uint16_t>(1u << j)) ^ f0;
            for (int o = 0; o < 4; ++o) if ((v >> o) & 1) p.P[o][i] |= static_cast<uint16_t>(1u << j);
        }
    return p;
}

static inline uint16_t act(const Pol4 &p, int mask, uint16_t v) {
    uint16_t r = 0;
    for (int o = 0; o < 4; ++o) if ((mask >> o) & 1)
        for (int i = 0; i < p.n; ++i) if ((v >> i) & 1) r ^= p.P[o][i];
    return r;
}

static inline Pol4 restrict_pol(const Pol4 &p, uint16_t w) {
    int piv = ctz(w);
    Pol4 q{}; q.n = p.n - 1;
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
                if (raw ^ (((w >> j) & 1) & rp)) exp |= static_cast<uint16_t>(1u << cj);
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
        if (((f >> i) & 1) ^ (fp & ((w >> i) & 1))) out |= static_cast<uint16_t>(1u << ci);
        ci++;
    }
    return out;
}

static inline uint16_t lift_form(int n, uint16_t w, uint16_t f_sub) {
    int piv = ctz(w);
    uint16_t out = 0; int ci = 0;
    for (int i = 0; i < n; ++i) {
        if (i == piv) continue;
        if ((f_sub >> ci) & 1) out |= static_cast<uint16_t>(1u << i);
        ci++;
    }
    return out;
}

static inline uint16_t dual_apply_n(const std::vector<uint16_t> &rows, uint16_t w) {
    uint16_t out = 0;
    for (size_t i = 0; i < rows.size(); ++i) if ((w >> i) & 1) out ^= rows[i];
    return out;
}

static inline uint16_t dual_apply10(const std::array<uint16_t, 10> &rows, uint16_t w) {
    uint16_t out = 0;
    for (int i = 0; i < 10; ++i) if ((w >> i) & 1) out ^= rows[i];
    return out;
}

static inline std::array<uint16_t, 10> mul_mat10(const std::array<uint16_t, 10> &A,
                                                 const std::array<uint16_t, 10> &B) {
    std::array<uint16_t, 10> C{};
    for (int i = 0; i < 10; ++i) C[i] = dual_apply10(B, A[i]);
    return C;
}

static bool verify_sym_n(const Pol4 &base, const std::vector<uint16_t> &rows,
                         std::array<uint8_t, 4> &outM, int nouts) {
    int n = base.n;
    std::vector<uint16_t> cols(n, 0);
    for (int j = 0; j < n; ++j) {
        uint16_t x = static_cast<uint16_t>(1u << j), y = 0;
        for (int i = 0; i < n; ++i) if (popc(rows[i] & x) & 1) y |= static_cast<uint16_t>(1u << i);
        cols[j] = y;
    }
    std::array<std::array<uint16_t, 10>, 4> Q{};
    for (int o = 0; o < 4; ++o)
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                uint8_t v = 0;
                for (int k = 0; k < n; ++k) if ((cols[i] >> k) & 1) v ^= (popc(base.P[o][k] & cols[j]) & 1);
                if (v) Q[o][i] |= static_cast<uint16_t>(1u << j);
            }
    for (int o = 0; o < 4; ++o) {
        if (o >= nouts) { outM[o] = static_cast<uint8_t>(1u << o); continue; }
        int found = -1;
        for (int m = 1; m < (1 << nouts); ++m) {
            bool ok = true;
            for (int i = 0; i < n && ok; ++i) {
                uint16_t row = 0;
                for (int k = 0; k < nouts; ++k) if ((m >> k) & 1) row ^= Q[k][i];
                if (row != base.P[o][i]) ok = false;
            }
            if (ok) { found = m; break; }
        }
        if (found == -1) return false;
        outM[o] = static_cast<uint8_t>(found);
    }
    return true;
}

// ---------- Polar Oracle DP & Cert4O extraction ----------

struct SubspaceTable {
    std::vector<uint16_t> subs;
    std::unordered_map<uint16_t, int> id;
    std::vector<std::vector<int>> hps;
    std::vector<int> dim;
    std::vector<std::vector<uint8_t>> basis;

    SubspaceTable() {
        std::vector<uint16_t> cur = {1};
        id[1] = 0;
        for (int d = 0; d < 4; ++d) {
            std::vector<uint16_t> nxt;
            for (uint16_t s : cur)
                for (int v = 1; v < 16; ++v) if (!((s >> v) & 1)) {
                    uint16_t ns = s;
                    for (int u = 0; u < 16; ++u) if ((s >> u) & 1) ns |= static_cast<uint16_t>(1u << (u ^ v));
                    if (!id.count(ns)) { id[ns] = static_cast<int>(id.size()); nxt.push_back(ns); }
                }
            cur.insert(cur.end(), nxt.begin(), nxt.end());
        }
        subs.resize(id.size());
        for (auto &kv : id) subs[kv.second] = kv.first;
        std::sort(subs.begin(), subs.end(), [](uint16_t a, uint16_t b) {
            return popc(a) != popc(b) ? popc(a) < popc(b) : a < b;
        });
        id.clear();
        for (int i = 0; i < static_cast<int>(subs.size()); ++i) id[subs[i]] = i;
        dim.resize(subs.size());
        hps.resize(subs.size());
        basis.resize(subs.size());
        for (int i = 0; i < static_cast<int>(subs.size()); ++i) {
            dim[i] = __builtin_ctz(popc(subs[i]));
            for (int j = 0; j < i; ++j)
                if (dim[j] == dim[i] - 1 && (subs[j] & subs[i]) == subs[j]) hps[i].push_back(j);
            uint16_t span = 1;
            for (int v = 1; v < 16; ++v) if (((subs[i] >> v) & 1) && !((span >> v) & 1)) {
                basis[i].push_back(static_cast<uint8_t>(v));
                uint16_t nspan = span;
                for (int u = 0; u < 16; ++u) if ((span >> u) & 1) nspan |= static_cast<uint16_t>(1u << (u ^ v));
                span = nspan;
            }
        }
    }
};

static SubspaceTable ST;

struct CertNode {
    int kind = 0; // 0 = zero, 1 = elim, 2 = cut
    int bound = 0;
    int extraMask = 0;
    std::vector<int> childMasks;
    std::vector<uint16_t> vs, ws;
    uint16_t witnessV = 0;
    std::vector<CertNode> children;
};

static uint8_t xor_mask4(const std::vector<int> &gens, int mask) {
    uint8_t r = 0;
    for (int i = 0; i < static_cast<int>(gens.size()); ++i) if ((mask >> i) & 1) r ^= static_cast<uint8_t>(gens[i]);
    return r;
}

static std::vector<int> hp_gens4(const std::vector<int> &gens, int norm) {
    std::vector<int> out;
    int piv = -1;
    for (int i = 0; i < static_cast<int>(gens.size()); ++i) {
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
        for (int u = 0; u < 16; ++u) if ((s >> u) & 1) ns |= static_cast<uint16_t>(1u << (u ^ g));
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
    CertNode cert;
};

static CertNode build_cert_exact(const Pol4 &p, const std::vector<int> &dp,
                                 const std::vector<std::vector<uint16_t>> &rad,
                                 const std::vector<int> &gens, int target) {
    if (target <= 0) { CertNode c; c.kind = 0; c.bound = 0; return c; }
    int si = span_of(gens);
    assert(dp[si] >= target);
    int dS = static_cast<int>(rad[si].size());
    for (int h : ST.hps[si]) {
        int dH = static_cast<int>(rad[h].size());
        int extra = 0;
        for (int m = 1; m < 16; ++m) if (((ST.subs[si] >> m) & 1) && !((ST.subs[h] >> m) & 1)) { extra = m; break; }
        int rk = 0;
        if (dH > dS) {
            uint16_t piv[10] = {0};
            for (int a = 0; a < dH; ++a) {
                uint16_t av = act(p, extra, rad[h][a]), row = 0;
                for (int b = 0; b < dH; ++b) if (popc(av & rad[h][b]) & 1) row |= static_cast<uint16_t>(1u << b);
                for (int c = dH - 1; c >= 0; --c) if ((row >> c) & 1) {
                    if (piv[c]) row ^= piv[c]; else { piv[c] = row; rk++; break; }
                }
            }
        }
        int gain = std::max(0, dH - dS - rk / 2);
        if (dp[h] + gain >= target) {
            std::vector<uint16_t> comp;
            {
                uint16_t piv[10] = {0};
                auto insert = [&](uint16_t v) -> bool {
                    for (int b = p.n - 1; b >= 0; --b) if ((v >> b) & 1) {
                        if (piv[b]) v ^= piv[b]; else { piv[b] = v; return true; }
                    }
                    return false;
                };
                for (uint16_t v : rad[si]) insert(v);
                for (uint16_t v : rad[h]) if (insert(v)) comp.push_back(v);
            }
            assert(static_cast<int>(comp.size()) == dH - dS);
            std::vector<uint16_t> rem = comp;
            std::vector<uint16_t> vs;
            while (!rem.empty()) {
                uint16_t v = rem[0];
                rem.erase(rem.begin());
                int partner = -1;
                for (int j = 0; j < static_cast<int>(rem.size()); ++j)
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
            assert(static_cast<int>(vs.size()) == gain);
            int gsz = static_cast<int>(vs.size());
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
                for (int r = 0; r < gsz; ++r) if ((aug[r] >> p.n) & 1) u |= static_cast<uint16_t>(1u << pivCol[r]);
                us[target_i] = u;
                for (int r = 0; r < gsz; ++r) assert((popc(rows[r] & u) & 1) == (r == target_i ? 1 : 0));
            }
            CertNode c;
            c.kind = 1; c.bound = target; c.extraMask = find_mask(gens, extra);
            std::vector<int> hGens;
            for (uint8_t g : ST.basis[h]) {
                c.childMasks.push_back(find_mask(gens, g));
                hGens.push_back(g);
            }
            c.vs = vs; c.ws = us;
            c.children.push_back(build_cert_exact(p, dp, rad, hGens, std::max(0, target - gain)));
            return c;
        }
    }
    assert(target >= 2);
    uint16_t wv = 0; bool foundW = false;
    for (uint16_t v : rad[0]) {
        for (int g : gens) if (act(p, g, v) != 0) { wv = v; foundW = true; break; }
        if (foundW) break;
    }
    assert(foundW);
    CertNode c; c.kind = 2; c.bound = target; c.witnessV = wv;
    int numB = (1 << gens.size()) - 1;
    for (int norm = 1; norm <= numB; ++norm) {
        auto hg = hp_gens4(gens, norm);
        c.children.push_back(build_cert_exact(p, dp, rad, hg, target - 1));
    }
    return c;
}

static DPResult run_dp(const Pol4 &p, const std::vector<uint16_t> &P_forms, int nouts = 4) {
    int N = static_cast<int>(ST.subs.size());
    std::vector<int> topGens;
    for (int i = 0; i < nouts; ++i) topGens.push_back(1 << i);
    uint16_t topSubMask = static_cast<uint16_t>((1u << (1 << nouts)) - 1u);
    int topIdx = ST.id.at(topSubMask);
    std::vector<std::vector<uint16_t>> rad(N);
    for (int i = 0; i <= topIdx; ++i) {
        if ((ST.subs[i] & topSubMask) != ST.subs[i]) continue;
        uint16_t piv[10] = {0};
        for (uint16_t w : P_forms) {
            uint16_t row = w;
            for (int b = p.n - 1; b >= 0; --b) if ((row >> b) & 1) {
                if (piv[b]) row ^= piv[b]; else { piv[b] = row; break; }
            }
        }
        for (uint8_t v : ST.basis[i]) {
            for (int j = 0; j < p.n; ++j) {
                uint16_t row = act(p, v, static_cast<uint16_t>(1u << j));
                for (int b = p.n - 1; b >= 0; --b) if ((row >> b) & 1) {
                    if (piv[b]) row ^= piv[b]; else { piv[b] = row; break; }
                }
            }
        }
        for (int b = 0; b < p.n; ++b) if (piv[b])
            for (int c = b + 1; c < p.n; ++c) if ((piv[c] >> b) & 1) piv[c] ^= piv[b];
        for (int f = 0; f < p.n; ++f) if (!piv[f]) {
            uint16_t vec = static_cast<uint16_t>(1u << f);
            for (int b = 0; b < p.n; ++b) if (piv[b] && ((piv[b] >> f) & 1)) vec |= static_cast<uint16_t>(1u << b);
            rad[i].push_back(vec);
        }
    }
    std::vector<int> dp(N, 0);
    for (int i = 1; i <= topIdx; ++i) {
        if ((ST.subs[i] & topSubMask) != ST.subs[i]) continue;
        int best = 0;
        bool nonzero = false;
        for (int m = 1; m < 16 && !nonzero; ++m) if ((ST.subs[i] >> m) & 1)
            for (uint16_t v : rad[0]) if (act(p, m, v)) { nonzero = true; break; }
        if (nonzero) {
            int mn = 100;
            for (int h : ST.hps[i]) mn = std::min(mn, dp[h]);
            best = std::max(best, 1 + mn);
        }
        int dS = static_cast<int>(rad[i].size());
        for (int h : ST.hps[i]) {
            int dH = static_cast<int>(rad[h].size());
            if (dH <= dS) { best = std::max(best, dp[h]); continue; }
            int extra = 0;
            for (int m = 1; m < 16; ++m) if (((ST.subs[i] >> m) & 1) && !((ST.subs[h] >> m) & 1)) { extra = m; break; }
            uint16_t piv[10] = {0}; int rk = 0;
            for (int a = 0; a < dH; ++a) {
                uint16_t av = act(p, extra, rad[h][a]), row = 0;
                for (int b = 0; b < dH; ++b) if (popc(av & rad[h][b]) & 1) row |= static_cast<uint16_t>(1u << b);
                for (int c = dH - 1; c >= 0; --c) if ((row >> c) & 1) {
                    if (piv[c]) row ^= piv[c]; else { piv[c] = row; rk++; break; }
                }
            }
            best = std::max(best, dp[h] + dH - dS - rk / 2);
        }
        dp[i] = best;
    }
    int lb = dp[topIdx];
    return {lb, build_cert_exact(p, dp, rad, topGens, lb)};
}

static bool peel_restrict_find(const Pol4 &p, uint16_t u, uint16_t v, int need_dp,
                               uint16_t &out_d, uint16_t &out_w, int &out_cm, CertNode &out_cert,
                               int nouts = 4) {
    uint16_t ws[3] = {u, v, static_cast<uint16_t>(u ^ v)};
    int M = 1 << p.n;
    for (int d = 1; d < M; ++d) {
        if ((popc(u & d) & 1) || (popc(v & d) & 1)) continue;
        for (uint16_t w : ws) {
            bool ok = true; int cm = 0;
            for (int o = 0; o < 4; ++o) {
                uint16_t row = act(p, 1 << o, static_cast<uint16_t>(d));
                if (row == w) cm |= (1 << o);
                else if (row != 0) { ok = false; break; }
            }
            if (ok && cm != 0) {
                Pol4 q = restrict_pol(p, w);
                auto dp = run_dp(q, {}, nouts);
                if (dp.lb >= need_dp) {
                    out_d = static_cast<uint16_t>(d); out_w = w; out_cm = cm; out_cert = dp.cert;
                    return true;
                }
            }
        }
    }
    return false;
}

// ---------- Lean formatting helpers ----------

static std::string fmt_u16_list(const std::vector<uint16_t> &v) {
    std::ostringstream os; os << "[";
    for (size_t i = 0; i < v.size(); ++i) { if (i) os << ","; os << v[i]; }
    os << "]"; return os.str();
}

static std::string fmt_u8_list(const std::vector<uint8_t> &v) {
    std::ostringstream os; os << "[";
    for (size_t i = 0; i < v.size(); ++i) { if (i) os << ","; os << static_cast<int>(v[i]); }
    os << "]"; return os.str();
}

static std::string fmt_pol(const Pol4 &p) {
    std::ostringstream os; os << "{";
    const char *names[4] = {"p0", "p1", "p2", "p3"};
    for (int o = 0; o < 4; ++o) {
        if (o) os << ",";
        os << names[o] << ":=[";
        for (int i = 0; i < p.n; ++i) { if (i) os << ","; os << p.P[o][i]; }
        os << "]";
    }
    os << "}"; return os.str();
}

static std::string fmt_int_list(const std::vector<int> &v) {
    std::ostringstream os; os << "[";
    for (size_t i = 0; i < v.size(); ++i) { if (i) os << ","; os << v[i]; }
    os << "]"; return os.str();
}

static std::string fmt_cert(const CertNode &c) {
    if (c.kind == 0) return ".zero";
    std::ostringstream os;
    if (c.kind == 2) {
        os << "(.cut " << c.bound << " " << c.witnessV << " [";
        for (size_t i = 0; i < c.children.size(); ++i) { if (i) os << ","; os << fmt_cert(c.children[i]); }
        os << "])";
        return os.str();
    }
    os << "(.elim " << c.bound << " " << c.extraMask << " "
       << fmt_int_list(c.childMasks) << " " << fmt_u16_list(c.vs) << " "
       << fmt_u16_list(c.ws) << " " << fmt_cert(c.children[0]) << ")";
    return os.str();
}

static std::string fmt_nattree(const std::vector<uint32_t> &vals, int lo, int hi) {
    if (lo + 1 == hi) return "(.leaf " + std::to_string(vals[lo]) + ")";
    int mid = (lo + hi) / 2;
    return "(.node " + fmt_nattree(vals, lo, mid) + " " + fmt_nattree(vals, mid, hi) + ")";
}

// ---------- Polar rank helpers for S8 P1 Claim 3B ----------

static int polar_rank(int n, const uint16_t P[10]) {
    uint16_t piv[10] = {0}; int rk = 0;
    for (int i = 0; i < n; ++i) {
        uint16_t r = P[i];
        for (int b = n - 1; b >= 0; --b) if ((r >> b) & 1) {
            if (piv[b]) r ^= piv[b]; else { piv[b] = r; rk++; break; }
        }
    }
    return rk;
}

static bool factor_rank2(int n, const uint16_t P[10], uint16_t &fa, uint16_t &fb) {
    uint16_t r1 = 0, r2 = 0;
    for (int i = 0; i < n; ++i) {
        if (!P[i]) continue;
        if (!r1) r1 = P[i];
        else if (P[i] != r1) {
            if (!r2) r2 = P[i];
            else if (P[i] != r2 && P[i] != (r1 ^ r2)) return false;
        }
    }
    if (!r1 || !r2) return false;
    fa = r1; fb = r2;
    return true;
}

static void add_wedge(int n, uint16_t P[10], uint16_t u, uint16_t v) {
    for (int i = 0; i < n; ++i) {
        int ui = (u >> i) & 1, vi = (v >> i) & 1;
        for (int j = 0; j < n; ++j) if (i != j) {
            int uj = (u >> j) & 1, vj = (v >> j) & 1;
            if ((ui & vj) ^ (vi & uj)) P[i] ^= static_cast<uint16_t>(1u << j);
        }
    }
}

// ---------- Generic PureProof for auxiliary small systems ----------

struct PureNode;
struct PurePlane {
    uint16_t u = 0, v = 0;
    int kind = 0; // 0 = direct dp, 1 = PR, 2 = collapse colW + subProof
    uint16_t prD = 0, prW = 0; int prCm = 0;
    Pol4 prQ{};
    CertNode cert{};
    uint16_t colW = 0;
    std::shared_ptr<PureNode> colSub;
};

struct PureNode {
    int kind = 0; // 0 = direct dp, 1 = d1
    Pol4 pol{};
    CertNode cert{};
    std::vector<uint16_t> skipW;
    std::vector<std::pair<uint16_t, uint16_t>> skipPlanes;
    std::vector<std::pair<uint16_t, std::shared_ptr<PureNode>>> wCerts;
    std::vector<PurePlane> pCerts;
};

static std::shared_ptr<PureNode> build_pure_proof(
    const Pol4 &p, int target, int nouts, int depth,
    const std::vector<uint16_t> &skipW = {},
    const std::vector<std::pair<uint16_t, uint16_t>> &skipPlanes = {}) {
    auto dp0 = run_dp(p, {}, nouts);
    if (dp0.lb >= target) {
        auto node = std::make_shared<PureNode>();
        node->kind = 0; node->pol = p; node->cert = dp0.cert;
        return node;
    }
    assert(depth >= 1);
    auto node = std::make_shared<PureNode>();
    node->kind = 1; node->pol = p; node->skipW = skipW; node->skipPlanes = skipPlanes;
    std::set<uint16_t> skipWSet(skipW.begin(), skipW.end());
    std::set<std::pair<uint16_t, uint16_t>> skipPSet(skipPlanes.begin(), skipPlanes.end());
    int M = 1 << p.n;
    std::vector<int> k(M, 0);
    for (uint16_t w : skipW) k[w] = 1;
    for (int w = 1; w < M; ++w) {
        if (k[w]) continue;
        Pol4 qw = restrict_pol(p, static_cast<uint16_t>(w));
        auto dpw = run_dp(qw, {}, nouts);
        if (dpw.lb >= target - 1) {
            k[w] = 1;
            auto ch = std::make_shared<PureNode>();
            ch->kind = 0; ch->pol = qw; ch->cert = dpw.cert;
            node->wCerts.push_back({static_cast<uint16_t>(w), ch});
        }
    }
    for (int u = 1; u < M; ++u) if (!k[u])
        for (int v = u + 1; v < M; ++v) {
            int uv = u ^ v; if (uv <= v || k[v] || k[uv]) continue;
            if (skipPSet.count({static_cast<uint16_t>(u), static_cast<uint16_t>(v)})) continue;
            PurePlane pl; pl.u = static_cast<uint16_t>(u); pl.v = static_cast<uint16_t>(v);
            auto dpp = run_dp(p, {pl.u, pl.v}, nouts);
            if (dpp.lb >= target - 1) {
                pl.kind = 0; pl.cert = dpp.cert;
                node->pCerts.push_back(pl);
                continue;
            }
            if (peel_restrict_find(p, pl.u, pl.v, target - 2, pl.prD, pl.prW, pl.prCm, pl.cert, nouts)) {
                pl.kind = 1; pl.prQ = restrict_pol(p, pl.prW);
                node->pCerts.push_back(pl);
                continue;
            }
            assert(depth >= 2);
            bool col_ok = false;
            for (uint16_t cw : std::vector<uint16_t>{pl.u, pl.v, static_cast<uint16_t>(uv)}) {
                Pol4 qc = restrict_pol(p, cw);
                // Try depth-1 collapse!
                int Mc = 1 << qc.n;
                std::vector<int> kc(Mc, 0);
                for (int w2 = 1; w2 < Mc; ++w2)
                    if (run_dp(restrict_pol(qc, static_cast<uint16_t>(w2)), {}, nouts).lb >= target - 2) kc[w2] = 1;
                bool okc = true;
                for (int a = 1; a < Mc && okc; ++a) if (!kc[a])
                    for (int b = a + 1; b < Mc && okc; ++b) {
                        int ab = a ^ b; if (ab <= b || kc[b] || kc[ab]) continue;
                        if (run_dp(qc, {static_cast<uint16_t>(a), static_cast<uint16_t>(b)}, nouts).lb >= target - 2) continue;
                        uint16_t pd2, pw2; int pcm2; CertNode c2;
                        if (peel_restrict_find(qc, static_cast<uint16_t>(a), static_cast<uint16_t>(b), target - 3, pd2, pw2, pcm2, c2, nouts)) continue;
                        okc = false;
                    }
                if (okc) {
                    pl.kind = 2; pl.colW = cw;
                    pl.colSub = build_pure_proof(qc, target - 1, nouts, 1);
                    node->pCerts.push_back(pl);
                    col_ok = true;
                    break;
                }
            }
            assert(col_ok);
        }
    return node;
}

static std::string fmt_pure_node(const PureNode &node) {
    if (node.kind == 0) {
        return "(.dp " + fmt_cert(node.cert) + ")";
    }
    std::ostringstream os;
    os << "(.d1 [";
    for (size_t i = 0; i < node.wCerts.size(); ++i) {
        if (i) os << ",";
        os << "(" << node.wCerts[i].first << "," << fmt_pol(node.wCerts[i].second->pol) << ","
           << fmt_pure_node(*node.wCerts[i].second) << ")";
    }
    os << "] [";
    for (size_t i = 0; i < node.pCerts.size(); ++i) {
        if (i) os << ",";
        const auto &pl = node.pCerts[i];
        if (pl.kind == 0) {
            os << "(.dp " << pl.u << " " << pl.v << " " << fmt_cert(pl.cert) << ")";
        } else if (pl.kind == 1) {
            os << "(.pr " << pl.u << " " << pl.v << " " << pl.prD << " " << pl.prW << " "
               << pl.prCm << " " << fmt_pol(pl.prQ) << " " << fmt_cert(pl.cert) << ")";
        } else {
            os << "(.col " << pl.u << " " << pl.v << " " << pl.colW << " "
               << fmt_pol(pl.colSub->pol) << " " << fmt_pure_node(*pl.colSub) << ")";
        }
    }
    os << "])";
    return os.str();
}

// ---------- Main structures for 10-var O05 ----------

struct SymNode10 {
    int id = 0, parent = 0, genIdx = 0;
    std::array<uint16_t, 10> rows{};
    std::array<uint8_t, 4> outM{};
};

using Plane2 = std::array<uint16_t, 3>;
using Plane3 = std::array<uint16_t, 7>;

struct D3Entry {
    uint16_t a = 0, b = 0, c = 0, b9 = 0, c8 = 0;
    Pol4 q1{}, q2{}, q3{};
    CertNode cert{};
};

struct D2SurvPlane {
    uint16_t u = 0, v = 0;
    bool isPR = false;
    uint16_t prD = 0, prW = 0; int prCm = 0;
    Pol4 prQ{};
    CertNode cert{};
};

struct D2Entry {
    uint16_t a = 0, b = 0, b9 = 0;
    Pol4 q1{}, q2{};
    bool isD0 = false;
    CertNode cert{};
    std::vector<uint32_t> route2; // size 256: 0 or (d3Id + 1) * 2048 + sid
    std::vector<D2SurvPlane> planes2;
};

struct C1SurvPlane {
    uint16_t u = 0, v = 0;
    int kind = 0; // 0 = direct dp >= 6, 1 = PR >= 5, 2 = special (0x2 or 0x6)
    uint16_t prD = 0, prW = 0; int prCm = 0;
    Pol4 prQ{};
    CertNode cert{};
};

struct Claim1Entry {
    int rid = 0;
    uint16_t rep = 0;
    Pol4 q1{};
    bool isD0 = false;
    CertNode cert{};
    std::vector<uint32_t> route1; // size 512: 0 or (d2Id + 1) * 2048 + sid
    std::vector<C1SurvPlane> planes;
};

struct Claim3BEntry {
    int rid = 0;
    uint16_t rep = 0;
    Pol4 q1{};
    int kind = 0; // 0 = direct dp >= 6, 1 = algebraic private-var peel (0x8, 0x40, 0x41, 0x80), 3 = collapse to d2
    CertNode cert{};
    uint16_t colW2 = 0;
    int colD2Id = 0, colSym = 0;
};

// S8 P1 Claim 3B entry (w in 1..255)
struct S8M1Case {
    int m = 0;
    bool useG = false;
    bool isRankGe4 = false;
    uint16_t fa = 0, fb = 0;
    int killMode = 0; // 0 = direct dp(q, {ru,rv,fa,fb}) >= 3; 1 = restrict ww in span(ru,rv) -> dp/PR; 2 = restrict ww in span(fa,fb) -> dp/PR
    uint16_t ww = 0;
    Pol4 q2{};
    bool isPR = false;
    uint16_t prD = 0, prW = 0; int prCm = 0;
    Pol4 prQ{};
    CertNode cert{};
};

struct S8P1Entry {
    uint16_t w = 0;
    Pol4 q1{};
    int kind = 0; // 0 = direct dp >= 4, 1 = PR >= 3, 2 = 3-outs-in-3-gates (w in {6,8,14}), 3 = algebraic (w in {0x19, 0x9d})
    uint16_t prD = 0, prW = 0; int prCm = 0;
    Pol4 prQ{};
    CertNode cert{};
    std::vector<S8M1Case> m1Cases;
};

} // namespace

int main(int argc, char **argv) {
    bool do_write = false;
    std::string out_dir = "lean";
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--write") do_write = true;
        else if (a == "--out-dir" && i + 1 < argc) out_dir = argv[++i];
    }

    Pol4 base = make_pol_from_eval(10, eval_o05);
    auto baseDP = run_dp(base, {});
    auto sPlaneDP = run_dp(base, {0x4, 0x9});
    auto xPlaneDP = run_dp(base, {0x40, 0x80});
    auto axPlaneDP = run_dp(base, {0x41, 0x80});
    assert(baseDP.lb == 7 && sPlaneDP.lb == 6 && xPlaneDP.lb == 7 && axPlaneDP.lb == 7);
    std::cerr << "[O05] base dp=" << baseDP.lb << " sPlane=" << sPlaneDP.lb
              << " xPlane=" << xPlaneDP.lb << " axPlane=" << axPlaneDP.lb << "\n";

    // Build 6 generators & 256-node BFS symmetry tree
    auto id10 = []() { std::array<uint16_t, 10> r{}; for (int i = 0; i < 10; ++i) r[i] = static_cast<uint16_t>(1u << i); return r; };
    std::vector<SymNode10> gens(6);
    {
        std::vector<std::array<uint16_t, 10>> gr;
        { auto r = id10(); r[0]=0x1^0x4; r[1]=0x2^0x8; r[5]=0x10^0x20; gr.push_back(r); }
        { auto r = id10(); r[1]=0x1^0x2; r[3]=0x4^0x8; r[5]=0x10^0x20; r[6]=0x40^0x80; r[8]=0x100^0x200; gr.push_back(r); }
        { auto r = id10(); r[0]=0x1^0x10; r[1]=0x2^0x20; r[3]=0x8^0x10; r[6]=0x100; r[7]=0x200; r[8]=0x40; r[9]=0x80; gr.push_back(r); }
        { auto r = id10(); r[1]=0x2^0x80; r[5]=0x20^0x80; gr.push_back(r); }
        { auto r = id10(); r[0]=0x1^0x80; r[1]=0x2^0x40; r[3]=0x8^0x80; r[4]=0x10^0x80; r[5]=0x20^0x40; gr.push_back(r); }
        { auto r = id10(); r[0]=0x1^0x4; r[1]=0x2^0x8; r[4]=0x10^0x4; r[5]=0x1^0x8^0x10^0x20; r[8]=0x100^0x200; gr.push_back(r); }
        for (int g = 0; g < 6; ++g) {
            gens[g].id = g; gens[g].rows = gr[g];
            std::vector<uint16_t> rv(gr[g].begin(), gr[g].end());
            assert(verify_sym_n(base, rv, gens[g].outM, 4));
            uint16_t a = dual_apply10(gr[g], 0x4), b = dual_apply10(gr[g], 0x9);
            assert((a==4||a==9||a==13) && (b==4||b==9||b==13) && a!=b);
        }
    }
    std::vector<SymNode10> syms;
    {
        std::map<std::array<uint16_t, 10>, int> vis;
        std::queue<int> q;
        SymNode10 root; root.id = 0; root.parent = 0; root.genIdx = 0; root.rows = id10();
        syms.push_back(root); vis[root.rows] = 0; q.push(0);
        while (!q.empty()) {
            int pid = q.front(); q.pop();
            auto cur = syms[pid].rows;
            for (int g = 0; g < 6; ++g) {
                auto nxt = mul_mat10(cur, gens[g].rows);
                if (!vis.count(nxt)) {
                    int nid = static_cast<int>(syms.size());
                    SymNode10 nd; nd.id = nid; nd.parent = pid; nd.genIdx = g; nd.rows = nxt;
                    syms.push_back(nd); vis[nxt] = nid; q.push(nid);
                }
            }
        }
    }
    assert(syms.size() == 256);
    // Find sym fixing 0x2 and 0x6 and mapping {0x4, 0x311} -> {0x4, 0x111}:
    int symSwap311 = -1;
    for (int i = 0; i < 256; ++i) {
        if (dual_apply10(syms[i].rows, 0x2) == 0x2 && dual_apply10(syms[i].rows, 0x6) == 0x6) {
            uint16_t a = dual_apply10(syms[i].rows, 0x4), b = dual_apply10(syms[i].rows, 0x311);
            if (a == 0x4 && (b == 0x111 || b == 0x115)) { symSwap311 = i; break; }
        }
    }
    assert(symSwap311 != -1);
    std::cerr << "[O05] 256 syms built (BFS), symSwap311=" << symSwap311 << "\n";

    // Level-1 orbits
    std::vector<int> rep1Of(1024, -1), sym1Of(1024, -1);
    std::vector<uint16_t> reps1;
    for (int w = 1; w < 1024; ++w) {
        if (rep1Of[w] != -1) continue;
        int rid = static_cast<int>(reps1.size()); reps1.push_back(static_cast<uint16_t>(w));
        for (int s = 0; s < 256; ++s) {
            uint16_t nw = dual_apply10(syms[s].rows, static_cast<uint16_t>(w));
            // Find inverse sym: actually we need actMat(sym, nw) == rep!
            (void)nw;
        }
        // Populate all elements of this orbit with a sym mapping them TO rep:
        std::set<uint16_t> orb;
        for (int s = 0; s < 256; ++s) orb.insert(dual_apply10(syms[s].rows, static_cast<uint16_t>(w)));
        for (uint16_t x : orb) {
            rep1Of[x] = rid;
            for (int s = 0; s < 256; ++s) if (dual_apply10(syms[s].rows, x) == static_cast<uint16_t>(w)) {
                sym1Of[x] = s; break;
            }
            assert(sym1Of[x] != -1);
        }
    }
    assert(reps1.size() == 46);
    std::vector<uint32_t> orb1Vals(1024, 0);
    for (int w = 1; w < 1024; ++w) orb1Vals[w] = static_cast<uint32_t>(rep1Of[w] * 2048 + sym1Of[w]);

    // Canonicalize 2-planes & 3-spaces
    auto canon2 = [&](uint16_t u, uint16_t v, int *outSid = nullptr) -> Plane2 {
        Plane2 best = {1024, 1024, 1024}; int bestS = 0;
        for (int s = 0; s < 256; ++s) {
            uint16_t a = dual_apply10(syms[s].rows, u), b = dual_apply10(syms[s].rows, v);
            Plane2 p = {a, b, static_cast<uint16_t>(a ^ b)}; std::sort(p.begin(), p.end());
            if (p < best) { best = p; bestS = s; }
        }
        if (outSid) *outSid = bestS;
        return best;
    };
    auto canon3 = [&](uint16_t u, uint16_t v, uint16_t w, int *outSid = nullptr) -> Plane3 {
        Plane3 best = {1024,1024,1024,1024,1024,1024,1024}; int bestS = 0;
        for (int s = 0; s < 256; ++s) {
            uint16_t a = dual_apply10(syms[s].rows, u), b = dual_apply10(syms[s].rows, v), c = dual_apply10(syms[s].rows, w);
            Plane3 p = {a, b, static_cast<uint16_t>(a^b), c, static_cast<uint16_t>(a^c),
                        static_cast<uint16_t>(b^c), static_cast<uint16_t>(a^b^c)};
            std::sort(p.begin(), p.end());
            if (p < best) { best = p; bestS = s; }
        }
        if (outSid) *outSid = bestS;
        return best;
    };

    // Cache d2 status: 2 = d0, 1 = d1, 0 = fail
    std::map<Plane2, int> d2Cache;
    auto check_d2_status = [&](const Plane2 &pl) -> int {
        auto it = d2Cache.find(pl); if (it != d2Cache.end()) return it->second;
        Pol4 q1 = restrict_pol(base, pl[0]);
        Pol4 q2 = restrict_pol(q1, restrict_form(10, pl[0], pl[1]));
        if (run_dp(q2, {}).lb >= 6) return d2Cache[pl] = 2;
        std::vector<int> k(256, 0);
        for (int w3 = 1; w3 < 256; ++w3) if (run_dp(restrict_pol(q2, static_cast<uint16_t>(w3)), {}).lb >= 5) k[w3] = 1;
        for (int u = 1; u < 256; ++u) if (!k[u])
            for (int v = u + 1; v < 256; ++v) {
                int uv = u ^ v; if (uv <= v || k[v] || k[uv]) continue;
                if (run_dp(q2, {static_cast<uint16_t>(u), static_cast<uint16_t>(v)}).lb >= 5) continue;
                uint16_t pd, pw; int pcm; CertNode cc;
                if (peel_restrict_find(q2, static_cast<uint16_t>(u), static_cast<uint16_t>(v), 4, pd, pw, pcm, cc)) continue;
                return d2Cache[pl] = 0;
            }
        return d2Cache[pl] = 1;
    };

    // Step 1: Collect needed D2 orbits (from Claim 3B collapses + Claim 1 reps including 0x2 and 0x6)
    std::set<Plane2> needD2_d0, needD2_d1;
    std::vector<Claim3BEntry> claim3B;
    for (int rid = 0; rid < 46; ++rid) {
        uint16_t w = reps1[rid];
        Claim3BEntry e; e.rid = rid; e.rep = w; e.q1 = restrict_pol(base, w);
        if (w == 0x8 || w == 0x40 || w == 0x41 || w == 0x80) {
            e.kind = 1;
            claim3B.push_back(e);
            continue;
        }
        uint16_t r1 = restrict_form(10, w, 0x4), r2 = restrict_form(10, w, 0x9);
        std::vector<uint16_t> pf; if (r1 && r2 && r1 != r2) pf = {r1, r2};
        auto dp = run_dp(e.q1, pf);
        if (dp.lb >= 6) {
            e.kind = 0; e.cert = dp.cert;
            claim3B.push_back(e);
            continue;
        }
        // Collapse along w2 in {r1, r2, r1^r2}
        assert(!pf.empty());
        int best_st = 0; uint16_t best_w2 = 0; Plane2 best_pl{}; int best_sid = 0;
        for (uint16_t w2 : std::vector<uint16_t>{r1, r2, static_cast<uint16_t>(r1 ^ r2)}) {
            int sid = 0;
            Plane2 pl = canon2(w, lift_form(10, w, w2), &sid);
            int st = check_d2_status(pl);
            if (st > best_st) { best_st = st; best_w2 = w2; best_pl = pl; best_sid = sid; }
        }
        assert(best_st >= 1);
        if (best_st == 2) needD2_d0.insert(best_pl); else needD2_d1.insert(best_pl);
        e.kind = 3; e.colW2 = best_w2; e.colSym = best_sid;
        claim3B.push_back(e);
    }

    // Step 2: Claim 1 (40 reps: all except {0x4, 0x9, 0x40, 0x41, 0x80, 0x8})
    std::set<uint16_t> skipC1 = {0x4, 0x9, 0x40, 0x41, 0x80, 0x8};
    // First pass: collect needed D2 orbits (greedy cover for d1)
    for (int rid = 0; rid < 46; ++rid) {
        uint16_t w = reps1[rid];
        if (skipC1.count(w)) continue;
        Pol4 q1 = restrict_pol(base, w);
        if (run_dp(q1, {}).lb >= 7) continue;
        std::vector<int> k(512, 0);
        std::vector<Plane2> plOf(512);
        for (int w2 = 1; w2 < 512; ++w2) {
            plOf[w2] = canon2(w, lift_form(10, w, static_cast<uint16_t>(w2)));
            if (run_dp(restrict_pol(q1, static_cast<uint16_t>(w2)), {}).lb >= 6) {
                k[w2] = 2; needD2_d0.insert(plOf[w2]);
            } else if (needD2_d1.count(plOf[w2])) {
                k[w2] = 1;
            }
        }
        std::vector<std::array<uint16_t, 3>> fails;
        for (int u = 1; u < 512; ++u) if (!k[u])
            for (int v = u + 1; v < 512; ++v) {
                int uv = u ^ v; if (uv <= v || k[v] || k[uv]) continue;
                if (run_dp(q1, {static_cast<uint16_t>(u), static_cast<uint16_t>(v)}).lb >= 6) continue;
                uint16_t pd, pw; int pcm; CertNode cc;
                if (peel_restrict_find(q1, static_cast<uint16_t>(u), static_cast<uint16_t>(v), 5, pd, pw, pcm, cc)) continue;
                if (check_d2_status(plOf[u]) == 1 || check_d2_status(plOf[v]) == 1 || check_d2_status(plOf[uv]) == 1)
                    fails.push_back({static_cast<uint16_t>(u), static_cast<uint16_t>(v), static_cast<uint16_t>(uv)});
            }
        while (!fails.empty()) {
            std::map<Plane2, int> score;
            for (auto &f : fails) {
                std::set<Plane2> s;
                for (uint16_t ww : f) if (check_d2_status(plOf[ww]) == 1) s.insert(plOf[ww]);
                for (auto &pl : s) score[pl]++;
            }
            Plane2 best{}; int bs = -1;
            for (auto &[pl, sc] : score) if (sc > bs) { bs = sc; best = pl; }
            needD2_d1.insert(best);
            for (int w2 = 1; w2 < 512; ++w2) if (!k[w2] && plOf[w2] == best) k[w2] = 1;
            std::vector<std::array<uint16_t, 3>> nf;
            for (auto &f : fails) if (!k[f[0]] && !k[f[1]] && !k[f[2]]) nf.push_back(f);
            fails.swap(nf);
        }
    }

    // Build ordered d2Entries (d1 entries first or grouped cleanly) and collect needed D3 orbits
    std::vector<Plane2> allD2Planes;
    for (auto &pl : needD2_d0) allD2Planes.push_back(pl);
    for (auto &pl : needD2_d1) allD2Planes.push_back(pl);
    std::map<Plane2, int> d2IdOf;
    for (size_t i = 0; i < allD2Planes.size(); ++i) d2IdOf[allD2Planes[i]] = static_cast<int>(i);

    std::set<Plane3> needD3;
    for (auto &pl : needD2_d1) {
        Pol4 q1 = restrict_pol(base, pl[0]);
        uint16_t b9 = restrict_form(10, pl[0], pl[1]);
        Pol4 q2 = restrict_pol(q1, b9);
        for (int w3 = 1; w3 < 256; ++w3) {
            if (run_dp(restrict_pol(q2, static_cast<uint16_t>(w3)), {}).lb >= 5) {
                uint16_t w10 = lift_form(10, pl[0], lift_form(9, b9, static_cast<uint16_t>(w3)));
                needD3.insert(canon3(pl[0], pl[1], w10));
            }
        }
    }
    std::vector<Plane3> allD3Planes(needD3.begin(), needD3.end());
    std::map<Plane3, int> d3IdOf;
    for (size_t i = 0; i < allD3Planes.size(); ++i) d3IdOf[allD3Planes[i]] = static_cast<int>(i);

    std::cerr << "[O05] D2_d0=" << needD2_d0.size() << " D2_d1=" << needD2_d1.size()
              << " total D2=" << allD2Planes.size() << " total D3=" << allD3Planes.size() << "\n";

    // Build D3Entry table
    std::vector<D3Entry> d3Entries(allD3Planes.size());
    for (size_t i = 0; i < allD3Planes.size(); ++i) {
        const auto &p3 = allD3Planes[i];
        D3Entry e;
        e.a = p3[0]; e.b = p3[1];
        // Pick c in p3 not in {a, b, a^b}
        for (uint16_t x : p3) if (x != e.a && x != e.b && x != (e.a ^ e.b)) { e.c = x; break; }
        assert(e.c != 0);
        e.b9 = restrict_form(10, e.a, e.b);
        e.c8 = restrict_form(9, e.b9, restrict_form(10, e.a, e.c));
        assert(e.b9 > 0 && e.c8 > 0);
        e.q1 = restrict_pol(base, e.a);
        e.q2 = restrict_pol(e.q1, e.b9);
        e.q3 = restrict_pol(e.q2, e.c8);
        auto dp = run_dp(e.q3, {});
        assert(dp.lb >= 5);
        e.cert = dp.cert;
        d3Entries[i] = e;
    }

    // Build D2Entry table
    std::vector<D2Entry> d2Entries(allD2Planes.size());
    for (size_t i = 0; i < allD2Planes.size(); ++i) {
        const auto &pl = allD2Planes[i];
        D2Entry e; e.a = pl[0]; e.b = pl[1];
        e.b9 = restrict_form(10, e.a, e.b);
        e.q1 = restrict_pol(base, e.a);
        e.q2 = restrict_pol(e.q1, e.b9);
        if (i < needD2_d0.size()) {
            e.isD0 = true;
            auto dp = run_dp(e.q2, {});
            assert(dp.lb >= 6);
            e.cert = dp.cert;
        } else {
            e.isD0 = false;
            e.route2.assign(256, 0);
            for (int w3 = 1; w3 < 256; ++w3) {
                if (run_dp(restrict_pol(e.q2, static_cast<uint16_t>(w3)), {}).lb >= 5) {
                    uint16_t w10 = lift_form(10, e.a, lift_form(9, e.b9, static_cast<uint16_t>(w3)));
                    int sid = 0;
                    Plane3 p3 = canon3(e.a, e.b, w10, &sid);
                    int id3 = d3IdOf.at(p3);
                    e.route2[w3] = static_cast<uint32_t>((id3 + 1) * 2048 + sid);
                }
            }
            for (int u = 1; u < 256; ++u) if (e.route2[u] == 0)
                for (int v = u + 1; v < 256; ++v) {
                    int uv = u ^ v; if (uv <= v || e.route2[v] != 0 || e.route2[uv] != 0) continue;
                    D2SurvPlane sp; sp.u = static_cast<uint16_t>(u); sp.v = static_cast<uint16_t>(v);
                    auto dp = run_dp(e.q2, {sp.u, sp.v});
                    if (dp.lb >= 5) {
                        sp.isPR = false; sp.cert = dp.cert;
                    } else {
                        sp.isPR = true;
                        bool ok = peel_restrict_find(e.q2, sp.u, sp.v, 4, sp.prD, sp.prW, sp.prCm, sp.cert);
                        assert(ok);
                        sp.prQ = restrict_pol(e.q2, sp.prW);
                    }
                    e.planes2.push_back(sp);
                }
        }
        d2Entries[i] = e;
    }

    // Fill colD2Id in claim3B
    for (auto &e : claim3B) {
        if (e.kind == 3) {
            int sid = 0;
            Plane2 pl = canon2(e.rep, lift_form(10, e.rep, e.colW2), &sid);
            e.colD2Id = d2IdOf.at(pl);
            e.colSym = sid;
        }
    }

    // Build Claim1Entry table (40 entries)
    std::vector<Claim1Entry> claim1;
    for (int rid = 0; rid < 46; ++rid) {
        uint16_t w = reps1[rid];
        if (skipC1.count(w)) continue;
        Claim1Entry e; e.rid = rid; e.rep = w; e.q1 = restrict_pol(base, w);
        auto dp1 = run_dp(e.q1, {});
        if (dp1.lb >= 7) {
            e.isD0 = true; e.cert = dp1.cert;
            claim1.push_back(e);
            continue;
        }
        e.isD0 = false;
        e.route1.assign(512, 0);
        for (int w2 = 1; w2 < 512; ++w2) {
            int sid = 0;
            Plane2 pl = canon2(w, lift_form(10, w, static_cast<uint16_t>(w2)), &sid);
            auto it = d2IdOf.find(pl);
            if (it != d2IdOf.end()) {
                e.route1[w2] = static_cast<uint32_t>((it->second + 1) * 2048 + sid);
            }
        }
        for (int u = 1; u < 512; ++u) if (e.route1[u] == 0)
            for (int v = u + 1; v < 512; ++v) {
                int uv = u ^ v; if (uv <= v || e.route1[v] != 0 || e.route1[uv] != 0) continue;
                C1SurvPlane sp; sp.u = static_cast<uint16_t>(u); sp.v = static_cast<uint16_t>(v);
                auto dp = run_dp(e.q1, {sp.u, sp.v});
                if (dp.lb >= 6) {
                    sp.kind = 0; sp.cert = dp.cert;
                } else if (peel_restrict_find(e.q1, sp.u, sp.v, 5, sp.prD, sp.prW, sp.prCm, sp.cert)) {
                    sp.kind = 1; sp.prQ = restrict_pol(e.q1, sp.prW);
                } else {
                    assert((w == 0x2 || w == 0x6) && sp.u == 0x2 && (sp.v == 0x89 || sp.v == 0x189));
                    sp.kind = 2;
                }
                e.planes.push_back(sp);
            }
        claim1.push_back(e);
    }
    std::cerr << "[O05] Claim1 built (" << claim1.size() << " entries), Claim3B built (" << claim3B.size() << " entries)\n";

    // ---------- Build the 4 auxiliary systems (O05AuxCert / O05AuxCheck) ----------

    // Aux 1: 0x6|_{0x111} (8 vars, 4 outs, target >= 6)
    Pol4 aux06Pol = restrict_pol(restrict_pol(base, 0x6), restrict_form(10, 0x6, 0x111));
    auto aux06Proof = build_pure_proof(aux06Pol, 6, 4, 2);
    std::cerr << "[Aux1] 0x6|_{0x111}: wCerts=" << aux06Proof->wCerts.size()
              << " pCerts=" << aux06Proof->pCerts.size() << "\n";

    // Aux 2: B0 (0x2|_{0x111} peeled private beta: 7 vars, 3 outs, target >= 5)
    // Vars: 0:a, 1:c, 2:d, 3:x0, 4:x1, 5:y0, 6:y1 -> (a*x0, c*x0^d*x1, c*y0^(d^a^y0)*y1)
    Pol4 b0Pol = make_pol_from_eval(7, [](uint16_t z) -> uint8_t {
        uint8_t a=(z>>0)&1, c=(z>>1)&1, d=(z>>2)&1, x0=(z>>3)&1, x1=(z>>4)&1, y0=(z>>5)&1, y1=(z>>6)&1;
        return static_cast<uint8_t>((a&x0) | (((c&x0)^(d&x1))<<1) | (((c&y0)^((d^a^y0)&y1))<<2));
    });
    auto b0Proof = build_pure_proof(b0Pol, 5, 3, 2);
    std::cerr << "[Aux2] B0: wCerts=" << b0Proof->wCerts.size()
              << " pCerts=" << b0Proof->pCerts.size() << "\n";

    // Aux 3: S7 (7 vars, 4 outs, target >= 6) with 8-sym group + Leaf1 (5 vars, 3 outs, target >= 4)
    Pol4 s7Pol = make_pol_from_eval(7, [](uint16_t z) -> uint8_t {
        uint8_t a=(z>>0)&1, c=(z>>1)&1, al=(z>>2)&1, bp=(z>>3)&1, x0=(z>>4)&1, y0=(z>>5)&1, y1=(z>>6)&1;
        return static_cast<uint8_t>((a&x0) | ((c&x0)<<1) | ((((a^al)&y0)^(bp&y1))<<2) | (((c&y0)^(al&y1))<<3));
    });
    std::vector<std::vector<uint16_t>> s7Gens = {
        {1,2,4,8^64,16,32,64},
        {1^2,2,4,8^4,16,32,64},
        {1^2,2,4^2,8^1^4,16,32^64,64}
    };
    std::vector<std::array<uint8_t, 4>> s7GenM(3);
    for (int g = 0; g < 3; ++g) assert(verify_sym_n(s7Pol, s7Gens[g], s7GenM[g], 4));
    struct SmallSym { int id = 0, parent = 0, genIdx = 0; std::vector<uint16_t> rows; };
    std::vector<SmallSym> s7Syms;
    {
        std::map<std::vector<uint16_t>, int> vis; std::queue<int> q;
        std::vector<uint16_t> id7 = {1,2,4,8,16,32,64};
        s7Syms.push_back({0, 0, 0, id7}); vis[id7] = 0; q.push(0);
        while (!q.empty()) {
            int pid = q.front(); q.pop();
            auto cur = s7Syms[pid].rows;
            for (int g = 0; g < 3; ++g) {
                std::vector<uint16_t> nxt(7);
                for (int i = 0; i < 7; ++i) nxt[i] = dual_apply_n(s7Gens[g], cur[i]);
                if (!vis.count(nxt)) {
                    int nid = static_cast<int>(s7Syms.size());
                    s7Syms.push_back({nid, pid, g, nxt}); vis[nxt] = nid; q.push(nid);
                }
            }
        }
    }
    assert(s7Syms.size() == 8);
    std::vector<int> s7RepOf(128, -1), s7SymOf(128, -1);
    std::vector<uint16_t> s7Reps;
    for (int w = 1; w < 128; ++w) if (s7RepOf[w] == -1) {
        int rid = static_cast<int>(s7Reps.size()); s7Reps.push_back(static_cast<uint16_t>(w));
        std::set<uint16_t> orb;
        for (auto &s : s7Syms) orb.insert(dual_apply_n(s.rows, static_cast<uint16_t>(w)));
        for (uint16_t x : orb) {
            s7RepOf[x] = rid;
            for (size_t si = 0; si < s7Syms.size(); ++si)
                if (dual_apply_n(s7Syms[si].rows, x) == static_cast<uint16_t>(w)) { s7SymOf[x] = static_cast<int>(si); break; }
            assert(s7SymOf[x] != -1);
        }
    }
    // Build proofs for ALL 29 DP/collapse-killed S7 reps (excluding {0x1,0x2,0x4,0x10,0x11,0x12,0x20,0x25,0x40,0x44})
    std::set<uint16_t> s7Special = {0x11, 0x12, 0x25}; // proved algebraically in Lean (covering 0x11, 0x12, 0x13, 0x25, 0x65!)
    std::set<uint16_t> s7Surv = {0x1, 0x2, 0x4, 0x10, 0x20, 0x40, 0x44};
    std::vector<std::pair<int, std::shared_ptr<PureNode>>> s7RepProofs;
    std::vector<int> s7Killed(128, 0);
    for (int rid = 0; rid < static_cast<int>(s7Reps.size()); ++rid) {
        uint16_t w = s7Reps[rid];
        if (s7Surv.count(w)) continue;
        if (s7Special.count(w)) {
            for (int x = 1; x < 128; ++x) if (s7RepOf[x] == rid) s7Killed[x] = 1;
            continue;
        }
        Pol4 q1 = restrict_pol(s7Pol, w);
        s7RepProofs.push_back({rid, build_pure_proof(q1, 5, 4, 2)});
        for (int x = 1; x < 128; ++x) if (s7RepOf[x] == rid) s7Killed[x] = 1;
    }
    // Collect surviving planes on S7 (all must pass dp >= 5 or PR >= 4!)
    std::vector<PurePlane> s7BasePlanes;
    for (int u = 1; u < 128; ++u) if (!s7Killed[u])
        for (int v = u + 1; v < 128; ++v) {
            int uv = u ^ v; if (uv <= v || s7Killed[v] || s7Killed[uv]) continue;
            PurePlane pl; pl.u = static_cast<uint16_t>(u); pl.v = static_cast<uint16_t>(v);
            auto dp = run_dp(s7Pol, {pl.u, pl.v}, 4);
            if (dp.lb >= 5) { pl.kind = 0; pl.cert = dp.cert; }
            else {
                pl.kind = 1;
                bool ok = peel_restrict_find(s7Pol, pl.u, pl.v, 4, pl.prD, pl.prW, pl.prCm, pl.cert, 4);
                assert(ok);
                pl.prQ = restrict_pol(s7Pol, pl.prW);
            }
            s7BasePlanes.push_back(pl);
        }
    std::cerr << "[Aux3] S7: reps=" << s7Reps.size() << " killedRepProofs=" << s7RepProofs.size()
              << " basePlanes=" << s7BasePlanes.size() << "\n";

    // Leaf 1 (S7|_{0x25} peeled private b'): 5 vars (a, c, x0, y0, y1), 3 outs (a*x0, c*x0, c*y0 ^ (a^y0)*y1), target >= 4
    Pol4 leaf1Pol = make_pol_from_eval(5, [](uint16_t z) -> uint8_t {
        uint8_t a=(z>>0)&1, c=(z>>1)&1, x0=(z>>2)&1, y0=(z>>3)&1, y1=(z>>4)&1;
        return static_cast<uint8_t>((a&x0) | ((c&x0)<<1) | (((c&y0)^((a^y0)&y1))<<2));
    });
    auto leaf1Proof = build_pure_proof(leaf1Pol, 4, 3, 1, {}, {{0x1, 0x4}, {0x2, 0x4}, {0x3, 0x4}});
    std::cerr << "[Aux3b] Leaf1: wCerts=" << leaf1Proof->wCerts.size()
              << " pCerts=" << leaf1Proof->pCerts.size() << "\n";

    // Aux 4: S8 (8 vars, 3 outs, target >= 6) with 16-sym group + S8 P1 Claim 3B
    Pol4 s8Pol = make_pol_from_eval(8, [](uint16_t z) -> uint8_t {
        uint8_t x0=(z>>0)&1, x1=(z>>1)&1, c=(z>>2)&1, d=(z>>3)&1, ap=(z>>4)&1, bp=(z>>5)&1, y0=(z>>6)&1, y1=(z>>7)&1;
        return static_cast<uint8_t>(((c&x0)^(d&x1)) | (((ap&y0)^(bp&y1))<<1) | (((c&y0)^((d^ap^x0)&y1))<<2));
    });
    auto s8BaseDP = run_dp(s8Pol, {}, 3);
    auto s8P1DP = run_dp(s8Pol, {0x4, 0x50}, 3);
    assert(s8BaseDP.lb >= 5 && s8P1DP.lb >= 4);
    std::vector<std::vector<uint16_t>> s8Gens = {
        {1,2,4,8,16,32^128,64,128},
        {1,0x2^8,4,8,16,32,64,128},
        {1,2,4,8,16^4,32^8^1^4,64^128,128},
        {1^4,2,4,8,16,32^16,64^128,128}
    };
    std::vector<std::array<uint8_t, 4>> s8GenM(4);
    for (int g = 0; g < 4; ++g) assert(verify_sym_n(s8Pol, s8Gens[g], s8GenM[g], 3));
    std::vector<SmallSym> s8Syms;
    {
        std::map<std::vector<uint16_t>, int> vis; std::queue<int> q;
        std::vector<uint16_t> id8 = {1,2,4,8,16,32,64,128};
        s8Syms.push_back({0, 0, 0, id8}); vis[id8] = 0; q.push(0);
        while (!q.empty()) {
            int pid = q.front(); q.pop();
            auto cur = s8Syms[pid].rows;
            for (int g = 0; g < 4; ++g) {
                std::vector<uint16_t> nxt(8);
                for (int i = 0; i < 8; ++i) nxt[i] = dual_apply_n(s8Gens[g], cur[i]);
                if (!vis.count(nxt)) {
                    int nid = static_cast<int>(s8Syms.size());
                    s8Syms.push_back({nid, pid, g, nxt}); vis[nxt] = nid; q.push(nid);
                }
            }
        }
    }
    assert(s8Syms.size() == 16);
    std::vector<int> s8RepOf(256, -1), s8SymOf(256, -1);
    std::vector<uint16_t> s8Reps;
    for (int w = 1; w < 256; ++w) if (s8RepOf[w] == -1) {
        int rid = static_cast<int>(s8Reps.size()); s8Reps.push_back(static_cast<uint16_t>(w));
        std::set<uint16_t> orb;
        for (auto &s : s8Syms) orb.insert(dual_apply_n(s.rows, static_cast<uint16_t>(w)));
        for (uint16_t x : orb) {
            s8RepOf[x] = rid;
            for (size_t si = 0; si < s8Syms.size(); ++si)
                if (dual_apply_n(s8Syms[si].rows, x) == static_cast<uint16_t>(w)) { s8SymOf[x] = static_cast<int>(si); break; }
            assert(s8SymOf[x] != -1);
        }
    }
    std::set<uint16_t> s8Surv = {0x4, 0x6, 0x8, 0x9, 0x19, 0x40, 0x50, 0x80, 0x99};
    std::vector<std::pair<int, std::shared_ptr<PureNode>>> s8RepProofs;
    std::vector<int> s8Killed(256, 0);
    for (int rid = 0; rid < static_cast<int>(s8Reps.size()); ++rid) {
        uint16_t w = s8Reps[rid];
        if (s8Surv.count(w)) continue;
        Pol4 q1 = restrict_pol(s8Pol, w);
        s8RepProofs.push_back({rid, build_pure_proof(q1, 5, 3, 2)});
        for (int x = 1; x < 256; ++x) if (s8RepOf[x] == rid) s8Killed[x] = 1;
    }
    std::set<std::pair<uint16_t, uint16_t>> s8SkipP = {{0x4, 0x9}, {0x6, 0x8}, {0x4, 0x50}, {0x4, 0xd0}};
    std::vector<PurePlane> s8BasePlanes;
    for (int u = 1; u < 256; ++u) if (!s8Killed[u])
        for (int v = u + 1; v < 256; ++v) {
            int uv = u ^ v; if (uv <= v || s8Killed[v] || s8Killed[uv]) continue;
            if (s8SkipP.count({static_cast<uint16_t>(u), static_cast<uint16_t>(v)})) continue;
            PurePlane pl; pl.u = static_cast<uint16_t>(u); pl.v = static_cast<uint16_t>(v);
            auto dp = run_dp(s8Pol, {pl.u, pl.v}, 3);
            if (dp.lb >= 5) { pl.kind = 0; pl.cert = dp.cert; }
            else {
                pl.kind = 1;
                bool ok = peel_restrict_find(s8Pol, pl.u, pl.v, 4, pl.prD, pl.prW, pl.prCm, pl.cert, 3);
                assert(ok);
                pl.prQ = restrict_pol(s8Pol, pl.prW);
            }
            s8BasePlanes.push_back(pl);
        }
    std::cerr << "[Aux4] S8: reps=" << s8Reps.size() << " killedRepProofs=" << s8RepProofs.size()
              << " basePlanes=" << s8BasePlanes.size() << "\n";

    // S8 P1 Claim 3B (w in 1..255, P1 = {0x4, 0x50}, target >= 4 over addWire (rawInputs 7) g)
    std::vector<S8P1Entry> s8P1Entries;
    for (int w = 1; w < 256; ++w) {
        S8P1Entry e; e.w = static_cast<uint16_t>(w); e.q1 = restrict_pol(s8Pol, e.w);
        uint16_t ru = restrict_form(8, e.w, 0x4), rv = restrict_form(8, e.w, 0x50);
        std::vector<uint16_t> pf; if (ru && rv && ru != rv) pf = {ru, rv};
        auto dp = run_dp(e.q1, pf, 3);
        if (dp.lb >= 4) {
            e.kind = 0; e.cert = dp.cert;
            s8P1Entries.push_back(e); continue;
        }
        if (!pf.empty() && peel_restrict_find(e.q1, ru, rv, 3, e.prD, e.prW, e.prCm, e.cert, 3)) {
            e.kind = 1; e.prQ = restrict_pol(e.q1, e.prW);
            s8P1Entries.push_back(e); continue;
        }
        if (w == 0x19 || w == 0x9d) {
            e.kind = 3;
            s8P1Entries.push_back(e); continue;
        }
        // 3-outs-in-3-gates (works whenever pf is nonempty and all rank<=2 combos are killed!)
        if (pf.empty()) {
            std::cerr << "UNEXPECTED pf.empty fail at w=0x" << std::hex << w << std::dec << " dp=" << dp.lb << "\n";
            assert(false);
        }
        std::cerr << "  [S8_P1] kind=2 at w=0x" << std::hex << w << std::dec << " dp=" << dp.lb << "\n";
        e.kind = 2;
        assert(!pf.empty());
        uint16_t G[10] = {0}; add_wedge(7, G, ru, rv);
        for (int m = 1; m <= 7; ++m) {
            uint16_t P[10] = {0}, Pg[10] = {0};
            for (int i = 0; i < 7; ++i) { P[i] = act(e.q1, m, static_cast<uint16_t>(1u << i)); Pg[i] = P[i] ^ G[i]; }
            for (int ug = 0; ug < 2; ++ug) {
                const uint16_t *M = ug ? Pg : P;
                S8M1Case mc; mc.m = m; mc.useG = (ug == 1);
                int rk = polar_rank(7, M);
                assert(rk >= 2);
                if (rk >= 4) {
                    mc.isRankGe4 = true;
                } else {
                    mc.isRankGe4 = false;
                    assert(factor_rank2(7, M, mc.fa, mc.fb));
                    // Find restriction ww in span(ru, rv) or span(fa, fb) killing 2 gates (need >= 3)!
                    bool found = false;
                    auto dpd = run_dp(e.q1, {ru, rv, mc.fa, mc.fb}, 3);
                    if (dpd.lb >= 3) { mc.killMode = 0; mc.cert = dpd.cert; found = true; }
                    if (!found) {
                        for (uint16_t ww : std::vector<uint16_t>{ru, rv, static_cast<uint16_t>(ru ^ rv)}) {
                            Pol4 q2 = restrict_pol(e.q1, ww);
                            uint16_t rfa = restrict_form(7, ww, mc.fa), rfb = restrict_form(7, ww, mc.fb);
                            std::vector<uint16_t> pf2; if (rfa && rfb && rfa != rfb) pf2 = {rfa, rfb};
                            auto dp2 = run_dp(q2, pf2, 3);
                            if (dp2.lb >= 3) {
                                mc.killMode = 1; mc.ww = ww; mc.q2 = q2; mc.isPR = false; mc.cert = dp2.cert; found = true; break;
                            }
                            if (!pf2.empty() && peel_restrict_find(q2, rfa, rfb, 2, mc.prD, mc.prW, mc.prCm, mc.cert, 3)) {
                                mc.killMode = 1; mc.ww = ww; mc.q2 = q2; mc.isPR = true; mc.prQ = restrict_pol(q2, mc.prW); found = true; break;
                            }
                        }
                    }
                    if (!found) {
                        for (uint16_t ww : std::vector<uint16_t>{mc.fa, mc.fb, static_cast<uint16_t>(mc.fa ^ mc.fb)}) {
                            Pol4 q2 = restrict_pol(e.q1, ww);
                            uint16_t rru = restrict_form(7, ww, ru), rrv = restrict_form(7, ww, rv);
                            std::vector<uint16_t> pf2; if (rru && rrv && rru != rrv) pf2 = {rru, rrv};
                            auto dp2 = run_dp(q2, pf2, 3);
                            if (dp2.lb >= 3) {
                                mc.killMode = 2; mc.ww = ww; mc.q2 = q2; mc.isPR = false; mc.cert = dp2.cert; found = true; break;
                            }
                            if (!pf2.empty() && peel_restrict_find(q2, rru, rrv, 2, mc.prD, mc.prW, mc.prCm, mc.cert, 3)) {
                                mc.killMode = 2; mc.ww = ww; mc.q2 = q2; mc.isPR = true; mc.prQ = restrict_pol(q2, mc.prW); found = true; break;
                            }
                        }
                    }
                    assert(found);
                }
                e.m1Cases.push_back(mc);
            }
        }
        s8P1Entries.push_back(e);
    }
    std::cerr << "[Aux4b] S8 P1 Claim3B built (255 entries, 100% verified)\n";

    if (!do_write) {
        std::cerr << "[O05] Dry run complete (pass --write to emit Lean files).\n";
        return 0;
    }

    // =========================================================================
    // 1. Emit lean/O05ColCert.lean
    // =========================================================================
    {
        std::ofstream out(out_dir + "/O05ColCert.lean");
        out << "import PolarOracleEngine\n\n";
        out << "/-! Certificate data for the 256-symmetry-compressed `O05` lower bound.\n";
        out << "    Generated by `experiments/o05_col_cert.cpp`. -/\n\n";
        out << "namespace BeyondStrassen.O05ColCert\n\n";
        out << "open BeyondStrassen.SharedTraceColCert\n";
        out << "open BeyondStrassen.PolarOracleEngine\n\n";
        out << "def o05Pol : Pol4Data := " << fmt_pol(base) << "\n";
        out << "def certO05Base : Cert4O := " << fmt_cert(baseDP.cert) << "\n";
        out << "def certO05SPlane : Cert4O := " << fmt_cert(sPlaneDP.cert) << "\n";
        out << "def certO05XPlane : Cert4O := " << fmt_cert(xPlaneDP.cert) << "\n";
        out << "def certO05AXPlane : Cert4O := " << fmt_cert(axPlaneDP.cert) << "\n\n";
        out << "structure GenEntry where\n  rows : List Nat\n  m0 : Nat\n  m1 : Nat\n  m2 : Nat\n  m3 : Nat\n\n";
        out << "structure SymNode where\n  parent : Nat\n  genIdx : Nat\n  rows : List Nat\n\n";
        out << "structure D3Entry where\n  a : Nat\n  b : Nat\n  c : Nat\n  b9 : Nat\n  c8 : Nat\n"
            << "  q1 : Pol4Data\n  q2 : Pol4Data\n  q3 : Pol4Data\n  cert : Cert4O\n\n";
        out << "structure D2SurvPlane where\n  u : Nat\n  v : Nat\n  isPR : Bool\n"
            << "  prD : Nat\n  prW : Nat\n  prCm : Nat\n  prQ : Pol4Data\n  cert : Cert4O\n\n";
        out << "structure D2Entry where\n  a : Nat\n  b : Nat\n  b9 : Nat\n"
            << "  q1 : Pol4Data\n  q2 : Pol4Data\n  isD0 : Bool\n  cert : Cert4O\n"
            << "  route2 : NatTree\n  planes2 : List D2SurvPlane\n\n";
        out << "structure C1SurvPlane where\n  u : Nat\n  v : Nat\n  kind : Nat\n"
            << "  prD : Nat\n  prW : Nat\n  prCm : Nat\n  prQ : Pol4Data\n  cert : Cert4O\n\n";
        out << "structure Claim1Entry where\n  rid : Nat\n  rep : Nat\n  q1 : Pol4Data\n"
            << "  isD0 : Bool\n  cert : Cert4O\n  route1 : NatTree\n  planes : List C1SurvPlane\n\n";
        out << "structure Claim3BEntry where\n  rid : Nat\n  rep : Nat\n  q1 : Pol4Data\n"
            << "  kind : Nat\n  cert : Cert4O\n  colW2 : Nat\n  colD2Id : Nat\n  colSym : Nat\n\n";
        out << "def numUsedSyms : Nat := " << syms.size() << "\n";
        out << "def numD3Orbs : Nat := " << d3Entries.size() << "\n";
        out << "def numD2D0Orbs : Nat := " << needD2_d0.size() << "\n";
        out << "def numD2Orbs : Nat := " << d2Entries.size() << "\n";
        out << "def symSwap311 : Nat := " << symSwap311 << "\n\n";
        out << "def reps1 : List Nat := " << fmt_u16_list(reps1) << "\n\n";
        out << "def getGen : Nat → GenEntry\n";
        for (int g = 0; g < 6; ++g) {
            std::vector<uint16_t> rv(gens[g].rows.begin(), gens[g].rows.end());
            out << "  | " << g << " => {rows:=" << fmt_u16_list(rv)
                << ",m0:=" << static_cast<int>(gens[g].outM[0])
                << ",m1:=" << static_cast<int>(gens[g].outM[1])
                << ",m2:=" << static_cast<int>(gens[g].outM[2])
                << ",m3:=" << static_cast<int>(gens[g].outM[3]) << "}\n";
        }
        out << "  | _ => {rows:=[],m0:=0,m1:=0,m2:=0,m3:=0}\n\n";

        out << "def getSym : Nat → SymNode\n";
        for (size_t i = 0; i < syms.size(); ++i) {
            std::vector<uint16_t> rv(syms[i].rows.begin(), syms[i].rows.end());
            out << "  | " << i << " => {parent:=" << syms[i].parent << ",genIdx:=" << syms[i].genIdx
                << ",rows:=" << fmt_u16_list(rv) << "}\n";
        }
        out << "  | _ => {parent:=0,genIdx:=0,rows:=[]}\n\n";

        out << "def orb1Tree : NatTree := " << fmt_nattree(orb1Vals, 0, 1024) << "\n\n";

        // Split getD3 into buckets of 64 so Lean LCNF compilation stays well under default heartbeats!
        int nD3 = static_cast<int>(d3Entries.size());
        int d3Buckets = (nD3 + 63) / 64;
        for (int b = 0; b < d3Buckets; ++b) {
            int lo = b * 64, hi = std::min(nD3, lo + 64);
            out << "def getD3_" << b << " : Nat → D3Entry\n";
            for (int i = lo; i < hi; ++i) {
                const auto &e = d3Entries[i];
                out << "  | " << (i - lo) << " => {a:=" << e.a << ",b:=" << e.b << ",c:=" << e.c
                    << ",b9:=" << e.b9 << ",c8:=" << e.c8
                    << ",q1:=" << fmt_pol(e.q1) << ",q2:=" << fmt_pol(e.q2) << ",q3:=" << fmt_pol(e.q3)
                    << ",cert:=" << fmt_cert(e.cert) << "}\n";
            }
            out << "  | _ => {a:=0,b:=0,c:=0,b9:=0,c8:=0,q1:={p0:=[],p1:=[],p2:=[],p3:=[]},"
                << "q2:={p0:=[],p1:=[],p2:=[],p3:=[]},q3:={p0:=[],p1:=[],p2:=[],p3:=[]},cert:=.zero}\n\n";
        }
        out << "def getD3 (i : Nat) : D3Entry :=\n  match i / 64 with\n";
        for (int b = 0; b < d3Buckets; ++b) out << "  | " << b << " => getD3_" << b << " (i % 64)\n";
        out << "  | _ => getD3_0 0\n\n";

        // Split getD2 into buckets of 64
        int nD2 = static_cast<int>(d2Entries.size());
        int d2Buckets = (nD2 + 63) / 64;
        for (int b = 0; b < d2Buckets; ++b) {
            int lo = b * 64, hi = std::min(nD2, lo + 64);
            out << "def getD2_" << b << " : Nat → D2Entry\n";
            for (int i = lo; i < hi; ++i) {
                const auto &e = d2Entries[i];
                out << "  | " << (i - lo) << " => {a:=" << e.a << ",b:=" << e.b << ",b9:=" << e.b9
                    << ",q1:=" << fmt_pol(e.q1) << ",q2:=" << fmt_pol(e.q2)
                    << ",isD0:=" << (e.isD0 ? "true" : "false")
                    << ",cert:=" << (e.isD0 ? fmt_cert(e.cert) : ".zero")
                    << ",route2:=" << (e.isD0 ? ".leaf 0" : fmt_nattree(e.route2, 0, 256))
                    << ",planes2:=[";
                for (size_t j = 0; j < e.planes2.size(); ++j) {
                    if (j) out << ",";
                    const auto &sp = e.planes2[j];
                    out << "{u:=" << sp.u << ",v:=" << sp.v << ",isPR:=" << (sp.isPR ? "true" : "false")
                        << ",prD:=" << sp.prD << ",prW:=" << sp.prW << ",prCm:=" << sp.prCm
                        << ",prQ:=" << (sp.isPR ? fmt_pol(sp.prQ) : "{p0:=[],p1:=[],p2:=[],p3:=[]}")
                        << ",cert:=" << fmt_cert(sp.cert) << "}";
                }
                out << "]}\n";
            }
            out << "  | _ => {a:=0,b:=0,b9:=0,q1:={p0:=[],p1:=[],p2:=[],p3:=[]},q2:={p0:=[],p1:=[],p2:=[],p3:=[]},"
                << "isD0:=true,cert:=.zero,route2:=.leaf 0,planes2:=[]}\n\n";
        }
        out << "def getD2 (i : Nat) : D2Entry :=\n  match i / 64 with\n";
        for (int b = 0; b < d2Buckets; ++b) out << "  | " << b << " => getD2_" << b << " (i % 64)\n";
        out << "  | _ => getD2_0 0\n\n";

        for (size_t i = 0; i < claim1.size(); ++i) {
            const auto &e = claim1[i];
            out << "def c1Entry_" << i << " : Claim1Entry := {rid:=" << e.rid << ",rep:=" << e.rep
                << ",q1:=" << fmt_pol(e.q1) << ",isD0:=" << (e.isD0 ? "true" : "false")
                << ",cert:=" << (e.isD0 ? fmt_cert(e.cert) : ".zero")
                << ",route1:=" << (e.isD0 ? ".leaf 0" : fmt_nattree(e.route1, 0, 512))
                << ",planes:=[";
            for (size_t j = 0; j < e.planes.size(); ++j) {
                if (j) out << ",";
                const auto &sp = e.planes[j];
                out << "{u:=" << sp.u << ",v:=" << sp.v << ",kind:=" << sp.kind
                    << ",prD:=" << sp.prD << ",prW:=" << sp.prW << ",prCm:=" << sp.prCm
                    << ",prQ:=" << (sp.kind == 1 ? fmt_pol(sp.prQ) : "{p0:=[],p1:=[],p2:=[],p3:=[]}")
                    << ",cert:=" << (sp.kind == 2 ? ".zero" : fmt_cert(sp.cert)) << "}";
            }
            out << "]}\n";
        }
        out << "def claim1List : List Claim1Entry := [";
        for (size_t i = 0; i < claim1.size(); ++i) { if (i) out << ","; out << "c1Entry_" << i; }
        out << "]\n\n";

        for (size_t i = 0; i < claim3B.size(); ++i) {
            const auto &e = claim3B[i];
            out << "def c3bEntry_" << i << " : Claim3BEntry := {rid:=" << e.rid << ",rep:=" << e.rep
                << ",q1:=" << fmt_pol(e.q1) << ",kind:=" << e.kind
                << ",cert:=" << (e.kind == 0 ? fmt_cert(e.cert) : ".zero")
                << ",colW2:=" << e.colW2 << ",colD2Id:=" << e.colD2Id << ",colSym:=" << e.colSym << "}\n";
        }
        out << "def claim3BList : List Claim3BEntry := [";
        for (size_t i = 0; i < claim3B.size(); ++i) { if (i) out << ","; out << "c3bEntry_" << i; }
        out << "]\n\n";

        out << "end BeyondStrassen.O05ColCert\n";
    }

    // =========================================================================
    // 2. Emit lean/O05ColCheckDefs.lean (defs + base/syms/orb1/claim3B proofs)
    // =========================================================================
    {
        std::ofstream out(out_dir + "/O05ColCheckDefs.lean");
        out << "import O05ColCert\n\n";
        out << "/-! Shared pure-kernel checker definitions and base proofs for `O05`.\n";
        out << "    Generated by `experiments/o05_col_cert.cpp`. -/\n\n";
        out << "namespace BeyondStrassen.O05ColCheck\n\n";
        out << "open BeyondStrassen.SharedTraceColCert\n";
        out << "open BeyondStrassen.SharedTraceColCheck\n";
        out << "open BeyondStrassen.PolarOracleEngine\n";
        out << "open BeyondStrassen.O05ColCert\n\n";
        out << "def treeLookup (t : NatTree) (depth idx : Nat) : Nat :=\n"
            << "  match depth, t with\n"
            << "  | 0, .leaf v => v\n"
            << "  | d + 1, .node l r =>\n"
            << "    let half := pow2 d\n"
            << "    if idx < half then treeLookup l d idx else treeLookup r d (idx - half)\n"
            << "  | _, _ => 0\n\n";
        out << "def inSpan2 (a b x : Nat) : Bool :=\n  (x == a) || (x == b) || (x == xor11 a b)\n\n";
        out << "def inSpan3 (a b c x : Nat) : Bool :=\n  let ab := xor11 a b\n"
            << "  (x == a) || (x == b) || (x == ab) || (x == c) || (x == xor11 a c) || (x == xor11 b c) || (x == xor11 ab c)\n\n";
        out << "def liftFormAux (piv f : Nat) : Nat → Nat → Nat → Nat → Nat\n"
            << "  | 0, _, _, acc => acc\n"
            << "  | rem + 1, i, ci, acc =>\n"
            << "    if i == piv then liftFormAux piv f rem (i + 1) ci acc\n"
            << "    else liftFormAux piv f rem (i + 1) (ci + 1) (if bit11 f ci then acc + pow2 i else acc)\n\n";
        out << "def liftForm (n w f : Nat) : Nat := liftFormAux (ctz11 w) f n 0 0 0\n\n";
        out << "def checkPeelRestrict (n : Nat) (P : Pol4Data) (u v d w cm : Nat) : Bool :=\n"
            << "  !dot11 u d && !dot11 v d &&\n"
            << "  checkPolRowEq n P 0 d (if b0 cm then w else 0) &&\n"
            << "  checkPolRowEq n P 1 d (if b1 cm then w else 0) &&\n"
            << "  checkPolRowEq n P 2 d (if b2 cm then w else 0) &&\n"
            << "  checkPolRowEq n P 3 d (if b3 cm then w else 0)\n\n";
        out << "def checkRangeBin (P : Nat → Bool) (lo hi : Nat) : Nat → Bool\n"
            << "  | 0 => if lo < hi then P lo else true\n"
            << "  | fuel + 1 =>\n"
            << "    if hi <= lo then true\n"
            << "    else if lo + 1 == hi then P lo\n"
            << "    else\n"
            << "      let mid := (lo + hi) / 2\n"
            << "      checkRangeBin P lo mid fuel && checkRangeBin P mid hi fuel\n\n";
        out << "theorem checkRangeBin_sound (P : Nat → Bool) (fuel lo hi i : Nat)\n"
            << "    (hf : hi - lo ≤ pow2 fuel) (h : checkRangeBin P lo hi fuel = true)\n"
            << "    (h1 : lo ≤ i) (h2 : i < hi) : P i = true := by\n"
            << "  induction fuel generalizing lo hi with\n"
            << "  | zero =>\n"
            << "    have hle : hi - lo ≤ 1 := by simpa [pow2] using hf\n"
            << "    have hlt : lo < hi := by omega\n"
            << "    have heq : i = lo := by omega\n"
            << "    subst heq; simpa [checkRangeBin, hlt] using h\n"
            << "  | succ d ih =>\n"
            << "    unfold checkRangeBin at h\n"
            << "    have hnotle : ¬ (hi ≤ lo) := by omega\n"
            << "    simp only [hnotle, ↓reduceIte] at h\n"
            << "    by_cases heq1 : lo + 1 = hi\n"
            << "    · simp only [heq1, beq_self_eq_true, ↓reduceIte] at h\n"
            << "      have : i = lo := by omega\n"
            << "      subst this; exact h\n"
            << "    · have hne1 : (lo + 1 == hi) = false := beq_eq_false_iff_ne.mpr heq1\n"
            << "      simp only [hne1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h\n"
            << "      have hp2 : pow2 (d + 1) = 2 * pow2 d := by\n"
            << "        rw [PolarOracleEngine.pow2_eq, PolarOracleEngine.pow2_eq, Nat.pow_succ]; omega\n"
            << "      rw [hp2] at hf\n"
            << "      by_cases hlt : i < (lo + hi) / 2\n"
            << "      · exact ih lo ((lo + hi) / 2) (by omega) h.1 h1 hlt\n"
            << "      · exact ih ((lo + hi) / 2) hi (by omega) h.2 (by omega) h2\n\n";
        out << "def idRows10 : List Nat := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]\n\n";
        out << "def checkGenSPlane (i : Nat) : Bool :=\n  let s := getGen i\n"
            << "  checkPolSym 10 o05Pol s.rows s.m0 s.m1 s.m2 s.m3 &&\n"
            << "  let a := actMat s.rows 4\n  let b := actMat s.rows 9\n"
            << "  inSpan2 4 9 a && inSpan2 4 9 b && (a != b)\n\n";
        out << "def checkSymNode (i : Nat) : Bool :=\n  let s := getSym i\n"
            << "  if i == 0 then s.rows == idRows10\n"
            << "  else (s.parent < i) && (s.genIdx < 6) &&\n"
            << "       (s.rows == (getSym s.parent).rows.map (actMat (getGen s.genIdx).rows))\n\n";
        out << "def checkOrb1Entry (w : Nat) : Bool :=\n  let packed := treeLookup orb1Tree 10 w\n"
            << "  let rid := packed / 2048\n  let sid := packed % 2048\n  let rep := reps1.getD rid 0\n"
            << "  (rid < 46) && (sid < numUsedSyms) && (actMat (getSym sid).rows w == rep)\n\n";
        out << "def checkD3Entry (i : Nat) : Bool :=\n  let e := getD3 i\n"
            << "  (0 < e.a) && (e.a < 1024) && (0 < e.b) && (e.b < 1024) && (0 < e.c) && (e.c < 1024) &&\n"
            << "  (e.b9 == restrictForm 10 e.a e.b) && (0 < e.b9) && (e.b9 < 512) &&\n"
            << "  (e.c8 == restrictForm 9 e.b9 (restrictForm 10 e.a e.c)) && (0 < e.c8) && (e.c8 < 256) &&\n"
            << "  checkRestrictPol 10 o05Pol e.q1 e.a &&\n"
            << "  checkRestrictPol 9 e.q1 e.q2 e.b9 &&\n"
            << "  checkRestrictPol 8 e.q2 e.q3 e.c8 &&\n"
            << "  (certOBound e.cert == 5) && checkCert4O 7 e.q3 [] 4 [1, 2, 4, 8] e.cert\n\n";
        out << "def checkRoute2Norm (a b b9 : Nat) (rt : NatTree) (w : Nat) : Bool :=\n"
            << "  let pk := treeLookup rt 8 w\n  if pk == 0 then true else\n"
            << "    let id3 := pk / 2048 - 1\n    let sid := pk % 2048\n"
            << "    let d3 := getD3 id3\n    let s := getSym sid\n"
            << "    let w10 := liftForm 10 a (liftForm 9 b9 w)\n"
            << "    let ma := actMat s.rows a\n    let mb := actMat s.rows b\n    let mw := actMat s.rows w10\n"
            << "    (id3 < numD3Orbs) && (sid < numUsedSyms) &&\n"
            << "    inSpan3 d3.a d3.b d3.c ma && inSpan3 d3.a d3.b d3.c mb && inSpan3 d3.a d3.b d3.c mw &&\n"
            << "    (ma != mb) && (mw != ma) && (mw != mb) && (mw != xor11 ma mb)\n\n";
        out << "def hasPlane2 (ps : List D2SurvPlane) (u v : Nat) : Bool :=\n"
            << "  ps.any (fun p => (p.u == u) && (p.v == v))\n\n";
        out << "def checkRoute2PlaneRow (rt : NatTree) (ps : List D2SurvPlane) (u : Nat) : Bool :=\n"
            << "  if treeLookup rt 8 u == 0 then\n    checkRangeBin (fun v =>\n      let uv := xor11 u v\n"
            << "      if (v < uv) && (treeLookup rt 8 v == 0) && (treeLookup rt 8 uv == 0) then hasPlane2 ps u v else true)\n"
            << "      (u + 1) 256 8\n  else true\n\n";
        out << "def checkD2Entry (i : Nat) : Bool :=\n  let e := getD2 i\n"
            << "  (0 < e.a) && (e.a < 1024) && (0 < e.b) && (e.b < 1024) &&\n"
            << "  (e.b9 == restrictForm 10 e.a e.b) && (0 < e.b9) && (e.b9 < 512) &&\n"
            << "  checkRestrictPol 10 o05Pol e.q1 e.a &&\n  checkRestrictPol 9 e.q1 e.q2 e.b9 &&\n"
            << "  if e.isD0 then (certOBound e.cert == 6) && checkCert4O 8 e.q2 [] 4 [1, 2, 4, 8] e.cert\n"
            << "  else\n    checkRangeBin (checkRoute2Norm e.a e.b e.b9 e.route2) 1 256 8 &&\n"
            << "    checkRangeBin (checkRoute2PlaneRow e.route2 e.planes2) 1 256 8 &&\n"
            << "    e.planes2.all (fun p =>\n      (0 < p.u) && (p.u < 256) && (0 < p.v) && (p.v < 256) && (p.u != p.v) &&\n"
            << "      if p.isPR then\n        (0 < p.prW) && (p.prW < 256) && inSpan2 p.u p.v p.prW &&\n"
            << "        (0 < p.prD) && (p.prD < 256) && (0 < p.prCm) && (p.prCm < 16) &&\n"
            << "        checkPeelRestrict 8 e.q2 p.u p.v p.prD p.prW p.prCm &&\n"
            << "        checkRestrictPol 8 e.q2 p.prQ p.prW &&\n"
            << "        (certOBound p.cert == 4) && checkCert4O 7 p.prQ [] 4 [1, 2, 4, 8] p.cert\n"
            << "      else (certOBound p.cert == 5) && checkCert4O 8 e.q2 [p.u, p.v] 4 [1, 2, 4, 8] p.cert)\n\n";
        out << "def checkRoute1Norm (rep : Nat) (rt : NatTree) (w : Nat) : Bool :=\n"
            << "  let pk := treeLookup rt 9 w\n  if pk == 0 then true else\n"
            << "    let id2 := pk / 2048 - 1\n    let sid := pk % 2048\n"
            << "    let d2 := getD2 id2\n    let s := getSym sid\n"
            << "    let w10 := liftForm 10 rep w\n"
            << "    let mr := actMat s.rows rep\n    let mw := actMat s.rows w10\n"
            << "    (id2 < numD2Orbs) && (sid < numUsedSyms) &&\n"
            << "    inSpan2 d2.a d2.b mr && inSpan2 d2.a d2.b mw && (mr != mw)\n\n";
        out << "def hasPlane1 (ps : List C1SurvPlane) (u v : Nat) : Bool :=\n"
            << "  ps.any (fun p => (p.u == u) && (p.v == v))\n\n";
        out << "def checkRoute1PlaneRow (rt : NatTree) (ps : List C1SurvPlane) (u : Nat) : Bool :=\n"
            << "  if treeLookup rt 9 u == 0 then\n    checkRangeBin (fun v =>\n      let uv := xor11 u v\n"
            << "      if (v < uv) && (treeLookup rt 9 v == 0) && (treeLookup rt 9 uv == 0) then hasPlane1 ps u v else true)\n"
            << "      (u + 1) 512 9\n  else true\n\n";
        out << "def checkClaim1Entry (e : Claim1Entry) : Bool :=\n"
            << "  (e.rid < 46) && (e.rep == reps1.getD e.rid 0) && (0 < e.rep) && (e.rep < 1024) &&\n"
            << "  checkRestrictPol 10 o05Pol e.q1 e.rep &&\n"
            << "  if e.isD0 then (certOBound e.cert == 7) && checkCert4O 9 e.q1 [] 4 [1, 2, 4, 8] e.cert\n"
            << "  else\n    checkRangeBin (checkRoute1Norm e.rep e.route1) 1 512 9 &&\n"
            << "    checkRangeBin (checkRoute1PlaneRow e.route1 e.planes) 1 512 9 &&\n"
            << "    e.planes.all (fun p =>\n      (0 < p.u) && (p.u < 512) && (0 < p.v) && (p.v < 512) && (p.u != p.v) &&\n"
            << "      if p.kind == 0 then (certOBound p.cert == 6) && checkCert4O 9 e.q1 [p.u, p.v] 4 [1, 2, 4, 8] p.cert\n"
            << "      else if p.kind == 1 then\n"
            << "        (0 < p.prW) && (p.prW < 512) && inSpan2 p.u p.v p.prW &&\n"
            << "        (0 < p.prD) && (p.prD < 512) && (0 < p.prCm) && (p.prCm < 16) &&\n"
            << "        checkPeelRestrict 9 e.q1 p.u p.v p.prD p.prW p.prCm &&\n"
            << "        checkRestrictPol 9 e.q1 p.prQ p.prW &&\n"
            << "        (certOBound p.cert == 5) && checkCert4O 8 p.prQ [] 4 [1, 2, 4, 8] p.cert\n"
            << "      else if p.kind == 2 then\n"
            << "        ((e.rep == 2) || (e.rep == 6)) && (p.u == 2) && ((p.v == 137) || (p.v == 393))\n"
            << "      else false)\n\n";
        out << "def checkClaim3BEntry (e : Claim3BEntry) : Bool :=\n"
            << "  let r1 := restrictForm 10 e.rep 4\n  let r2 := restrictForm 10 e.rep 9\n"
            << "  (e.rid < 46) && (e.rep == reps1.getD e.rid 0) && (0 < e.rep) && (e.rep < 1024) &&\n"
            << "  checkRestrictPol 10 o05Pol e.q1 e.rep &&\n"
            << "  if e.kind == 0 then\n"
            << "    if (r1 != 0) && (r2 != 0) && (r1 != r2) then\n"
            << "      (certOBound e.cert == 6) && checkCert4O 9 e.q1 [r1, r2] 4 [1, 2, 4, 8] e.cert\n"
            << "    else (certOBound e.cert == 6) && checkCert4O 9 e.q1 [] 4 [1, 2, 4, 8] e.cert\n"
            << "  else if e.kind == 1 then\n"
            << "    (e.rep == 8) || (e.rep == 64) || (e.rep == 65) || (e.rep == 128)\n"
            << "  else if e.kind == 3 then\n"
            << "    let d2 := getD2 e.colD2Id\n    let s := getSym e.colSym\n"
            << "    let w10 := liftForm 10 e.rep e.colW2\n"
            << "    let mr := actMat s.rows e.rep\n    let mw := actMat s.rows w10\n"
            << "    (0 < e.colW2) && (e.colW2 < 512) && inSpan2 r1 r2 e.colW2 &&\n"
            << "    (e.colD2Id < numD2Orbs) && (e.colSym < numUsedSyms) &&\n"
            << "    inSpan2 d2.a d2.b mr && inSpan2 d2.a d2.b mw && (mr != mw)\n"
            << "  else false\n\n";

        out << "theorem o05Base_ok : certOBound certO05Base = 7 ∧ checkCert4O 10 o05Pol [] 4 [1, 2, 4, 8] certO05Base = true := ⟨rfl, rfl⟩\n";
        out << "theorem o05SPlane_ok : certOBound certO05SPlane = 6 ∧ checkCert4O 10 o05Pol [4, 9] 4 [1, 2, 4, 8] certO05SPlane = true := ⟨rfl, rfl⟩\n";
        out << "theorem o05XPlane_ok : certOBound certO05XPlane = 7 ∧ checkCert4O 10 o05Pol [64, 128] 4 [1, 2, 4, 8] certO05XPlane = true := ⟨rfl, rfl⟩\n";
        out << "theorem o05AXPlane_ok : certOBound certO05AXPlane = 7 ∧ checkCert4O 10 o05Pol [65, 128] 4 [1, 2, 4, 8] certO05AXPlane = true := ⟨rfl, rfl⟩\n\n";
        out << "theorem gens_ok : checkRangeBin checkGenSPlane 0 6 3 = true := rfl\n";
        out << "theorem syms_ok_0 : checkRangeBin checkSymNode 0 128 7 = true := rfl\n";
        out << "theorem syms_ok_128 : checkRangeBin checkSymNode 128 256 7 = true := rfl\n";
        out << "theorem orb1_ok : checkRangeBin checkOrb1Entry 1 1024 10 = true := rfl\n\n";
        for (size_t i = 0; i < claim3B.size(); ++i)
            out << "theorem c3b_ok_" << i << " : checkClaim3BEntry c3bEntry_" << i << " = true := rfl\n";
        out << "\ntheorem allGens_ok (i : Nat) (hi : i < 6) : checkGenSPlane i = true :=\n"
            << "  checkRangeBin_sound checkGenSPlane 3 0 6 i (by decide) gens_ok (Nat.zero_le i) hi\n\n";
        out << "theorem allSyms_ok (i : Nat) (hi : i < numUsedSyms) : checkSymNode i = true := by\n"
            << "  by_cases h128 : i < 128\n"
            << "  · exact checkRangeBin_sound checkSymNode 7 0 128 i (by decide) syms_ok_0 (Nat.zero_le i) h128\n"
            << "  · exact checkRangeBin_sound checkSymNode 7 128 256 i (by decide) syms_ok_128 (by omega) hi\n\n";
        out << "theorem allOrb1_ok (w : Nat) (hw0 : 0 < w) (hw : w < 1024) : checkOrb1Entry w = true :=\n"
            << "  checkRangeBin_sound checkOrb1Entry 10 1 1024 w (by decide) orb1_ok hw0 hw\n\n";
        out << "theorem allClaim3B_ok : claim3BList.all checkClaim3BEntry = true := by\n"
            << "  simp [claim3BList";
        for (size_t i = 0; i < claim3B.size(); ++i) out << ", c3b_ok_" << i;
        out << "]\n\n";
        out << "end BeyondStrassen.O05ColCheck\n";
    }

    // Helper to emit a chunked checkRangeBin dispatcher
    auto emit_chunk_file = [&](const std::string &modName, const std::string &checkFn,
                               const std::string &pfx, int loAll, int hiAll, int chunkSz, int fuel,
                               const std::string &thmName, const std::vector<bool> &isSingle = {}) {
        std::ofstream out(out_dir + "/" + modName + ".lean");
        out << "import O05ColCheckDefs\n\n";
        out << "/-! Parallel pure-kernel `rfl` check shard `" << modName << "` for `O05`.\n";
        out << "    Generated by `experiments/o05_col_cert.cpp`. -/\n\n";
        out << "namespace BeyondStrassen.O05ColCheck\n\n";
        out << "open BeyondStrassen.O05ColCert\n\n";
        std::vector<std::pair<int, int>> chunks;
        int cur = loAll;
        while (cur < hiAll) {
            if (!isSingle.empty() && isSingle[cur]) {
                chunks.push_back({cur, cur + 1}); cur += 1;
            } else {
                int end = std::min(hiAll, cur + chunkSz);
                if (!isSingle.empty()) {
                    for (int k = cur; k < end; ++k) if (isSingle[k]) { end = k; break; }
                }
                chunks.push_back({cur, end}); cur = end;
            }
        }
        for (auto &[a, b] : chunks) {
            out << "theorem " << pfx << "_" << a << " : checkRangeBin " << checkFn << " "
                << a << " " << b << " " << fuel << " = true := rfl\n";
        }
        out << "\ntheorem " << thmName << " (i : Nat) (h1 : " << loAll << " ≤ i) (h2 : i < " << hiAll
            << ") : " << checkFn << " i = true := by\n";
        for (size_t idx = 0; idx < chunks.size(); ++idx) {
            int a = chunks[idx].first, b = chunks[idx].second;
            if (idx + 1 < chunks.size()) {
                out << "  if h" << b << " : i < " << b << " then\n"
                    << "    exact checkRangeBin_sound " << checkFn << " " << fuel << " " << a << " " << b
                    << " i (by decide) " << pfx << "_" << a << " (by omega) h" << b << "\n  else\n";
            } else {
                out << "  exact checkRangeBin_sound " << checkFn << " " << fuel << " " << a << " " << b
                    << " i (by decide) " << pfx << "_" << a << " (by omega) h2\n";
            }
        }
        out << "\nend BeyondStrassen.O05ColCheck\n";
    };

    // =========================================================================
    // 3-6. Emit 4 balanced parallel check shards O05ColCheck1..4.lean
    // =========================================================================
    int nD3 = static_cast<int>(d3Entries.size());
    int nD2 = static_cast<int>(d2Entries.size());
    int midD3 = nD3 / 2;
    int midD2 = static_cast<int>(needD2_d0.size()) / 2;
    std::vector<bool> d2Single(nD2, false);
    for (int i = static_cast<int>(needD2_d0.size()); i < nD2; ++i) d2Single[i] = true;

    // Shard 1: D3 [0 .. midD3)
    emit_chunk_file("O05ColCheck1", "checkD3Entry", "d3_ok", 0, midD3, 64, 6, "allD3_ok_1");
    // Shard 2: D3 [midD3 .. nD3)
    emit_chunk_file("O05ColCheck2", "checkD3Entry", "d3_ok", midD3, nD3, 64, 6, "allD3_ok_2");
    // Shard 3: D2 [0 .. midD2) + first half of d1
    emit_chunk_file("O05ColCheck3", "checkD2Entry", "d2_ok", 0, midD2, 16, 4, "allD2_ok_1", d2Single);
    // Shard 4: D2 [midD2 .. nD2) + all Claim1!
    {
        std::ofstream out(out_dir + "/O05ColCheck4.lean");
        out << "import O05ColCheckDefs\n\n";
        out << "/-! Parallel pure-kernel `rfl` check shard `O05ColCheck4` (`D2` part 2 + `Claim1`) for `O05`.\n";
        out << "    Generated by `experiments/o05_col_cert.cpp`. -/\n\n";
        out << "namespace BeyondStrassen.O05ColCheck\n\n";
        out << "open BeyondStrassen.SharedTraceColCheck\n";
        out << "open BeyondStrassen.PolarOracleEngine\n";
        out << "open BeyondStrassen.O05ColCert\n\n";
        std::vector<std::pair<int, int>> chunks;
        int cur = midD2;
        while (cur < nD2) {
            if (d2Single[cur]) { chunks.push_back({cur, cur + 1}); cur += 1; }
            else {
                int end = std::min(nD2, cur + 16);
                for (int k = cur; k < end; ++k) if (d2Single[k]) { end = k; break; }
                chunks.push_back({cur, end}); cur = end;
            }
        }
        for (auto &[a, b] : chunks) {
            out << "theorem d2_ok_" << a << " : checkRangeBin checkD2Entry " << a << " " << b << " 4 = true := rfl\n";
        }
        out << "\n";
        out << "private theorem claim1_combine (e : Claim1Entry) (hd0 : e.isD0 = false)\n"
            << "    (h0 : ((e.rid < 46) && (e.rep == reps1.getD e.rid 0) && (0 < e.rep) && (e.rep < 1024) && checkRestrictPol 10 o05Pol e.q1 e.rep) = true)\n"
            << "    (hr1 : checkRangeBin (checkRoute1Norm e.rep e.route1) 1 256 8 = true)\n"
            << "    (hr2 : checkRangeBin (checkRoute1Norm e.rep e.route1) 256 512 8 = true)\n"
            << "    (hp1 : checkRangeBin (checkRoute1PlaneRow e.route1 e.planes) 1 256 8 = true)\n"
            << "    (hp2 : checkRangeBin (checkRoute1PlaneRow e.route1 e.planes) 256 512 8 = true)\n"
            << "    (hps : e.planes.all (fun p => (0 < p.u) && (p.u < 512) && (0 < p.v) && (p.v < 512) && (p.u != p.v) &&\n"
            << "      if p.kind == 0 then (certOBound p.cert == 6) && checkCert4O 9 e.q1 [p.u, p.v] 4 [1, 2, 4, 8] p.cert\n"
            << "      else if p.kind == 1 then (0 < p.prW) && (p.prW < 512) && inSpan2 p.u p.v p.prW &&\n"
            << "        (0 < p.prD) && (p.prD < 512) && (0 < p.prCm) && (p.prCm < 16) &&\n"
            << "        checkPeelRestrict 9 e.q1 p.u p.v p.prD p.prW p.prCm && checkRestrictPol 9 e.q1 p.prQ p.prW &&\n"
            << "        (certOBound p.cert == 5) && checkCert4O 8 p.prQ [] 4 [1, 2, 4, 8] p.cert\n"
            << "      else if p.kind == 2 then ((e.rep == 2) || (e.rep == 6)) && (p.u == 2) && ((p.v == 137) || (p.v == 393))\n"
            << "      else false) = true) :\n"
            << "    checkClaim1Entry e = true := by\n"
            << "  unfold checkClaim1Entry\n"
            << "  rw [hd0]; simp only [Bool.false_eq_true, ↓reduceIte]\n"
            << "  have hrb : ∀ P : Nat → Bool, checkRangeBin P 1 512 9 = (checkRangeBin P 1 256 8 && checkRangeBin P 256 512 8) := fun _ => rfl\n"
            << "  rw [hrb (checkRoute1Norm e.rep e.route1), hrb (checkRoute1PlaneRow e.route1 e.planes)]\n"
            << "  simp only [Bool.and_eq_true] at h0 ⊢\n"
            << "  exact ⟨h0, ⟨⟨hr1, hr2⟩, ⟨hp1, hp2⟩⟩, hps⟩\n\n";
        for (size_t i = 0; i < claim1.size(); ++i) {
            if (claim1[i].isD0) {
                out << "theorem c1_ok_" << i << " : checkClaim1Entry c1Entry_" << i << " = true := rfl\n";
            } else {
                out << "private theorem c1_r1a_" << i << " : checkRangeBin (checkRoute1Norm c1Entry_" << i << ".rep c1Entry_" << i << ".route1) 1 256 8 = true := rfl\n";
                out << "private theorem c1_r1b_" << i << " : checkRangeBin (checkRoute1Norm c1Entry_" << i << ".rep c1Entry_" << i << ".route1) 256 512 8 = true := rfl\n";
                out << "private theorem c1_p1a_" << i << " : checkRangeBin (checkRoute1PlaneRow c1Entry_" << i << ".route1 c1Entry_" << i << ".planes) 1 256 8 = true := rfl\n";
                out << "private theorem c1_p1b_" << i << " : checkRangeBin (checkRoute1PlaneRow c1Entry_" << i << ".route1 c1Entry_" << i << ".planes) 256 512 8 = true := rfl\n";
                out << "theorem c1_ok_" << i << " : checkClaim1Entry c1Entry_" << i << " = true :=\n"
                    << "  claim1_combine c1Entry_" << i << " rfl rfl c1_r1a_" << i << " c1_r1b_" << i
                    << " c1_p1a_" << i << " c1_p1b_" << i << " rfl\n";
            }
        }
        out << "\ntheorem allD2_ok_2 (i : Nat) (h1 : " << midD2 << " ≤ i) (h2 : i < " << nD2
            << ") : checkD2Entry i = true := by\n";
        std::function<void(size_t, size_t, int)> emit_bin = [&](size_t l, size_t r, int ind) {
            std::string pad(ind, ' ');
            if (l + 1 == r) {
                int a = chunks[l].first, b = chunks[l].second;
                out << pad << "exact checkRangeBin_sound checkD2Entry 4 " << a << " " << b
                    << " i (by decide) d2_ok_" << a << " (by omega) (by omega)\n";
            } else {
                size_t m = (l + r) / 2;
                int midVal = chunks[m].first;
                out << pad << "if hm" << l << "_" << r << " : i < " << midVal << " then\n";
                emit_bin(l, m, ind + 2);
                out << pad << "else\n";
                emit_bin(m, r, ind + 2);
            }
        };
        emit_bin(0, chunks.size(), 2);
        out << "\ntheorem allClaim1_ok : claim1List.all checkClaim1Entry = true := by\n  simp [claim1List";
        for (size_t i = 0; i < claim1.size(); ++i) out << ", c1_ok_" << i;
        out << "]\n\n";
        out << "end BeyondStrassen.O05ColCheck\n";
    }

    // =========================================================================
    // 7. Emit lean/O05AuxCert.lean
    // =========================================================================
    {
        std::ofstream out(out_dir + "/O05AuxCert.lean");
        out << "import PolarOracleEngine\n\n";
        out << "/-! Auxiliary small-system certificates for `O05` (`0x6|_{0x111}`, `B0`, `S7`+`Leaf1`, `S8`+`S8_P1`).\n";
        out << "    Generated by `experiments/o05_col_cert.cpp`. -/\n\n";
        out << "namespace BeyondStrassen.O05AuxCert\n\n";
        out << "open BeyondStrassen.SharedTraceColCert\n";
        out << "open BeyondStrassen.PolarOracleEngine\n\n";
        out << "mutual\n"
            << "inductive PurePlane where\n"
            << "  | dp (u v : Nat) (cert : Cert4O)\n"
            << "  | pr (u v prD prW prCm : Nat) (prQ : Pol4Data) (cert : Cert4O)\n"
            << "  | col (u v colW : Nat) (colQ : Pol4Data) (sub : PureProof)\n\n"
            << "inductive PureProof where\n"
            << "  | dp (cert : Cert4O)\n"
            << "  | d1 (wCerts : List (Nat × Pol4Data × PureProof)) (pCerts : List PurePlane)\n"
            << "end\n\n";
        out << "structure SmallGen where\n  rows : List Nat\n  m0 : Nat\n  m1 : Nat\n  m2 : Nat\n  m3 : Nat\n\n";
        out << "structure SmallSym where\n  parent : Nat\n  genIdx : Nat\n  rows : List Nat\n\n";
        out << "structure S8M1Case where\n  m : Nat\n  useG : Bool\n  isRankGe4 : Bool\n"
            << "  fa : Nat\n  fb : Nat\n  killMode : Nat\n  ww : Nat\n  q2 : Pol4Data\n"
            << "  isPR : Bool\n  prD : Nat\n  prW : Nat\n  prCm : Nat\n  prQ : Pol4Data\n  cert : Cert4O\n\n";
        out << "structure S8P1Entry where\n  w : Nat\n  q1 : Pol4Data\n  kind : Nat\n"
            << "  prD : Nat\n  prW : Nat\n  prCm : Nat\n  prQ : Pol4Data\n  cert : Cert4O\n"
            << "  m1Cases : List S8M1Case\n\n";

        // Aux 1: 0x6|_{0x111} (bucketed by w for O(1) lookup depth!)
        out << "def aux06Pol : Pol4Data := " << fmt_pol(aux06Pol) << "\n";
        {
            std::map<uint16_t, std::shared_ptr<PureNode>> wmap;
            for (auto &wc : aux06Proof->wCerts) wmap[wc.first] = wc.second;
            for (int b = 0; b < 4; ++b) {
                out << "def getAux06W_b" << b << " : Nat → Option (Pol4Data × PureProof)\n";
                for (int w = b * 64; w < (b + 1) * 64; ++w) {
                    auto it = wmap.find(static_cast<uint16_t>(w));
                    if (it != wmap.end())
                        out << "  | " << w << " => some (" << fmt_pol(it->second->pol) << "," << fmt_pure_node(*it->second) << ")\n";
                }
                out << "  | _ => none\n";
            }
            out << "def getAux06W (w : Nat) : Option (Pol4Data × PureProof) :=\n"
                << "  match w / 64 with\n  | 0 => getAux06W_b0 w\n  | 1 => getAux06W_b1 w\n"
                << "  | 2 => getAux06W_b2 w\n  | 3 => getAux06W_b3 w\n  | _ => none\n";
            out << "def aux06Planes : List PurePlane := [";
            for (size_t i = 0; i < aux06Proof->pCerts.size(); ++i) {
                if (i) out << ",";
                const auto &pl = aux06Proof->pCerts[i];
                if (pl.kind == 0)
                    out << "(.dp " << pl.u << " " << pl.v << " " << fmt_cert(pl.cert) << ")";
                else if (pl.kind == 1)
                    out << "(.pr " << pl.u << " " << pl.v << " " << pl.prD << " " << pl.prW << " "
                        << pl.prCm << " " << fmt_pol(pl.prQ) << " " << fmt_cert(pl.cert) << ")";
                else
                    out << "(.col " << pl.u << " " << pl.v << " " << pl.colW << " "
                        << fmt_pol(pl.colSub->pol) << " " << fmt_pure_node(*pl.colSub) << ")";
            }
            out << "]\n\n";
        }

        // Aux 2: B0
        out << "def b0Pol : Pol4Data := " << fmt_pol(b0Pol) << "\n";
        out << "def b0Proof : PureProof := " << fmt_pure_node(*b0Proof) << "\n\n";

        // Aux 3: S7 + Leaf1
        out << "def s7Pol : Pol4Data := " << fmt_pol(s7Pol) << "\n";
        out << "def leaf1Pol : Pol4Data := " << fmt_pol(leaf1Pol) << "\n";
        out << "def leaf1Proof : PureProof := " << fmt_pure_node(*leaf1Proof) << "\n";
        out << "def s7Reps : List Nat := " << fmt_u16_list(s7Reps) << "\n";
        out << "def getS7Gen : Nat → SmallGen\n";
        for (int g = 0; g < 3; ++g)
            out << "  | " << g << " => {rows:=" << fmt_u16_list(s7Gens[g])
                << ",m0:=" << static_cast<int>(s7GenM[g][0]) << ",m1:=" << static_cast<int>(s7GenM[g][1])
                << ",m2:=" << static_cast<int>(s7GenM[g][2]) << ",m3:=" << static_cast<int>(s7GenM[g][3]) << "}\n";
        out << "  | _ => {rows:=[],m0:=0,m1:=0,m2:=0,m3:=0}\n";
        out << "def getS7Sym : Nat → SmallSym\n";
        for (size_t i = 0; i < s7Syms.size(); ++i)
            out << "  | " << i << " => {parent:=" << s7Syms[i].parent << ",genIdx:=" << s7Syms[i].genIdx
                << ",rows:=" << fmt_u16_list(s7Syms[i].rows) << "}\n";
        out << "  | _ => {parent:=0,genIdx:=0,rows:=[]}\n";
        out << "def s7OrbList : List (Nat × Nat) := [";
        for (int w = 0; w < 128; ++w) {
            if (w) out << ",";
            if (w == 0) out << "(0,0)";
            else out << "(" << s7RepOf[w] << "," << s7SymOf[w] << ")";
        }
        out << "]\n";
        for (size_t i = 0; i < s7RepProofs.size(); ++i) {
            int rid = s7RepProofs[i].first;
            out << "def s7RepP_" << i << " : Nat × Nat × Pol4Data × PureProof := ("
                << rid << "," << s7Reps[rid] << "," << fmt_pol(s7RepProofs[i].second->pol) << ","
                << fmt_pure_node(*s7RepProofs[i].second) << ")\n";
        }
        out << "def s7RepProofList : List (Nat × Nat × Pol4Data × PureProof) := [";
        for (size_t i = 0; i < s7RepProofs.size(); ++i) { if (i) out << ","; out << "s7RepP_" << i; }
        out << "]\n";
        out << "def s7BasePlanes : List PurePlane := [";
        for (size_t i = 0; i < s7BasePlanes.size(); ++i) {
            if (i) out << ",";
            const auto &pl = s7BasePlanes[i];
            if (pl.kind == 0) out << "(.dp " << pl.u << " " << pl.v << " " << fmt_cert(pl.cert) << ")";
            else out << "(.pr " << pl.u << " " << pl.v << " " << pl.prD << " " << pl.prW << " "
                     << pl.prCm << " " << fmt_pol(pl.prQ) << " " << fmt_cert(pl.cert) << ")";
        }
        out << "]\n\n";

        // Aux 4: S8 + S8 P1 Claim 3B
        out << "def s8Pol : Pol4Data := " << fmt_pol(s8Pol) << "\n";
        out << "def certS8Base : Cert4O := " << fmt_cert(s8BaseDP.cert) << "\n";
        out << "def certS8P1 : Cert4O := " << fmt_cert(s8P1DP.cert) << "\n";
        out << "def s8Reps : List Nat := " << fmt_u16_list(s8Reps) << "\n";
        out << "def getS8Gen : Nat → SmallGen\n";
        for (int g = 0; g < 4; ++g)
            out << "  | " << g << " => {rows:=" << fmt_u16_list(s8Gens[g])
                << ",m0:=" << static_cast<int>(s8GenM[g][0]) << ",m1:=" << static_cast<int>(s8GenM[g][1])
                << ",m2:=" << static_cast<int>(s8GenM[g][2]) << ",m3:=" << static_cast<int>(s8GenM[g][3]) << "}\n";
        out << "  | _ => {rows:=[],m0:=0,m1:=0,m2:=0,m3:=0}\n";
        out << "def getS8Sym : Nat → SmallSym\n";
        for (size_t i = 0; i < s8Syms.size(); ++i)
            out << "  | " << i << " => {parent:=" << s8Syms[i].parent << ",genIdx:=" << s8Syms[i].genIdx
                << ",rows:=" << fmt_u16_list(s8Syms[i].rows) << "}\n";
        out << "  | _ => {parent:=0,genIdx:=0,rows:=[]}\n";
        out << "def s8OrbList : List (Nat × Nat) := [";
        for (int w = 0; w < 256; ++w) {
            if (w) out << ",";
            if (w == 0) out << "(0,0)";
            else out << "(" << s8RepOf[w] << "," << s8SymOf[w] << ")";
        }
        out << "]\n";
        for (size_t i = 0; i < s8RepProofs.size(); ++i) {
            int rid = s8RepProofs[i].first;
            out << "def s8RepP_" << i << " : Nat × Nat × Pol4Data × PureProof := ("
                << rid << "," << s8Reps[rid] << "," << fmt_pol(s8RepProofs[i].second->pol) << ","
                << fmt_pure_node(*s8RepProofs[i].second) << ")\n";
        }
        out << "def s8RepProofList : List (Nat × Nat × Pol4Data × PureProof) := [";
        for (size_t i = 0; i < s8RepProofs.size(); ++i) { if (i) out << ","; out << "s8RepP_" << i; }
        out << "]\n";
        out << "def s8BasePlanes : List PurePlane := [";
        for (size_t i = 0; i < s8BasePlanes.size(); ++i) {
            if (i) out << ",";
            const auto &pl = s8BasePlanes[i];
            if (pl.kind == 0) out << "(.dp " << pl.u << " " << pl.v << " " << fmt_cert(pl.cert) << ")";
            else out << "(.pr " << pl.u << " " << pl.v << " " << pl.prD << " " << pl.prW << " "
                     << pl.prCm << " " << fmt_pol(pl.prQ) << " " << fmt_cert(pl.cert) << ")";
        }
        out << "]\n\n";

        out << "def getS8P1 : Nat → S8P1Entry\n";
        for (size_t i = 0; i < s8P1Entries.size(); ++i) {
            const auto &e = s8P1Entries[i];
            out << "  | " << e.w << " => {w:=" << e.w << ",q1:=" << fmt_pol(e.q1) << ",kind:=" << e.kind
                << ",prD:=" << e.prD << ",prW:=" << e.prW << ",prCm:=" << e.prCm
                << ",prQ:=" << (e.kind == 1 ? fmt_pol(e.prQ) : "{p0:=[],p1:=[],p2:=[],p3:=[]}")
                << ",cert:=" << ((e.kind == 0 || e.kind == 1) ? fmt_cert(e.cert) : ".zero")
                << ",m1Cases:=[";
            for (size_t j = 0; j < e.m1Cases.size(); ++j) {
                if (j) out << ",";
                const auto &mc = e.m1Cases[j];
                out << "{m:=" << mc.m << ",useG:=" << (mc.useG ? "true" : "false")
                    << ",isRankGe4:=" << (mc.isRankGe4 ? "true" : "false")
                    << ",fa:=" << mc.fa << ",fb:=" << mc.fb << ",killMode:=" << mc.killMode
                    << ",ww:=" << mc.ww
                    << ",q2:=" << ((mc.killMode == 1 || mc.killMode == 2) ? fmt_pol(mc.q2) : "{p0:=[],p1:=[],p2:=[],p3:=[]}")
                    << ",isPR:=" << (mc.isPR ? "true" : "false")
                    << ",prD:=" << mc.prD << ",prW:=" << mc.prW << ",prCm:=" << mc.prCm
                    << ",prQ:=" << (mc.isPR ? fmt_pol(mc.prQ) : "{p0:=[],p1:=[],p2:=[],p3:=[]}")
                    << ",cert:=" << (mc.isRankGe4 ? ".zero" : fmt_cert(mc.cert)) << "}";
            }
            out << "]}\n";
        }
        out << "  | _ => {w:=0,q1:={p0:=[],p1:=[],p2:=[],p3:=[]},kind:=0,prD:=0,prW:=0,prCm:=0,"
            << "prQ:={p0:=[],p1:=[],p2:=[],p3:=[]},cert:=.zero,m1Cases:=[]}\n\n";
        out << "end BeyondStrassen.O05AuxCert\n";
    }

    // =========================================================================
    // 8. Emit lean/O05AuxCheck.lean
    // =========================================================================
    {
        std::ofstream out(out_dir + "/O05AuxCheck.lean");
        out << "import O05AuxCert\nimport O05ColCheckDefs\n\n";
        out << "/-! Pure-kernel `rfl` verification of the 4 auxiliary `O05` systems (`0x6`, `B0`, `S7`+`Leaf1`, `S8`+`S8_P1`).\n";
        out << "    Generated by `experiments/o05_col_cert.cpp`. -/\n\n";
        out << "namespace BeyondStrassen.O05AuxCheck\n\n";
        out << "open BeyondStrassen.SharedTraceColCert\n";
        out << "open BeyondStrassen.SharedTraceColCheck\n";
        out << "open BeyondStrassen.PolarOracleEngine\n";
        out << "open BeyondStrassen.O05ColCheck\n";
        out << "open BeyondStrassen.O05AuxCert\n\n";

        out << "def outBasisOf (nouts : Nat) : List Nat :=\n"
            << "  if nouts == 4 then [1, 2, 4, 8] else [1, 2, 4]\n\n";
        out << "def hasPureW (ws : List (Nat × Pol4Data × PureProof)) (w : Nat) : Bool :=\n"
            << "  ws.any (fun e => e.1 == w)\n\n";
        out << "def hasPureP (ps : List PurePlane) (u v : Nat) : Bool :=\n"
            << "  ps.any (fun p => match p with | .dp a b _ | .pr a b _ _ _ _ _ | .col a b _ _ _ => (a == u) && (b == v))\n\n";
        out << "def checkPurePlaneRow (lim fuel : Nat) (killed : Nat → Bool) (ps : List PurePlane)\n"
            << "    (skipP : List (Nat × Nat)) (u : Nat) : Bool :=\n"
            << "  if killed u then true else\n"
            << "    checkRangeBin (fun v =>\n"
            << "      let uv := xor11 u v\n"
            << "      if (v < uv) && !killed v && !killed uv then\n"
            << "        skipP.any (fun q => (q.1 == u) && (q.2 == v)) || hasPureP ps u v\n"
            << "      else true) (u + 1) lim fuel\n\n";
        out << "def checkPureProof (fuel n nouts target : Nat) (P : Pol4Data)\n"
            << "    (skipW : List Nat) (skipP : List (Nat × Nat)) (pr : PureProof) : Bool :=\n"
            << "  match fuel, pr with\n"
            << "  | _, .dp c => (target <= certOBound c) && checkCert4O n P [] nouts (outBasisOf nouts) c\n"
            << "  | 0, .d1 _ _ => false\n"
            << "  | f + 1, .d1 wCerts pCerts =>\n"
            << "    let lim := pow2 n\n"
            << "    let killed := fun w => skipW.contains w || hasPureW wCerts w\n"
            << "    wCerts.all (fun e =>\n"
            << "      (0 < e.1) && (e.1 < lim) && checkRestrictPol n P e.2.1 e.1 &&\n"
            << "      checkPureProof f (n - 1) nouts (target - 1) e.2.1 [] [] e.2.2) &&\n"
            << "    checkRangeBin (checkPurePlaneRow lim n killed pCerts skipP) 1 lim n &&\n"
            << "    pCerts.all (fun pl => match pl with\n"
            << "      | .dp u v c =>\n"
            << "        (0 < u) && (u < lim) && (0 < v) && (v < lim) && (u != v) &&\n"
            << "        (target - 1 <= certOBound c) && checkCert4O n P [u, v] nouts (outBasisOf nouts) c\n"
            << "      | .pr u v d w cm prQ c =>\n"
            << "        (0 < u) && (u < lim) && (0 < v) && (v < lim) && (u != v) &&\n"
            << "        (0 < w) && (w < lim) && inSpan2 u v w && (0 < d) && (d < lim) && (0 < cm) && (cm < 16) &&\n"
            << "        checkPeelRestrict n P u v d w cm && checkRestrictPol n P prQ w &&\n"
            << "        (target - 2 <= certOBound c) && checkCert4O (n - 1) prQ [] nouts (outBasisOf nouts) c\n"
            << "      | .col u v colW colQ sub =>\n"
            << "        (0 < u) && (u < lim) && (0 < v) && (v < lim) && (u != v) &&\n"
            << "        (0 < colW) && (colW < lim) && inSpan2 u v colW &&\n"
            << "        checkRestrictPol n P colQ colW &&\n"
            << "        checkPureProof f (n - 1) nouts (target - 1) colQ [] [] sub)\n\n";

        // Aux 1 (bucketed) & Aux 2 & Leaf 1 theorems
        out << "def aux06IsKilled (w : Nat) : Bool := (getAux06W w).isSome\n"
            << "def checkAux06W (w : Nat) : Bool :=\n"
            << "  match getAux06W w with\n"
            << "  | none => true\n"
            << "  | some (q, sub) => checkRestrictPol 8 aux06Pol q w && checkPureProof 2 7 4 5 q [] [] sub\n"
            << "def checkAux06Planes : Bool :=\n"
            << "  checkRangeBin (checkPurePlaneRow 256 8 aux06IsKilled aux06Planes []) 1 256 8 &&\n"
            << "  aux06Planes.all (fun pl => match pl with\n"
            << "    | .dp u v c => (0 < u) && (u < 256) && (0 < v) && (v < 256) && (u != v) &&\n"
            << "                   (5 <= certOBound c) && checkCert4O 8 aux06Pol [u, v] 4 [1, 2, 4, 8] c\n"
            << "    | .pr u v d w cm prQ c => (0 < u) && (u < 256) && (0 < v) && (v < 256) && (u != v) &&\n"
            << "                   (0 < w) && (w < 256) && inSpan2 u v w && (0 < d) && (d < 256) && (0 < cm) && (cm < 16) &&\n"
            << "                   checkPeelRestrict 8 aux06Pol u v d w cm && checkRestrictPol 8 aux06Pol prQ w &&\n"
            << "                   (4 <= certOBound c) && checkCert4O 7 prQ [] 4 [1, 2, 4, 8] c\n"
            << "    | .col u v colW colQ sub => (0 < u) && (u < 256) && (0 < v) && (v < 256) && (u != v) &&\n"
            << "                   (0 < colW) && (colW < 256) && inSpan2 u v colW &&\n"
            << "                   checkRestrictPol 8 aux06Pol colQ colW && checkPureProof 2 7 4 5 colQ [] [] sub)\n"
            << "theorem aux06W_ok_1 : checkRangeBin checkAux06W 1 65 6 = true := rfl\n"
            << "theorem aux06W_ok_65 : checkRangeBin checkAux06W 65 129 6 = true := rfl\n"
            << "theorem aux06W_ok_129 : checkRangeBin checkAux06W 129 193 6 = true := rfl\n"
            << "theorem aux06W_ok_193 : checkRangeBin checkAux06W 193 256 6 = true := rfl\n"
            << "theorem allAux06W_ok (w : Nat) (hw0 : 0 < w) (hw : w < 256) : checkAux06W w = true := by\n"
            << "  if h1 : w < 129 then\n"
            << "    if h2 : w < 65 then exact checkRangeBin_sound checkAux06W 6 1 65 w (by decide) aux06W_ok_1 (by omega) h2\n"
            << "    else exact checkRangeBin_sound checkAux06W 6 65 129 w (by decide) aux06W_ok_65 (by omega) h1\n"
            << "  else\n"
            << "    if h3 : w < 193 then exact checkRangeBin_sound checkAux06W 6 129 193 w (by decide) aux06W_ok_129 (by omega) h3\n"
            << "    else exact checkRangeBin_sound checkAux06W 6 193 256 w (by decide) aux06W_ok_193 (by omega) hw\n"
            << "theorem aux06Planes_ok : checkAux06Planes = true := rfl\n";
        out << "theorem b0_ok : checkPureProof 3 7 3 5 b0Pol [] [] b0Proof = true := rfl\n";
        out << "theorem leaf1_ok : checkPureProof 3 5 3 4 leaf1Pol [] [(1, 4), (2, 4), (3, 4)] leaf1Proof = true := rfl\n\n";

        // S7 check defs & theorems
        out << "def idRows7 : List Nat := [1, 2, 4, 8, 16, 32, 64]\n";
        out << "def checkS7Gen (i : Nat) : Bool :=\n  let g := getS7Gen i\n"
            << "  checkPolSym 7 s7Pol g.rows g.m0 g.m1 g.m2 g.m3\n";
        out << "def checkS7Sym (i : Nat) : Bool :=\n  let s := getS7Sym i\n"
            << "  if i == 0 then s.rows == idRows7\n"
            << "  else (s.parent < i) && (s.genIdx < 3) &&\n"
            << "       (s.rows == (getS7Sym s.parent).rows.map (actMat (getS7Gen s.genIdx).rows))\n";
        out << "def checkS7Orb (w : Nat) : Bool :=\n  let e := s7OrbList.getD w (0, 0)\n"
            << "  (e.1 < 39) && (e.2 < 8) && (actMat (getS7Sym e.2).rows w == s7Reps.getD e.1 0)\n";
        out << "def checkS7RepProof (e : Nat × Nat × Pol4Data × PureProof) : Bool :=\n"
            << "  (e.1 < 39) && (e.2.1 == s7Reps.getD e.1 0) && (0 < e.2.1) && (e.2.1 < 128) &&\n"
            << "  checkRestrictPol 7 s7Pol e.2.2.1 e.2.1 && checkPureProof 3 6 4 5 e.2.2.1 [] [] e.2.2.2\n";
        out << "def s7IsKilledW (w : Nat) : Bool :=\n  let rep := s7Reps.getD (s7OrbList.getD w (0, 0)).1 0\n"
            << "  ![1, 2, 4, 16, 32, 64, 68].contains rep\n";
        out << "def checkS7BasePlanes : Bool :=\n"
            << "  checkRangeBin (checkPurePlaneRow 128 7 s7IsKilledW s7BasePlanes []) 1 128 7 &&\n"
            << "  s7BasePlanes.all (fun pl => match pl with\n"
            << "    | .dp u v c => (0 < u) && (u < 128) && (0 < v) && (v < 128) && (u != v) &&\n"
            << "                   (certOBound c == 5) && checkCert4O 7 s7Pol [u, v] 4 [1, 2, 4, 8] c\n"
            << "    | .pr u v d w cm prQ c => (0 < u) && (u < 128) && (0 < v) && (v < 128) && (u != v) &&\n"
            << "                   (0 < w) && (w < 128) && inSpan2 u v w && (0 < d) && (d < 128) && (0 < cm) && (cm < 16) &&\n"
            << "                   checkPeelRestrict 7 s7Pol u v d w cm && checkRestrictPol 7 s7Pol prQ w &&\n"
            << "                   (certOBound c == 4) && checkCert4O 6 prQ [] 4 [1, 2, 4, 8] c\n"
            << "    | .col _ _ _ _ _ => false)\n\n";
        out << "theorem s7Gens_ok : checkRangeBin checkS7Gen 0 3 2 = true := rfl\n";
        out << "theorem s7Syms_ok : checkRangeBin checkS7Sym 0 8 3 = true := rfl\n";
        out << "theorem s7Orb_ok : checkRangeBin checkS7Orb 1 128 7 = true := rfl\n";
        for (size_t i = 0; i < s7RepProofs.size(); ++i)
            out << "theorem s7Rep_ok_" << i << " : checkS7RepProof s7RepP_" << i << " = true := rfl\n";
        out << "theorem allS7Rep_ok : s7RepProofList.all checkS7RepProof = true := by\n  simp [s7RepProofList";
        for (size_t i = 0; i < s7RepProofs.size(); ++i) out << ", s7Rep_ok_" << i;
        out << "]\n";
        out << "theorem s7BasePlanes_ok : checkS7BasePlanes = true := rfl\n\n";

        // S8 check defs & theorems
        out << "def idRows8 : List Nat := [1, 2, 4, 8, 16, 32, 64, 128]\n";
        out << "def checkS8Gen (i : Nat) : Bool :=\n  let g := getS8Gen i\n"
            << "  checkPolSym 8 s8Pol g.rows g.m0 g.m1 g.m2 g.m3\n";
        out << "def checkS8Sym (i : Nat) : Bool :=\n  let s := getS8Sym i\n"
            << "  if i == 0 then s.rows == idRows8\n"
            << "  else (s.parent < i) && (s.genIdx < 4) &&\n"
            << "       (s.rows == (getS8Sym s.parent).rows.map (actMat (getS8Gen s.genIdx).rows))\n";
        out << "def checkS8Orb (w : Nat) : Bool :=\n  let e := s8OrbList.getD w (0, 0)\n"
            << "  (e.1 < 59) && (e.2 < 16) && (actMat (getS8Sym e.2).rows w == s8Reps.getD e.1 0)\n";
        out << "def checkS8RepProof (e : Nat × Nat × Pol4Data × PureProof) : Bool :=\n"
            << "  (e.1 < 59) && (e.2.1 == s8Reps.getD e.1 0) && (0 < e.2.1) && (e.2.1 < 256) &&\n"
            << "  checkRestrictPol 8 s8Pol e.2.2.1 e.2.1 && checkPureProof 3 7 3 5 e.2.2.1 [] [] e.2.2.2\n";
        out << "def s8IsKilledW (w : Nat) : Bool :=\n  let rep := s8Reps.getD (s8OrbList.getD w (0, 0)).1 0\n"
            << "  ![4, 6, 8, 9, 25, 64, 80, 128, 153].contains rep\n";
        out << "def checkS8BasePlanes : Bool :=\n"
            << "  checkRangeBin (checkPurePlaneRow 256 8 s8IsKilledW s8BasePlanes [(4, 9), (6, 8), (4, 80), (4, 208)]) 1 256 8 &&\n"
            << "  s8BasePlanes.all (fun pl => match pl with\n"
            << "    | .dp u v c => (0 < u) && (u < 256) && (0 < v) && (v < 256) && (u != v) &&\n"
            << "                   (certOBound c == 5) && checkCert4O 8 s8Pol [u, v] 3 [1, 2, 4] c\n"
            << "    | .pr u v d w cm prQ c => (0 < u) && (u < 256) && (0 < v) && (v < 256) && (u != v) &&\n"
            << "                   (0 < w) && (w < 256) && inSpan2 u v w && (0 < d) && (d < 256) && (0 < cm) && (cm < 16) &&\n"
            << "                   checkPeelRestrict 8 s8Pol u v d w cm && checkRestrictPol 8 s8Pol prQ w &&\n"
            << "                   (certOBound c == 4) && checkCert4O 7 prQ [] 3 [1, 2, 4] c\n"
            << "    | .col _ _ _ _ _ => false)\n\n";

        // S8 P1 Claim 3B checker (including wedge polar rank check!)
        out << "def wedgeRow (n u v i : Nat) : Nat :=\n"
            << "  let ui := bit11 u i; let vi := bit11 v i\n"
            << "  (List.range n).foldr (fun j acc =>\n"
            << "    if j == i then acc\n"
            << "    else if xor (ui && bit11 v j) (vi && bit11 u j) then acc + pow2 j else acc) 0\n\n";
        out << "def combRow7 (P : Pol4Data) (m : Nat) (useG : Bool) (ru rv i : Nat) : Nat :=\n"
            << "  let r0 := if b0 m then P.p0.getD i 0 else 0\n"
            << "  let r1 := if b1 m then P.p1.getD i 0 else 0\n"
            << "  let r2 := if b2 m then P.p2.getD i 0 else 0\n"
            << "  let r := xor11 r0 (xor11 r1 r2)\n"
            << "  if useG then xor11 r (wedgeRow 7 ru rv i) else r\n\n";
        out << "def checkRowRankGe4 (P : Pol4Data) (m : Nat) (useG : Bool) (ru rv : Nat) : Bool :=\n"
            << "  let rows := (List.range 7).map (combRow7 P m useG ru rv)\n"
            << "  -- Rank >= 4 iff there exist 4 linearly independent rows (i.e. 4 rows whose 15 nonzero XOR combos are all != 0)\n"
            << "  (List.range 7).any (fun i0 =>\n"
            << "    let r0 := rows.getD i0 0\n"
            << "    (r0 != 0) && (List.range 7).any (fun i1 => (i0 < i1) &&\n"
            << "      let r1 := rows.getD i1 0\n"
            << "      (r1 != 0) && (xor11 r0 r1 != 0) && (List.range 7).any (fun i2 => (i1 < i2) &&\n"
            << "        let r2 := rows.getD i2 0; let r01 := xor11 r0 r1\n"
            << "        (r2 != 0) && (xor11 r0 r2 != 0) && (xor11 r1 r2 != 0) && (xor11 r01 r2 != 0) &&\n"
            << "        (List.range 7).any (fun i3 => (i2 < i3) &&\n"
            << "          let r3 := rows.getD i3 0\n"
            << "          (r3 != 0) && (xor11 r0 r3 != 0) && (xor11 r1 r3 != 0) && (xor11 r2 r3 != 0) &&\n"
            << "          (xor11 r01 r3 != 0) && (xor11 (xor11 r0 r2) r3 != 0) && (xor11 (xor11 r1 r2) r3 != 0) &&\n"
            << "          (xor11 (xor11 r01 r2) r3 != 0)))))\n\n";
        out << "def checkRowEqWedge (P : Pol4Data) (m : Nat) (useG : Bool) (ru rv fa fb : Nat) : Bool :=\n"
            << "  (List.range 7).all (fun i => combRow7 P m useG ru rv i == wedgeRow 7 fa fb i)\n\n";
        out << "def checkS8M1Case (q1 : Pol4Data) (ru rv : Nat) (mc : S8M1Case) : Bool :=\n"
            << "  if mc.isRankGe4 then checkRowRankGe4 q1 mc.m mc.useG ru rv\n"
            << "  else\n"
            << "    (0 < mc.fa) && (mc.fa < 128) && (0 < mc.fb) && (mc.fb < 128) && (mc.fa != mc.fb) &&\n"
            << "    checkRowEqWedge q1 mc.m mc.useG ru rv mc.fa mc.fb &&\n"
            << "    if mc.killMode == 0 then\n"
            << "      (certOBound mc.cert == 3) && checkCert4O 7 q1 [ru, rv, mc.fa, mc.fb] 3 [1, 2, 4] mc.cert\n"
            << "    else if (mc.killMode == 1) || (mc.killMode == 2) then\n"
            << "      let inP := if mc.killMode == 1 then inSpan2 ru rv mc.ww else inSpan2 mc.fa mc.fb mc.ww\n"
            << "      let o1 := if mc.killMode == 1 then restrictForm 7 mc.ww mc.fa else restrictForm 7 mc.ww ru\n"
            << "      let o2 := if mc.killMode == 1 then restrictForm 7 mc.ww mc.fb else restrictForm 7 mc.ww rv\n"
            << "      let pf := if (o1 != 0) && (o2 != 0) && (o1 != o2) then [o1, o2] else []\n"
            << "      (0 < mc.ww) && (mc.ww < 128) && inP && checkRestrictPol 7 q1 mc.q2 mc.ww &&\n"
            << "      if mc.isPR then\n"
            << "        (o1 != 0) && (o2 != 0) && (o1 != o2) &&\n"
            << "        (0 < mc.prW) && (mc.prW < 64) && inSpan2 o1 o2 mc.prW && (0 < mc.prD) && (mc.prD < 64) &&\n"
            << "        (0 < mc.prCm) && (mc.prCm < 16) && checkPeelRestrict 6 mc.q2 o1 o2 mc.prD mc.prW mc.prCm &&\n"
            << "        checkRestrictPol 6 mc.q2 mc.prQ mc.prW &&\n"
            << "        (certOBound mc.cert == 2) && checkCert4O 5 mc.prQ [] 3 [1, 2, 4] mc.cert\n"
            << "      else (certOBound mc.cert == 3) && checkCert4O 6 mc.q2 pf 3 [1, 2, 4] mc.cert\n"
            << "    else false\n\n";
        out << "def checkS8P1Entry (w : Nat) : Bool :=\n  let e := getS8P1 w\n"
            << "  let ru := restrictForm 8 w 4; let rv := restrictForm 8 w 80\n"
            << "  let nondeg := (ru != 0) && (rv != 0) && (ru != rv)\n"
            << "  (e.w == w) && checkRestrictPol 8 s8Pol e.q1 w &&\n"
            << "  if e.kind == 0 then\n"
            << "    let pf := if nondeg then [ru, rv] else []\n"
            << "    (certOBound e.cert == 4) && checkCert4O 7 e.q1 pf 3 [1, 2, 4] e.cert\n"
            << "  else if e.kind == 1 then\n"
            << "    nondeg && (0 < e.prW) && (e.prW < 128) && inSpan2 ru rv e.prW &&\n"
            << "    (0 < e.prD) && (e.prD < 128) && (0 < e.prCm) && (e.prCm < 16) &&\n"
            << "    checkPeelRestrict 7 e.q1 ru rv e.prD e.prW e.prCm && checkRestrictPol 7 e.q1 e.prQ e.prW &&\n"
            << "    (certOBound e.cert == 3) && checkCert4O 6 e.prQ [] 3 [1, 2, 4] e.cert\n"
            << "  else if e.kind == 2 then\n"
            << "    nondeg &&\n"
            << "    ([1, 2, 3, 4, 5, 6, 7].all (fun m => [false, true].all (fun ug =>\n"
            << "      e.m1Cases.any (fun mc => (mc.m == m) && (mc.useG == ug))))) &&\n"
            << "    e.m1Cases.all (checkS8M1Case e.q1 ru rv)\n"
            << "  else if e.kind == 3 then (w == 25) || (w == 157)\n"
            << "  else false\n\n";

        out << "theorem s8Base_ok : certOBound certS8Base = 5 ∧ checkCert4O 8 s8Pol [] 3 [1, 2, 4] certS8Base = true := ⟨rfl, rfl⟩\n";
        out << "theorem s8P1_ok : certOBound certS8P1 = 4 ∧ checkCert4O 8 s8Pol [4, 80] 3 [1, 2, 4] certS8P1 = true := ⟨rfl, rfl⟩\n";
        out << "theorem s8Gens_ok : checkRangeBin checkS8Gen 0 4 2 = true := rfl\n";
        out << "theorem s8Syms_ok : checkRangeBin checkS8Sym 0 16 4 = true := rfl\n";
        out << "theorem s8Orb_ok : checkRangeBin checkS8Orb 1 256 8 = true := rfl\n";
        for (size_t i = 0; i < s8RepProofs.size(); ++i)
            out << "theorem s8Rep_ok_" << i << " : checkS8RepProof s8RepP_" << i << " = true := rfl\n";
        out << "theorem allS8Rep_ok : s8RepProofList.all checkS8RepProof = true := by\n  simp [s8RepProofList";
        for (size_t i = 0; i < s8RepProofs.size(); ++i) out << ", s8Rep_ok_" << i;
        out << "]\n";
        out << "theorem s8BasePlanes_ok : checkS8BasePlanes = true := rfl\n";
        for (int lo = 1; lo < 256; lo += 32) {
            int hi = std::min(256, lo + 32);
            out << "theorem s8P1_ok_" << lo << " : checkRangeBin checkS8P1Entry " << lo << " " << hi << " 5 = true := rfl\n";
        }
        out << "\ntheorem allS8P1_ok (w : Nat) (hw0 : 0 < w) (hw : w < 256) : checkS8P1Entry w = true := by\n";
        for (int lo = 1; lo < 256; lo += 32) {
            int hi = std::min(256, lo + 32);
            if (hi < 256) {
                out << "  if h" << hi << " : w < " << hi << " then\n"
                    << "    exact checkRangeBin_sound checkS8P1Entry 5 " << lo << " " << hi
                    << " w (by decide) s8P1_ok_" << lo << " (by omega) h" << hi << "\n  else\n";
            } else {
                out << "  exact checkRangeBin_sound checkS8P1Entry 5 " << lo << " " << hi
                    << " w (by decide) s8P1_ok_" << lo << " (by omega) hw\n";
            }
        }
        out << "\nend BeyondStrassen.O05AuxCheck\n";
    }

    std::cerr << "[O05] Wrote all 8 Lean cert/check files cleanly to " << out_dir << "/\n";
    return 0;
}
