// Deterministic, self-verifying C++17 audit of the computational frontier barriers
// on O09 full (AB, A'C) and O05/O07 at s = 2 (with 2-bit shared oracle) and s = 3.
//
// Compile & run:
//   c++ -std=c++17 -O3 -pthread experiments/frontier_barriers_audit.cpp -o /tmp/bs-frontier-audit
//   /tmp/bs-frontier-audit --jobs 4
//
// Every symmetry generator is verified at runtime to preserve the exact alternating
// polar subspace span{P_0, ..., P_{m-1}} (via exact F_2 Gaussian elimination on the
// upper-triangular entries of C^T P_o C), and orbit cardinalities are asserted to sum
// exactly to 2^n - 1.

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <queue>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

namespace {

static inline int popc(uint32_t x) { return __builtin_popcount(x); }
static inline int ctz(uint32_t x) { return __builtin_ctz(x); }

static constexpr std::array<uint8_t, 6> kGL2 = {9, 6, 11, 13, 14, 7};

static uint8_t mul2(uint8_t x, uint8_t y) {
    int x0 = (x >> 0) & 1, x1 = (x >> 1) & 1, x2 = (x >> 2) & 1, x3 = (x >> 3) & 1;
    int y0 = (y >> 0) & 1, y1 = (y >> 1) & 1, y2 = (y >> 2) & 1, y3 = (y >> 3) & 1;
    return static_cast<uint8_t>(
        ((x0 & y0) ^ (x1 & y2)) |
        (((x0 & y1) ^ (x1 & y3)) << 1) |
        (((x2 & y0) ^ (x3 & y2)) << 2) |
        (((x2 & y1) ^ (x3 & y3)) << 3));
}

static uint8_t inv2(uint8_t x) {
    for (uint8_t y = 1; y < 16; ++y)
        if (mul2(x, y) == 9) return y;
    assert(false);
    return 0;
}

static uint8_t mul_vec(uint8_t M, uint8_t v) {
    int v0 = v & 1, v1 = (v >> 1) & 1;
    return static_cast<uint8_t>(
        ((((M >> 0) & 1) & v0) ^ (((M >> 1) & 1) & v1)) |
        (((((M >> 2) & 1) & v0) ^ (((M >> 3) & 1) & v1)) << 1));
}

// Verify exact polar-span invariance of a linear map given by columns cols[0..n-1]
// on m alternating n x n polar matrices P[0..m-1] (n <= 15, so upper triangle has <= 105 bits).
struct Bits128 {
    uint64_t lo = 0, hi = 0;
    void set(int b) { if (b < 64) lo |= (1ULL << b); else hi |= (1ULL << (b - 64)); }
    bool get(int b) const { return b < 64 ? ((lo >> b) & 1ULL) : ((hi >> (b - 64)) & 1ULL); }
    void xorWith(const Bits128 &o) { lo ^= o.lo; hi ^= o.hi; }
    bool zero() const { return lo == 0 && hi == 0; }
    int msb() const { return hi ? 64 + (63 - __builtin_clzll(hi)) : (lo ? (63 - __builtin_clzll(lo)) : -1); }
};

template <int N, int M>
static void assert_polar_span_preserved(
    const char *tag, int idx,
    const std::array<std::array<uint16_t, N>, M> &P,
    const std::array<uint16_t, N> &cols) {
    // Check invertibility of cols
    {
        uint16_t piv[N]{};
        int rk = 0;
        for (int c = 0; c < N; ++c) {
            uint16_t v = cols[c];
            for (int b = N - 1; b >= 0; --b) if ((v >> b) & 1) {
                if (piv[b]) v ^= piv[b]; else { piv[b] = v; rk++; break; }
            }
        }
        assert(rk == N);
    }
    auto pack = [](const std::array<uint16_t, N> &mat) {
        Bits128 r;
        int idx = 0;
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j, ++idx)
                if ((mat[i] >> j) & 1) r.set(idx);
        return r;
    };
    auto rref_basis = [&](const std::array<Bits128, M> &vecs) {
        std::array<Bits128, 128> piv{};
        int rk = 0;
        for (int o = 0; o < M; ++o) {
            Bits128 v = vecs[o];
            while (!v.zero()) {
                int p = v.msb();
                if (!piv[p].zero()) v.xorWith(piv[p]);
                else {
                    for (int k = p - 1; k >= 0; --k)
                        if (!piv[k].zero() && v.get(k)) v.xorWith(piv[k]);
                    for (int k = p + 1; k < 128; ++k)
                        if (!piv[k].zero() && piv[k].get(p)) piv[k].xorWith(v);
                    piv[p] = v;
                    rk++;
                    break;
                }
            }
        }
        assert(rk == M);
        return piv;
    };
    std::array<Bits128, M> orig{}, trans{};
    for (int o = 0; o < M; ++o) {
        orig[o] = pack(P[o]);
        std::array<uint16_t, N> Q{};
        for (int i = 0; i < N; ++i) {
            uint16_t ci = cols[i];
            uint16_t pci = 0;
            for (int k = 0; k < N; ++k) if ((ci >> k) & 1) pci ^= P[o][k];
            for (int j = 0; j < N; ++j)
                if (popc(pci & cols[j]) & 1) Q[i] |= uint16_t(1u << j);
        }
        for (int i = 0; i < N; ++i) assert(((Q[i] >> i) & 1) == 0);
        trans[o] = pack(Q);
    }
    auto b1 = rref_basis(orig);
    auto b2 = rref_basis(trans);
    for (int k = 0; k < 128; ++k) {
        if (b1[k].lo != b2[k].lo || b1[k].hi != b2[k].hi) {
            std::cerr << "POLAR INVARIANCE FAILED: " << tag << " idx=" << idx << "\n";
            assert(false);
        }
    }
}

template <int N>
static inline uint16_t dual_apply(const std::array<uint16_t, N> &rows, uint16_t w) {
    uint16_t out = 0;
    for (int i = 0; i < N; ++i) if ((w >> i) & 1) out ^= rows[i];
    return out;
}

template <int N>
static std::array<uint16_t, N> cols_to_rows(const std::array<uint16_t, N> &cols) {
    std::array<uint16_t, N> rows{};
    for (int r = 0; r < N; ++r) {
        uint16_t row = 0;
        for (int c = 0; c < N; ++c) if ((cols[c] >> r) & 1) row |= uint16_t(1u << c);
        rows[r] = row;
    }
    return rows;
}

// ========================= PART 1: O09 full (AB, A'C) =========================

struct Pol8 {
    int n = 15;
    std::array<std::array<uint16_t, 15>, 8> P{};
};

static Pol8 make_o09_pol() {
    Pol8 p; p.n = 15;
    auto add = [&](int o, int u, int v) { p.P[o][u] ^= (1u << v); p.P[o][v] ^= (1u << u); };
    add(0, 0, 7); add(0, 1, 9);
    add(1, 0, 8); add(1, 1, 10);
    add(2, 2, 7); add(2, 0, 9); add(2, 3, 9);
    add(3, 2, 8); add(3, 0, 10); add(3, 3, 10);
    add(4, 4, 11); add(4, 5, 13);
    add(5, 4, 12); add(5, 5, 14);
    add(6, 6, 11); add(6, 4, 13); add(6, 3, 13);
    add(7, 6, 12); add(7, 4, 14); add(7, 3, 14);
    return p;
}

static Pol8 restrict_pol8(const Pol8 &p, uint16_t w) {
    int piv = ctz(w);
    Pol8 q; q.n = p.n - 1;
    for (int o = 0; o < 8; ++o) {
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

static std::array<uint16_t, 15> make_o09_cols(uint8_t P1, uint8_t P2, uint8_t Q1, uint8_t Q2, int sw) {
    uint8_t P1i = inv2(P1), P2i = inv2(P2);
    std::array<uint16_t, 15> cols{};
    for (int bit = 0; bit < 15; ++bit) {
        uint16_t z = 1u << bit;
        int a = (z >> 0) & 1, b = (z >> 1) & 1, c = (z >> 2) & 1, t = (z >> 3) & 1;
        int ap = (z >> 4) & 1, bp = (z >> 5) & 1, cp = (z >> 6) & 1;
        uint8_t A = a | (b << 1) | (c << 2) | ((a ^ t) << 3);
        uint8_t Ap = ap | (bp << 1) | (cp << 2) | ((ap ^ t) << 3);
        uint8_t B = (z >> 7) & 15, C = (z >> 11) & 15;
        uint8_t nA = mul2(mul2(P1, A), P1i), nB = mul2(mul2(P1, B), Q1);
        uint8_t nAp = mul2(mul2(P2, Ap), P2i), nC = mul2(mul2(P2, C), Q2);
        if (sw) { std::swap(nA, nAp); std::swap(nB, nC); }
        int trA = ((nA >> 0) & 1) ^ ((nA >> 3) & 1);
        int trAp = ((nAp >> 0) & 1) ^ ((nAp >> 3) & 1);
        assert(trA == trAp);
        cols[bit] = ((nA & 7) | (trA << 3)) | ((nAp & 7) << 4) | (nB << 7) | (nC << 11);
    }
    return cols;
}

struct Basis8 {
    std::array<uint8_t, 8> rows{};
    int dimension() const {
        return std::count_if(rows.begin(), rows.end(), [](int r) { return r != 0; });
    }
    int reduce(int x) const {
        for (int i = 7; i >= 0; --i) if (x & (1 << i)) x ^= rows[i];
        return x;
    }
    bool add(int x) {
        x = reduce(x);
        if (!x) return false;
        int p = 31 - __builtin_clz(x);
        for (auto &r : rows) if (r & (1 << p)) r ^= x;
        rows[p] = x;
        return true;
    }
    uint64_t key() const {
        uint64_t k = 0;
        for (int r : rows) k = (k << 8) | r;
        return k;
    }
    std::array<int, 8> generators() const {
        std::array<int, 8> b{};
        std::copy_if(rows.begin(), rows.end(), b.begin(), [](int r) { return r != 0; });
        return b;
    }
};

struct SubLattice8 {
    std::vector<Basis8> subs;
    std::vector<int> dim;
    std::vector<std::array<int, 8>> gens;
    std::vector<std::vector<std::pair<int, uint8_t>>> hps;
    SubLattice8() {
        std::unordered_map<uint64_t, int> id;
        Basis8 z;
        subs.push_back(z); id[0] = 0; dim.push_back(0);
        size_t head = 0;
        while (head < subs.size()) {
            Basis8 cur = subs[head];
            int d = dim[head];
            head++;
            if (d == 8) continue;
            for (int v = 1; v < 256; ++v) {
                if (cur.reduce(v) == 0) continue;
                Basis8 nxt = cur; nxt.add(v);
                uint64_t k = nxt.key();
                if (!id.count(k)) {
                    id[k] = (int)subs.size();
                    subs.push_back(nxt);
                    dim.push_back(d + 1);
                }
            }
        }
        int N = (int)subs.size();
        gens.resize(N);
        hps.resize(N);
        for (int i = 0; i < N; ++i) {
            int g = 0;
            for (int r : subs[i].rows) if (r) gens[i][g++] = r;
            int d = dim[i];
            if (d == 0) continue;
            hps[i].reserve((1 << d) - 1);
            for (int norm = 1; norm < (1 << d); ++norm) {
                int piv = ctz(norm);
                Basis8 ch;
                for (int j = 0; j < d; ++j) {
                    if (j == piv) continue;
                    int r = gens[i][j];
                    if ((norm >> j) & 1) r ^= gens[i][piv];
                    ch.add(r);
                }
                hps[i].push_back({id.at(ch.key()), (uint8_t)gens[i][piv]});
            }
        }
    }
};

static int run_pol8_dp(const SubLattice8 &L, const Pol8 &p) {
    int N = (int)L.subs.size();
    std::array<std::array<uint16_t, 15>, 256> pm{};
    for (int m = 1; m < 256; ++m) {
        int b = ctz(m);
        int prev = m ^ (1 << b);
        for (int i = 0; i < p.n; ++i) pm[m][i] = pm[prev][i] ^ p.P[b][i];
    }
    std::vector<uint8_t> radLen(N);
    std::vector<std::array<uint16_t, 15>> rad(N);
    std::vector<uint8_t> dp(N, 0);
    radLen[0] = (uint8_t)p.n;
    for (int i = 0; i < p.n; ++i) rad[0][i] = uint16_t(1u << i);
    for (int i = 1; i < N; ++i) {
        int ch0 = L.hps[i][0].first;
        uint8_t ex0 = L.hps[i][0].second;
        int rlen = radLen[ch0];
        uint32_t pivRow[15]{};
        int outLen = 0;
        for (int a = 0; a < rlen; ++a) {
            uint16_t v = rad[ch0][a];
            uint16_t img = 0;
            for (int k = 0; k < p.n; ++k) if ((v >> k) & 1) img ^= pm[ex0][k];
            uint32_t pair = img | (uint32_t(v) << 15);
            for (int b = p.n - 1; b >= 0; --b) if ((pair >> b) & 1) {
                if (pivRow[b]) pair ^= pivRow[b];
                else { pivRow[b] = pair; pair = 0; break; }
            }
            if ((pair & 0x7FFFu) == 0 && (pair >> 15) != 0) {
                rad[i][outLen++] = uint16_t(pair >> 15);
            }
        }
        radLen[i] = (uint8_t)outLen;

        int best = 0;
        int dS = outLen;
        int mn = 100;
        for (auto [h, extra] : L.hps[i]) {
            int chCost = dp[h];
            if (chCost < mn) mn = chCost;
            int dH = radLen[h];
            if (dH <= dS) {
                if (chCost > best) best = chCost;
                continue;
            }
            uint16_t spiv[15]{};
            int rk = 0;
            for (int a = 0; a < dH; ++a) {
                uint16_t v = rad[h][a];
                uint16_t av = 0;
                for (int k = 0; k < p.n; ++k) if ((v >> k) & 1) av ^= pm[extra][k];
                uint16_t row = 0;
                for (int b = 0; b < dH; ++b) if (popc(av & rad[h][b]) & 1) row |= uint16_t(1u << b);
                for (int c = dH - 1; c >= 0; --c) if ((row >> c) & 1) {
                    if (spiv[c]) row ^= spiv[c]; else { spiv[c] = row; rk++; break; }
                }
            }
            int cand = chCost + dH - dS - rk / 2;
            if (cand > best) best = cand;
        }
        if (dS < p.n && mn + 1 > best) best = mn + 1;
        dp[i] = (uint8_t)best;
    }
    return dp[N - 1];
}

// Seeded O09 output-hyperplane DP (private-direction DP seeded with exact Lean MC(AB,A'y)=11 & MC(Ax,A'y)=8)
static void audit_o09_seeded_hyperplanes(std::ostream &os) {
    struct Bound { Basis8 right_image, left_image, left_kernel; int cost = 0; };
    int action[256][128]{};
    int gens[3] = {2, 4, 9};
    for (int x = 0; x < 128; ++x) {
        int a[2] = {x & 15, x & 15};
        for (int i = 0; i < 3; ++i) if (x & (16 << i)) a[1] ^= gens[i];
        for (int mask = 0; mask < 256; ++mask) {
            for (int idx = 0; idx < 8; ++idx) {
                if (!(mask & (1 << idx))) continue;
                int block = idx / 4, row = (idx % 4) / 2, col = idx % 2;
                for (int inner = 0; inner < 2; ++inner)
                    if (a[block] & (1 << (2 * row + inner)))
                        action[mask][x] ^= 1 << (4 * block + 2 * inner + col);
            }
        }
    }
    std::unordered_map<uint64_t, int> seeds;
    for (int u = 1; u <= 3; ++u) {
        int c0 = ((u & 1) ? 16 : 0) ^ ((u & 2) ? 32 : 0);
        int c1 = ((u & 1) ? 64 : 0) ^ ((u & 2) ? 128 : 0);
        Basis8 sp1; sp1.add(1); sp1.add(2); sp1.add(4); sp1.add(8); sp1.add(c0); sp1.add(c1);
        seeds[sp1.key()] = 11;
        int b0 = ((u & 1) ? 1 : 0) ^ ((u & 2) ? 2 : 0);
        int b1 = ((u & 1) ? 4 : 0) ^ ((u & 2) ? 8 : 0);
        Basis8 sp2; sp2.add(b0); sp2.add(b1); sp2.add(16); sp2.add(32); sp2.add(64); sp2.add(128);
        seeds[sp2.key()] = 11;
        for (int v = 1; v <= 3; ++v) {
            int vc0 = ((v & 1) ? 16 : 0) ^ ((v & 2) ? 32 : 0);
            int vc1 = ((v & 1) ? 64 : 0) ^ ((v & 2) ? 128 : 0);
            Basis8 sp; sp.add(b0); sp.add(b1); sp.add(vc0); sp.add(vc1);
            seeds[sp.key()] = 8;
        }
    }
    std::unordered_map<uint64_t, Bound> cache;
    auto hp = [](const std::array<int, 8> &basis, int dim, int normal) {
        int piv = ctz(normal);
        Basis8 child;
        for (int i = 0; i < dim; ++i) {
            if (i == piv) continue;
            int r = basis[i];
            if (normal & (1 << i)) r ^= basis[piv];
            child.add(r);
        }
        return child;
    };
    auto solve = [&](auto &self, const Basis8 &space) -> const Bound & {
        auto it = cache.find(space.key());
        if (it != cache.end()) return it->second;
        Bound res;
        for (int mask : space.rows) {
            if (!mask) continue;
            for (int i = 0; i < 7; ++i) res.right_image.add(action[mask][1 << i]);
            for (int j = 0; j < 8; ++j) {
                int col = 0;
                for (int i = 0; i < 7; ++i) if (action[mask][1 << i] & (1 << j)) col |= 1 << i;
                res.left_image.add(col);
            }
        }
        for (int x = 1; x < 128; ++x) {
            bool in_k = true;
            for (int row : res.left_image.rows) if (__builtin_parity(x & row)) { in_k = false; break; }
            if (in_k) res.left_kernel.add(x);
        }
        auto sit = seeds.find(space.key());
        if (sit != seeds.end()) res.cost = sit->second;
        int dim = space.dimension();
        auto basis = space.generators();
        int cheapest = 100;
        for (int normal = 1; normal < (1 << dim); ++normal) {
            const Bound &child = self(self, hp(basis, dim, normal));
            int ldrop = res.left_image.dimension() - child.left_image.dimension();
            int rdrop = res.right_image.dimension() - child.right_image.dimension();
            Basis8 restr;
            int extra = basis[ctz(normal)];
            if (ldrop && rdrop)
                for (int x : child.left_kernel.rows) if (x) restr.add(child.right_image.reduce(action[extra][x]));
            int cost = child.cost + ldrop + rdrop - restr.dimension();
            if (cost > res.cost) res.cost = cost;
            cheapest = std::min(cheapest, child.cost);
        }
        if (dim && cheapest + 1 > res.cost) res.cost = cheapest + 1;
        return cache.emplace(space.key(), res).first->second;
    };
    Basis8 all;
    for (int i = 0; i < 8; ++i) all.add(1 << i);
    int fullLb = solve(solve, all).cost;
    int hist[20]{};
    int byRk[3][3][20]{};
    auto rk2 = [](int m) {
        int r0 = m & 3, r1 = (m >> 2) & 3;
        if (r0 == 0 && r1 == 0) return 0;
        if (r0 == 0 || r1 == 0 || r0 == r1) return 1;
        return 2;
    };
    for (int h = 1; h < 256; ++h) {
        int c = solve(solve, hp(all.generators(), 8, h)).cost;
        hist[c]++;
        int r1 = rk2(h & 15), r2 = rk2((h >> 4) & 15);
        if (r1 > r2) std::swap(r1, r2);
        byRk[r1][r2][c]++;
    }
    os << "O09_SEEDED_HP_DP full=" << fullLb;
    os << " hist=";
    bool first = true;
    for (int i = 0; i < 20; ++i) if (hist[i]) { if (!first) os << ","; os << i << ":" << hist[i]; first = false; }
    os << " by_rank=";
    first = true;
    for (int r1 = 0; r1 <= 2; ++r1)
        for (int r2 = r1; r2 <= 2; ++r2)
            for (int c = 0; c < 20; ++c) if (byRk[r1][r2][c]) {
                if (!first) os << ",";
                os << "(" << r1 << "," << r2 << ")=" << c << ":" << byRk[r1][r2][c];
                first = false;
            }
    os << "\n";
}

static void audit_o09(int jobs, std::ostream &os) {
    Pol8 base = make_o09_pol();
    // Verify polar-span invariance of generating symmetries before building full 2592 group
    std::vector<std::array<uint16_t, 15>> genCols = {
        make_o09_cols(6, 9, 9, 9, 0),
        make_o09_cols(11, 9, 9, 9, 0),
        make_o09_cols(9, 6, 9, 9, 0),
        make_o09_cols(9, 11, 9, 9, 0),
        make_o09_cols(9, 9, 6, 9, 0),
        make_o09_cols(9, 9, 11, 9, 0),
        make_o09_cols(9, 9, 9, 6, 0),
        make_o09_cols(9, 9, 9, 11, 0),
        make_o09_cols(9, 9, 9, 9, 1)
    };
    for (size_t i = 0; i < genCols.size(); ++i)
        assert_polar_span_preserved<15, 8>("O09", (int)i, base.P, genCols[i]);

    std::vector<std::array<uint16_t, 15>> syms;
    syms.reserve(2592);
    for (uint8_t P1 : kGL2)
        for (uint8_t P2 : kGL2)
            for (uint8_t Q1 : kGL2)
                for (uint8_t Q2 : kGL2)
                    for (int sw = 0; sw < 2; ++sw)
                        syms.push_back(cols_to_rows<15>(make_o09_cols(P1, P2, Q1, Q2, sw)));
    assert(syms.size() == 2592);

    std::vector<int> vis(32768, 0);
    std::vector<std::pair<uint16_t, int>> orbits;
    int totalForms = 0, pureLeft = 0, pureRight = 0, mixed = 0;
    for (int w = 1; w < 32768; ++w) if (!vis[w]) {
        int sz = 0;
        for (const auto &s : syms) {
            uint16_t nw = dual_apply<15>(s, (uint16_t)w);
            if (!vis[nw]) { vis[nw] = 1; sz++; }
        }
        orbits.push_back({(uint16_t)w, sz});
        totalForms += sz;
        bool hasL = (w & 0x7F) != 0, hasR = (w & 0x7F80) != 0;
        if (hasL && !hasR) pureLeft++;
        else if (!hasL && hasR) pureRight++;
        else mixed++;
    }
    assert(totalForms == 32767 && orbits.size() == 140);

    SubLattice8 L;
    assert(L.subs.size() == 417199);
    int baseLb = run_pol8_dp(L, base);

    std::vector<int> lbs(orbits.size(), 0);
    int nThreads = std::max(1, jobs);
    std::vector<std::thread> ths;
    for (int tid = 0; tid < nThreads; ++tid) {
        ths.emplace_back([&, tid]() {
            for (size_t i = tid; i < orbits.size(); i += (size_t)nThreads)
                lbs[i] = run_pol8_dp(L, restrict_pol8(base, orbits[i].first));
        });
    }
    for (auto &th : ths) th.join();

    int orbHist[20]{}, formHist[20]{};
    for (size_t i = 0; i < orbits.size(); ++i) {
        orbHist[lbs[i]]++;
        formHist[lbs[i]] += orbits[i].second;
    }
    os << "O09_POLAR_1STEP syms=2592 forms=32767 orbits=" << orbits.size()
       << " (left=" << pureLeft << ",right=" << pureRight << ",mixed=" << mixed << ")"
       << " base_dp=" << baseLb << " orb_hist=";
    bool first = true;
    for (int i = 0; i < 20; ++i) if (orbHist[i]) { if (!first) os << ","; os << i << ":" << orbHist[i]; first = false; }
    os << " form_hist=";
    first = true;
    for (int i = 0; i < 20; ++i) if (formHist[i]) { if (!first) os << ","; os << i << ":" << formHist[i]; first = false; }
    os << "\n";

    audit_o09_seeded_hyperplanes(os);
}

// ========================= PARTS 2 & 3: O07 & O05 at s = 3 =========================

struct Pol6 {
    int n = 14;
    std::array<std::array<uint16_t, 14>, 6> P{};
};

static inline uint16_t act6(const Pol6 &p, int mask, uint16_t v) {
    uint16_t r = 0;
    for (int o = 0; o < 6; ++o) if ((mask >> o) & 1)
        for (int i = 0; i < p.n; ++i) if ((v >> i) & 1) r ^= p.P[o][i];
    return r;
}

static Pol6 restrict_pol6(const Pol6 &p, uint16_t w) {
    int piv = ctz(w);
    Pol6 q; q.n = p.n - 1;
    for (int o = 0; o < 6; ++o) {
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

struct SubTable6 {
    std::vector<uint64_t> subs;
    std::unordered_map<uint64_t, int> id;
    std::vector<std::vector<int>> hps;
    std::vector<int> dim;
    std::vector<std::vector<int>> basis;
    SubTable6() {
        std::vector<uint64_t> cur = {1ULL}; id[1ULL] = 0;
        for (int d = 0; d < 6; ++d) {
            std::vector<uint64_t> nxt;
            for (uint64_t s : cur) for (int v = 1; v < 64; ++v) if (!((s >> v) & 1ULL)) {
                uint64_t ns = s;
                for (int u = 0; u < 64; ++u) if ((s >> u) & 1ULL) ns |= (1ULL << (u ^ v));
                if (!id.count(ns)) { id[ns] = (int)id.size(); nxt.push_back(ns); }
            }
            cur.insert(cur.end(), nxt.begin(), nxt.end());
        }
        subs.resize(id.size());
        for (auto &kv : id) subs[kv.second] = kv.first;
        std::sort(subs.begin(), subs.end(), [](uint64_t a, uint64_t b) {
            int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
            return pa != pb ? pa < pb : a < b;
        });
        id.clear();
        for (int i = 0; i < (int)subs.size(); ++i) id[subs[i]] = i;
        dim.resize(subs.size()); hps.resize(subs.size()); basis.resize(subs.size());
        for (int i = 0; i < (int)subs.size(); ++i) {
            dim[i] = __builtin_ctz(__builtin_popcountll(subs[i]));
            for (int j = 0; j < i; ++j)
                if (dim[j] == dim[i] - 1 && (subs[j] & subs[i]) == subs[j]) hps[i].push_back(j);
            uint64_t sp = 1ULL;
            for (int v = 1; v < 64; ++v) if (((subs[i] >> v) & 1ULL) && !((sp >> v) & 1ULL)) {
                basis[i].push_back(v);
                uint64_t nsp = sp;
                for (int u = 0; u < 64; ++u) if ((sp >> u) & 1ULL) nsp |= (1ULL << (u ^ v));
                sp = nsp;
            }
        }
    }
};

static uint64_t span6(const std::vector<int> &gens) {
    uint64_t s = 1ULL;
    for (int g : gens) {
        uint64_t ns = s;
        for (int u = 0; u < 64; ++u) if ((s >> u) & 1ULL) ns |= (1ULL << (u ^ g));
        s = ns;
    }
    return s;
}

static int run_dp6(const SubTable6 &ST6, const Pol6 &p, bool seed, int hpHist[20] = nullptr) {
    int N = (int)ST6.subs.size();
    std::vector<std::vector<uint16_t>> rad(N);
    std::vector<int> dp(N, 0);
    if (seed) {
        int bmask[3][2] = {{1, 2}, {4, 8}, {16, 32}};
        for (int i = 0; i < 3; ++i) {
            dp[ST6.id.at(span6({bmask[i][0], bmask[i][1]}))] = 4;
            for (int j = i + 1; j < 3; ++j)
                dp[ST6.id.at(span6({bmask[i][0], bmask[i][1], bmask[j][0], bmask[j][1]}))] = 8;
        }
    }
    for (int i = 0; i < N; ++i) {
        uint16_t piv[14] = {0};
        for (int v : ST6.basis[i]) {
            for (int j = 0; j < p.n; ++j) {
                uint16_t row = act6(p, v, uint16_t(1u << j));
                for (int b = p.n - 1; b >= 0; --b) if ((row >> b) & 1) {
                    if (piv[b]) row ^= piv[b]; else { piv[b] = row; break; }
                }
            }
        }
        for (int b = 0; b < p.n; ++b) if (piv[b])
            for (int c = b + 1; c < p.n; ++c) if ((piv[c] >> b) & 1) piv[c] ^= piv[b];
        for (int f = 0; f < p.n; ++f) if (!piv[f]) {
            uint16_t vec = uint16_t(1u << f);
            for (int b = 0; b < p.n; ++b) if (piv[b] && ((piv[b] >> f) & 1)) vec |= uint16_t(1u << b);
            rad[i].push_back(vec);
        }
    }
    for (int i = 1; i < N; ++i) {
        int best = dp[i];
        bool nonzero = false;
        for (int m = 1; m < 64 && !nonzero; ++m) if ((ST6.subs[i] >> m) & 1ULL)
            for (uint16_t v : rad[0]) if (act6(p, m, v)) { nonzero = true; break; }
        if (nonzero) {
            int mn = 100;
            for (int h : ST6.hps[i]) mn = std::min(mn, dp[h]);
            best = std::max(best, 1 + mn);
        }
        int dS = (int)rad[i].size();
        for (int h : ST6.hps[i]) {
            int dH = (int)rad[h].size();
            if (dH <= dS) { best = std::max(best, dp[h]); continue; }
            int extra = 0;
            for (int m = 1; m < 64; ++m) if (((ST6.subs[i] >> m) & 1ULL) && !((ST6.subs[h] >> m) & 1ULL)) { extra = m; break; }
            uint16_t piv[14] = {0}; int rk = 0;
            for (int a = 0; a < dH; ++a) {
                uint16_t av = act6(p, extra, rad[h][a]), row = 0;
                for (int b = 0; b < dH; ++b) if (popc(av & rad[h][b]) & 1) row |= uint16_t(1u << b);
                for (int c = dH - 1; c >= 0; --c) if ((row >> c) & 1) {
                    if (piv[c]) row ^= piv[c]; else { piv[c] = row; rk++; break; }
                }
            }
            best = std::max(best, dp[h] + dH - dS - rk / 2);
        }
        dp[i] = best;
    }
    if (hpHist) {
        for (int i = 0; i < 20; ++i) hpHist[i] = 0;
        for (int h : ST6.hps[N - 1]) hpHist[dp[h]]++;
    }
    return dp[N - 1];
}

static Pol6 make_o07_s3() {
    Pol6 p; p.n = 14;
    auto add = [&](int o, int u, int v) { p.P[o][u] ^= (1u << v); p.P[o][v] ^= (1u << u); };
    for (int k = 0; k < 3; ++k) {
        int a = 2 + 4 * k, b = 3 + 4 * k, x0 = 4 + 4 * k, x1 = 5 + 4 * k;
        add(2 * k, a, x0); add(2 * k, b, x1);
        add(2 * k + 1, b, x0); add(2 * k + 1, 0, x0);
        add(2 * k + 1, a, x1); add(2 * k + 1, b, x1); add(2 * k + 1, 1, x1);
    }
    return p;
}

static std::array<uint16_t, 14> make_o07_s3_cols(uint8_t P, uint8_t L0, std::array<int, 3> perm, int sx0) {
    uint8_t Pi = inv2(P), L0i = inv2(L0);
    std::array<uint16_t, 14> cols{};
    for (int bit = 0; bit < 14; ++bit) {
        uint16_t z = 1u << bit;
        int u = (z >> 0) & 1, v = (z >> 1) & 1;
        uint8_t A[3], X[3];
        for (int k = 0; k < 3; ++k) {
            int a = (z >> (2 + 4 * k)) & 1, b = (z >> (3 + 4 * k)) & 1;
            int x0 = (z >> (4 + 4 * k)) & 1, x1 = (z >> (5 + 4 * k)) & 1;
            A[k] = a | (b << 1) | ((b ^ u) << 2) | ((a ^ b ^ v) << 3);
            X[k] = x0 | (x1 << 1);
        }
        if (sx0) {
            int lx = X[0] & 1, mx = (X[0] >> 1) & 1;
            A[0] ^= (lx ? 9 : 0) ^ (mx ? 14 : 0);
        }
        uint8_t nA[3], nX[3];
        for (int k = 0; k < 3; ++k) {
            uint8_t M = mul2(mul2(P, A[k]), Pi);
            uint8_t xv = mul_vec(P, X[k]);
            if (k == 0) { M = mul2(mul2(L0, M), L0); xv = mul_vec(L0i, xv); }
            nA[k] = M; nX[k] = xv;
        }
        uint8_t pA[3], pX[3];
        for (int k = 0; k < 3; ++k) { pA[k] = nA[perm[k]]; pX[k] = nX[perm[k]]; }
        int nu = ((pA[0] >> 1) & 1) ^ ((pA[0] >> 2) & 1);
        int nv = ((pA[0] >> 0) & 1) ^ ((pA[0] >> 1) & 1) ^ ((pA[0] >> 3) & 1);
        for (int k = 1; k < 3; ++k) {
            assert((((pA[k] >> 1) & 1) ^ ((pA[k] >> 2) & 1)) == nu);
            assert((((pA[k] >> 0) & 1) ^ ((pA[k] >> 1) & 1) ^ ((pA[k] >> 3) & 1)) == nv);
        }
        uint16_t col = nu | (nv << 1);
        for (int k = 0; k < 3; ++k)
            col |= ((pA[k] & 1) << (2 + 4 * k)) | (((pA[k] >> 1) & 1) << (3 + 4 * k)) | (pX[k] << (4 + 4 * k));
        cols[bit] = col;
    }
    return cols;
}

static Pol6 make_o05_s3() {
    Pol6 p; p.n = 14;
    auto add = [&](int o, int u, int v) { p.P[o][u] ^= (1u << v); p.P[o][v] ^= (1u << u); };
    for (int k = 0; k < 3; ++k) {
        int a = 2 + 4 * k, b = 3 + 4 * k, x0 = 4 + 4 * k, x1 = 5 + 4 * k;
        add(2 * k, a, x0); add(2 * k, b, x1);
        add(2 * k + 1, 0, x0); add(2 * k + 1, a, x1); add(2 * k + 1, 1, x1);
    }
    return p;
}

static std::array<uint16_t, 14> make_o05_s3_cols(int kind) {
    std::array<uint16_t, 14> cols{};
    for (int bit = 0; bit < 14; ++bit) {
        uint16_t z = 1u << bit;
        int c = (z >> 0) & 1, t = (z >> 1) & 1;
        int a[3], b[3], x0[3], x1[3];
        for (int k = 0; k < 3; ++k) {
            a[k] = (z >> (2 + 4 * k)) & 1; b[k] = (z >> (3 + 4 * k)) & 1;
            x0[k] = (z >> (4 + 4 * k)) & 1; x1[k] = (z >> (5 + 4 * k)) & 1;
        }
        if (kind == 0) {
            std::swap(a[0], a[1]); std::swap(b[0], b[1]); std::swap(x0[0], x0[1]); std::swap(x1[0], x1[1]);
        } else if (kind == 1) {
            int ta = a[0], tb = b[0], tx0 = x0[0], tx1 = x1[0];
            a[0] = a[1]; b[0] = b[1]; x0[0] = x0[1]; x1[0] = x1[1];
            a[1] = a[2]; b[1] = b[2]; x0[1] = x0[2]; x1[1] = x1[2];
            a[2] = ta; b[2] = tb; x0[2] = tx0; x1[2] = tx1;
        } else if (kind == 2) {
            b[0] ^= x1[0];
        } else if (kind == 3) {
            a[0] ^= x1[0]; b[0] ^= x0[0];
        } else if (kind == 4) {
            int na = a[0] ^ c, nb = b[0] ^ c ^ t, nx0 = x0[0] ^ x1[0], nx1 = x1[0];
            a[0] = na; b[0] = nb; x0[0] = nx0; x1[0] = nx1;
        } else if (kind == 5) {
            for (int k = 0; k < 3; ++k) {
                int na = a[k] ^ c, nb = a[k] ^ b[k] ^ t;
                a[k] = na; b[k] = nb;
            }
            t ^= c;
        }
        uint16_t col = c | (t << 1);
        for (int k = 0; k < 3; ++k)
            col |= (a[k] << (2 + 4 * k)) | (b[k] << (3 + 4 * k)) | (x0[k] << (4 + 4 * k)) | (x1[k] << (5 + 4 * k));
        cols[bit] = col;
    }
    return cols;
}

static void audit_s3_family(
    const char *label, const SubTable6 &ST6, const Pol6 &base,
    const std::vector<std::array<uint16_t, 14>> &genCols, std::ostream &os) {
    std::vector<std::array<uint16_t, 14>> genRows;
    for (size_t i = 0; i < genCols.size(); ++i) {
        assert_polar_span_preserved<14, 6>(label, (int)i, base.P, genCols[i]);
        genRows.push_back(cols_to_rows<14>(genCols[i]));
    }
    int baseUnseeded = run_dp6(ST6, base, false);
    int hpSeeded[20]{};
    int baseSeeded = run_dp6(ST6, base, true, hpSeeded);

    std::vector<int> vis(16384, 0);
    std::vector<std::pair<uint16_t, int>> orbits;
    int totalForms = 0;
    for (int w = 1; w < 16384; ++w) if (!vis[w]) {
        std::queue<uint16_t> q;
        vis[w] = 1; q.push((uint16_t)w);
        int sz = 0;
        while (!q.empty()) {
            uint16_t cur = q.front(); q.pop(); sz++;
            for (const auto &gr : genRows) {
                uint16_t nxt = dual_apply<14>(gr, cur);
                if (!vis[nxt]) { vis[nxt] = 1; q.push(nxt); }
            }
        }
        orbits.push_back({(uint16_t)w, sz});
        totalForms += sz;
    }
    assert(totalForms == 16383);

    int orbHist[20]{}, formHist[20]{};
    for (auto &[rep, sz] : orbits) {
        int lb = run_dp6(ST6, restrict_pol6(base, rep), false);
        orbHist[lb]++;
        formHist[lb] += sz;
    }
    os << label << " forms=16383 orbits=" << orbits.size()
       << " base_unseeded=" << baseUnseeded << " base_seeded=" << baseSeeded << " seeded_hp=";
    bool first = true;
    for (int i = 0; i < 20; ++i) if (hpSeeded[i]) { if (!first) os << ","; os << i << ":" << hpSeeded[i]; first = false; }
    os << " step1_orb_hist=";
    first = true;
    for (int i = 0; i < 20; ++i) if (orbHist[i]) { if (!first) os << ","; os << i << ":" << orbHist[i]; first = false; }
    os << " step1_form_hist=";
    first = true;
    for (int i = 0; i < 20; ++i) if (formHist[i]) { if (!first) os << ","; os << i << ":" << formHist[i]; first = false; }
    os << "\n";
}

// ========================= PART 4: O07 & O05 s = 2 with 2-bit shared oracle =========================

struct Pol4 {
    int n = 10;
    std::array<std::array<uint16_t, 10>, 4> P{};
};

static inline uint16_t act4(const Pol4 &p, int mask, uint16_t v) {
    uint16_t r = 0;
    for (int o = 0; o < 4; ++o) if ((mask >> o) & 1)
        for (int i = 0; i < p.n; ++i) if ((v >> i) & 1) r ^= p.P[o][i];
    return r;
}

static Pol4 restrict_pol4(const Pol4 &p, uint16_t w) {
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

static uint16_t restrict_form10(uint16_t w, uint16_t f) {
    int piv = ctz(w), fp = (f >> piv) & 1;
    uint16_t out = 0; int ci = 0;
    for (int i = 0; i < 10; ++i) {
        if (i == piv) continue;
        if (((f >> i) & 1) ^ (fp & ((w >> i) & 1))) out |= uint16_t(1u << ci);
        ci++;
    }
    return out;
}

struct SubTable4 {
    std::vector<uint16_t> subs;
    std::vector<std::vector<int>> hps;
    std::vector<int> dim;
    std::vector<std::vector<int>> basis;
    SubTable4() {
        std::unordered_map<uint16_t, int> id;
        std::vector<uint16_t> cur = {1}; id[1] = 0;
        for (int d = 0; d < 4; ++d) {
            std::vector<uint16_t> nxt;
            for (uint16_t s : cur) for (int v = 1; v < 16; ++v) if (!((s >> v) & 1)) {
                uint16_t ns = s; for (int u = 0; u < 16; ++u) if ((s >> u) & 1) ns |= uint16_t(1u << (u ^ v));
                if (!id.count(ns)) { id[ns] = (int)id.size(); nxt.push_back(ns); }
            }
            cur.insert(cur.end(), nxt.begin(), nxt.end());
        }
        subs.resize(id.size()); for (auto &kv : id) subs[kv.second] = kv.first;
        std::sort(subs.begin(), subs.end(), [](uint16_t a, uint16_t b) {
            return popc(a) != popc(b) ? popc(a) < popc(b) : a < b;
        });
        dim.resize(subs.size()); hps.resize(subs.size()); basis.resize(subs.size());
        for (int i = 0; i < (int)subs.size(); ++i) {
            dim[i] = __builtin_ctz(popc(subs[i]));
            for (int j = 0; j < i; ++j)
                if (dim[j] == dim[i] - 1 && (subs[j] & subs[i]) == subs[j]) hps[i].push_back(j);
            uint16_t sp = 1;
            for (int v = 1; v < 16; ++v) if (((subs[i] >> v) & 1) && !((sp >> v) & 1)) {
                basis[i].push_back(v);
                uint16_t nsp = sp; for (int u = 0; u < 16; ++u) if ((sp >> u) & 1) nsp |= uint16_t(1u << (u ^ v));
                sp = nsp;
            }
        }
    }
};

static int run_dp4(const SubTable4 &ST4, const Pol4 &p, const std::vector<uint16_t> &P_forms) {
    int N = (int)ST4.subs.size();
    std::vector<std::vector<uint16_t>> rad(N);
    std::vector<int> dp(N, 0);
    for (int i = 0; i < N; ++i) {
        uint16_t piv[10] = {0};
        for (uint16_t w : P_forms) {
            uint16_t row = w;
            for (int b = p.n - 1; b >= 0; --b) if ((row >> b) & 1) { if (piv[b]) row ^= piv[b]; else { piv[b] = row; break; } }
        }
        for (int v : ST4.basis[i]) {
            for (int j = 0; j < p.n; ++j) {
                uint16_t row = act4(p, v, uint16_t(1u << j));
                for (int b = p.n - 1; b >= 0; --b) if ((row >> b) & 1) { if (piv[b]) row ^= piv[b]; else { piv[b] = row; break; } }
            }
        }
        for (int b = 0; b < p.n; ++b) if (piv[b]) for (int c = b + 1; c < p.n; ++c) if ((piv[c] >> b) & 1) piv[c] ^= piv[b];
        for (int f = 0; f < p.n; ++f) if (!piv[f]) {
            uint16_t vec = uint16_t(1u << f);
            for (int b = 0; b < p.n; ++b) if (piv[b] && ((piv[b] >> f) & 1)) vec |= uint16_t(1u << b);
            rad[i].push_back(vec);
        }
    }
    for (int i = 1; i < N; ++i) {
        int best = 0;
        bool nonzero = false;
        for (int m = 1; m < 16 && !nonzero; ++m) if ((ST4.subs[i] >> m) & 1)
            for (uint16_t v : rad[0]) if (act4(p, m, v)) { nonzero = true; break; }
        if (nonzero) {
            int mn = 100;
            for (int h : ST4.hps[i]) mn = std::min(mn, dp[h]);
            best = std::max(best, 1 + mn);
        }
        int dS = (int)rad[i].size();
        for (int h : ST4.hps[i]) {
            int dH = (int)rad[h].size();
            if (dH <= dS) { best = std::max(best, dp[h]); continue; }
            int extra = 0;
            for (int m = 1; m < 16; ++m) if (((ST4.subs[i] >> m) & 1) && !((ST4.subs[h] >> m) & 1)) { extra = m; break; }
            uint16_t piv[10] = {0}; int rk = 0;
            for (int a = 0; a < dH; ++a) {
                uint16_t av = act4(p, extra, rad[h][a]), row = 0;
                for (int b = 0; b < dH; ++b) if (popc(av & rad[h][b]) & 1) row |= uint16_t(1u << b);
                for (int c = dH - 1; c >= 0; --c) if ((row >> c) & 1) { if (piv[c]) row ^= piv[c]; else { piv[c] = row; rk++; break; } }
            }
            best = std::max(best, dp[h] + dH - dS - rk / 2);
        }
        dp[i] = best;
    }
    return dp[N - 1];
}

static void audit_s2_oracle(const char *label, const SubTable4 &ST4, uint8_t (*eval)(uint16_t), uint16_t s1, uint16_t s2, std::ostream &os) {
    Pol4 base; base.n = 10;
    uint8_t f0 = eval(0);
    for (int i = 0; i < 10; ++i) for (int j = 0; j < 10; ++j) {
        uint8_t v = eval((1u << i) ^ (1u << j)) ^ eval(1u << i) ^ eval(1u << j) ^ f0;
        for (int o = 0; o < 4; ++o) if ((v >> o) & 1) base.P[o][i] |= uint16_t(1u << j);
    }
    int baseRaw = run_dp4(ST4, base, {});
    int baseOr = run_dp4(ST4, base, {s1, s2});
    int histOr[10]{};
    for (uint16_t w = 1; w < 1024; ++w) {
        Pol4 q = restrict_pol4(base, w);
        uint16_t r1 = restrict_form10(w, s1), r2 = restrict_form10(w, s2);
        std::vector<uint16_t> pf;
        if (r1) pf.push_back(r1);
        if (r2 && r2 != r1) pf.push_back(r2);
        histOr[run_dp4(ST4, q, pf)]++;
    }
    os << label << " forms=1023 base_raw=" << baseRaw << " base_oracle=" << baseOr << " step1_oracle_hist=";
    bool first = true;
    for (int i = 0; i < 10; ++i) if (histOr[i]) { if (!first) os << ","; os << i << ":" << histOr[i]; first = false; }
    os << "\n";
}

static uint8_t eval_o07_s2(uint16_t z) {
    uint8_t A = z & 15, al = (z >> 4) & 1, be = (z >> 5) & 1;
    uint8_t Ap = A ^ (al ? 9 : 0) ^ (be ? 14 : 0);
    uint8_t x = (z >> 6) & 3, y = (z >> 8) & 3;
    return mul_vec(A, x) | (mul_vec(Ap, y) << 2);
}

static uint8_t eval_o05_s2(uint16_t z) {
    uint8_t A = z & 15, al = (z >> 4) & 1, be = (z >> 5) & 1;
    uint8_t Ap = A ^ (al ? 9 : 0) ^ (be ? 2 : 0);
    uint8_t x = (z >> 6) & 3, y = (z >> 8) & 3;
    return mul_vec(A, x) | (mul_vec(Ap, y) << 2);
}

} // namespace

int main(int argc, char **argv) {
    int jobs = 4;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--jobs") == 0 && i + 1 < argc) jobs = std::stoi(argv[++i]);
    }
    audit_o09(jobs, std::cout);

    SubTable6 ST6;
    assert(ST6.subs.size() == 2825);
    audit_s3_family("O07_S3_POLAR_1STEP", ST6, make_o07_s3(), {
        make_o07_s3_cols(6, 9, {0, 1, 2}, 0),
        make_o07_s3_cols(11, 9, {0, 1, 2}, 0),
        make_o07_s3_cols(9, 14, {0, 1, 2}, 0),
        make_o07_s3_cols(9, 9, {1, 0, 2}, 0),
        make_o07_s3_cols(9, 9, {1, 2, 0}, 0),
        make_o07_s3_cols(9, 9, {0, 1, 2}, 1)
    }, std::cout);
    audit_s3_family("O05_S3_POLAR_1STEP", ST6, make_o05_s3(), {
        make_o05_s3_cols(0), make_o05_s3_cols(1), make_o05_s3_cols(2),
        make_o05_s3_cols(3), make_o05_s3_cols(4), make_o05_s3_cols(5)
    }, std::cout);

    SubTable4 ST4;
    audit_s2_oracle("O07_S2_ORACLE_1STEP", ST4, eval_o07_s2, 0x6, 0xb, std::cout);
    audit_s2_oracle("O05_S2_ORACLE_1STEP", ST4, eval_o05_s2, 0x4, 0x9, std::cout);
    return 0;
}
