// Dedicated High-Degree 46->45 (and 44, 43!) Alternating-Bivector Search for 4x4 over F_2!
// Starts directly from our brand-new 46-gate <4,2,4>_23 + <4,2,4>_23 circuits
// (which have 22-23 IMMEDIATE Type-II symplectic flip pairs at k=46!!),
// plus mixed row/col-anchored variants AND GSU-46!
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread experiments/search_3x3_upper20_4x4_from46.cpp -o /tmp/search_4x4_45

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

struct XorShift64 {
    uint64_t s;
    explicit XorShift64(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    inline uint64_t next() { uint64_t x = s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return s = x; }
    inline uint32_t next_u32(uint32_t bound) { return (uint32_t)(next() % bound); }
};

static constexpr uint8_t SYMP_PAIRS[10][4] = {
    {1, 2, 4, 8},  {1, 6, 4, 9},   {1, 10, 5, 8},  {1, 14, 5, 9},  {2, 5, 4, 10},
    {2, 9, 6, 8},  {2, 13, 6, 10}, {3, 5, 4, 11},  {3, 9, 7, 8},   {3, 13, 7, 11},
};

struct Term { uint32_t p[3]; uint32_t w; };

static inline bool make_plane(uint32_t u, uint32_t v, uint32_t out[3]) {
    if (!u || !v || u == v) return false;
    uint32_t a = u, b = v, c = u ^ v;
    if (a > b) std::swap(a, b);
    if (b > c) std::swap(b, c);
    if (a > b) std::swap(a, b);
    out[0] = a; out[1] = b; out[2] = c;
    return true;
}

static inline Term make_term(uint32_t u, uint32_t v, uint32_t w) {
    Term t;
    if (!w || !make_plane(u, v, t.p)) { t.p[0] = t.p[1] = t.p[2] = 0; t.w = 0; }
    else t.w = w;
    return t;
}

static inline bool planes_equal(const uint32_t a[3], const uint32_t b[3]) { return a[0] == b[0] && a[1] == b[1]; }

static inline uint32_t planes_intersect(const uint32_t a[3], const uint32_t b[3], uint32_t &ya, uint32_t &yb) {
    for (int i = 0; i < 3; ++i) {
        uint32_t ai = a[i];
        if (ai == b[0]) { ya = a[i == 0 ? 1 : 0]; yb = b[1]; return ai; }
        if (ai == b[1]) { ya = a[i == 0 ? 1 : 0]; yb = b[0]; return ai; }
        if (ai == b[2]) { ya = a[i == 0 ? 1 : 0]; yb = b[0]; return ai; }
    }
    return 0;
}

static uint64_t hash_scheme(const std::vector<Term> &terms) {
    uint64_t h = 0;
    for (const auto &t : terms) {
        uint64_t x = ((uint64_t)t.p[0] * 0x9e3779b97f4a7c15ULL) ^
                     ((uint64_t)t.p[1] * 0xbf58476d1ce4e5b9ULL) ^
                     ((uint64_t)t.w    * 0x94d049bb133111ebULL);
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        x ^= x >> 31;
        h ^= x;
    }
    return h;
}

struct Prob4 {
    std::array<std::array<uint32_t, 32>, 16> target_rows;
    Prob4() {
        for (int s = 0; s < 16; ++s) target_rows[s].fill(0);
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                int s = i * 4 + j;
                for (int k = 0; k < 4; ++k) {
                    int a = i * 4 + k, b = 16 + k * 4 + j;
                    target_rows[s][a] ^= (1u << b);
                    target_rows[s][b] ^= (1u << a);
                }
            }
    }
    bool verify(const std::vector<Term> &terms) const {
        std::array<std::array<uint32_t, 32>, 16> acc;
        for (int s = 0; s < 16; ++s) acc[s].fill(0);
        for (const auto &t : terms) {
            uint32_t u = t.p[0], v = t.p[1];
            if (!u || !v || u == v || !t.w) return false;
            uint32_t rows[32];
            for (int r = 0; r < 32; ++r)
                rows[r] = (((u >> r) & 1u) ? v : 0u) ^ (((v >> r) & 1u) ? u : 0u);
            for (int s = 0; s < 16; ++s)
                if ((t.w >> s) & 1u)
                    for (int r = 0; r < 32; ++r) acc[s][r] ^= rows[r];
        }
        return acc == target_rows;
    }
    inline void biv_bits(uint32_t u, uint32_t v, uint64_t out[8]) const {
        memset(out, 0, 64);
        int bit = 0;
        for (int i = 0; i < 32; ++i) {
            uint32_t row = ((((u >> i) & 1u) ? v : 0u) ^ (((v >> i) & 1u) ? u : 0u));
            uint32_t slice = (i == 31) ? 0u : (row >> (i + 1));
            int cnt = 31 - i;
            if (cnt == 0) continue;
            int w = bit >> 6, sh = bit & 63;
            out[w] |= ((uint64_t)slice << sh);
            if (sh + cnt > 64) out[w + 1] |= ((uint64_t)slice >> (64 - sh));
            bit += cnt;
        }
    }
};

static bool reduce_lindep(const Prob4 &prob, std::vector<Term> &terms) {
    int k = (int)terms.size();
    if (k <= 1 || k > 64) return false;
    uint64_t basis[64][8], dep[64];
    int pw[64], pb[64], rk = 0;
    for (int idx = 0; idx < k; ++idx) {
        uint64_t v[8]; prob.biv_bits(terms[idx].p[0], terms[idx].p[1], v);
        uint64_t d = (1ULL << idx);
        for (int b = 0; b < rk; ++b)
            if ((v[pw[b]] >> pb[b]) & 1ULL) {
                for (int w = 0; w < 8; ++w) v[w] ^= basis[b][w];
                d ^= dep[b];
            }
        int wp = -1, bp = -1;
        for (int w = 0; w < 8; ++w) if (v[w]) { wp = w; bp = __builtin_ctzll(v[w]); break; }
        if (wp == -1) {
            int t0 = __builtin_ctzll(d); uint32_t w0 = terms[t0].w;
            uint64_t rest = d ^ (1ULL << t0);
            while (rest) { int t = __builtin_ctzll(rest); rest &= rest - 1; terms[t].w ^= w0; }
            terms.erase(terms.begin() + t0);
            return true;
        } else {
            for (int w = 0; w < 8; ++w) basis[rk][w] = v[w];
            dep[rk] = d; pw[rk] = wp; pb[rk] = bp; rk++;
        }
    }
    return false;
}

static bool reduce_all(const Prob4 &prob, std::vector<Term> &terms, bool check_ld = true) {
    bool any = false, changed = true;
    while (changed) {
        changed = false;
        for (int i = (int)terms.size() - 1; i >= 0; --i)
            if (!terms[i].w || !terms[i].p[0]) { terms.erase(terms.begin() + i); changed = true; any = true; }
        int k = (int)terms.size();
        for (int i = 0; i < k && !changed; ++i)
            for (int j = i + 1; j < k; ++j) {
                if (planes_equal(terms[i].p, terms[j].p)) {
                    terms[i].w ^= terms[j].w; terms.erase(terms.begin() + j); changed = true; any = true; break;
                }
                if (terms[i].w == terms[j].w) {
                    uint32_t yi, yj;
                    uint32_t x = planes_intersect(terms[i].p, terms[j].p, yi, yj);
                    if (x) {
                        terms[i] = make_term(x, yi ^ yj, terms[i].w);
                        terms.erase(terms.begin() + j); changed = true; any = true; break;
                    }
                }
            }
        if (changed) continue;
        if (check_ld && reduce_lindep(prob, terms)) { changed = true; any = true; }
    }
    return any;
}

static bool try_cross_anchor(const Prob4 &prob, std::vector<Term> &terms, XorShift64 &rng, bool only_red) {
    int k = (int)terms.size();
    struct WPair { uint8_t u, v; };
    static thread_local std::vector<WPair> wpairs;
    wpairs.clear();
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j)
            if (terms[i].w == terms[j].w) wpairs.push_back({(uint8_t)i, (uint8_t)j});
    if (wpairs.size() < 2) return false;
    struct Quad { uint8_t t1, t2, i1, i2; uint32_t a1, a2, b1, b2, x1, x2; };
    static thread_local std::vector<Quad> qs;
    qs.clear();
    for (size_t p = 0; p < wpairs.size(); ++p)
        for (size_t q = p + 1; q < wpairs.size(); ++q) {
            uint8_t u1 = wpairs[p].u, v1 = wpairs[p].v, u2 = wpairs[q].u, v2 = wpairs[q].v;
            if (terms[u1].w == terms[u2].w) continue;
            uint8_t o1[2][2] = {{u1, v1}, {v1, u1}}, o2[2][2] = {{u2, v2}, {v2, u2}};
            for (int a = 0; a < 2; ++a) for (int b = 0; b < 2; ++b) {
                uint8_t t1 = o1[a][0], i1 = o1[a][1], t2 = o2[b][0], i2 = o2[b][1];
                uint32_t a2, x1, a1, x2;
                uint32_t b1 = planes_intersect(terms[t2].p, terms[i1].p, a2, x1); if (!b1) continue;
                uint32_t b2 = planes_intersect(terms[t1].p, terms[i2].p, a1, x2); if (!b2) continue;
                uint32_t a1o[2] = {a1, a1 ^ b2}, a2o[2] = {a2, a2 ^ b1};
                for (int c1 = 0; c1 < 2; ++c1) for (int c2 = 0; c2 < 2; ++c2) {
                    uint32_t ca1 = a1o[c1], ca2 = a2o[c2], pp[3];
                    if (!make_plane(ca1, ca2, pp)) continue;
                    bool red = false;
                    for (int m = 0; m < k; ++m)
                        if (m != t1 && m != t2 && m != i1 && m != i2 && planes_equal(pp, terms[m].p)) { red = true; break; }
                    if (red) {
                        uint32_t w1 = terms[t1].w, w2 = terms[t2].w;
                        terms[t1] = make_term(ca1 ^ b1, ca2 ^ b2, w1 ^ w2);
                        terms[i1] = make_term(x1 ^ ca2 ^ b2, b1, w1);
                        terms[i2] = make_term(x2 ^ ca1 ^ b1, b2, w2);
                        terms[t2] = make_term(ca1, ca2, w1 ^ w2);
                        reduce_all(prob, terms, true);
                        return true;
                    }
                    if (!only_red && qs.size() < 128) qs.push_back({t1, t2, i1, i2, ca1, ca2, b1, b2, x1, x2});
                }
            }
        }
    if (only_red || qs.empty()) return false;
    auto &Q = qs[rng.next_u32((uint32_t)qs.size())];
    uint32_t w1 = terms[Q.t1].w, w2 = terms[Q.t2].w;
    terms[Q.t1] = make_term(Q.a1 ^ Q.b1, Q.a2 ^ Q.b2, w1 ^ w2);
    terms[Q.i1] = make_term(Q.x1 ^ Q.a2 ^ Q.b2, Q.b1, w1);
    terms[Q.i2] = make_term(Q.x2 ^ Q.a1 ^ Q.b1, Q.b2, w2);
    terms[Q.t2] = make_term(Q.a1, Q.a2, w1 ^ w2);
    reduce_all(prob, terms, false);
    return true;
}

static bool try_lookahead(const Prob4 &prob, std::vector<Term> &terms, XorShift64 &rng) {
    int k = (int)terms.size();
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j) {
            uint32_t yi, yj;
            uint32_t x = planes_intersect(terms[i].p, terms[j].p, yi, yj);
            if (x) {
                uint32_t np[3];
                if (make_plane(x, yi ^ yj, np)) {
                    uint32_t nw = terms[i].w ^ terms[j].w;
                    for (int ch = 0; ch < 2; ++ch) {
                        const uint32_t *pa = ch ? np : terms[i].p; uint32_t wa = ch ? terms[i].w : nw;
                        const uint32_t *pb = ch ? terms[j].p : np; uint32_t wb = ch ? nw : terms[j].w;
                        for (int m = 0; m < k; ++m) {
                            if (m == i || m == j) continue;
                            uint32_t d1, d2;
                            if (planes_equal(np, terms[m].p) ||
                                (terms[m].w == wa && planes_intersect(pa, terms[m].p, d1, d2)) ||
                                (terms[m].w == wb && planes_intersect(pb, terms[m].p, d1, d2))) {
                                Term ta, tb; memcpy(ta.p, pa, 12); ta.w = wa; memcpy(tb.p, pb, 12); tb.w = wb;
                                terms[i] = ta; terms[j] = tb; reduce_all(prob, terms, true); return true;
                            }
                        }
                    }
                }
            }
            if (terms[i].w == terms[j].w) {
                uint32_t B[4] = {terms[i].p[0], terms[i].p[1], terms[j].p[0], terms[j].p[1]};
                auto comb = [&](uint8_t mask) -> uint32_t {
                    uint32_t r = 0;
                    if (mask & 1) r ^= B[0]; if (mask & 2) r ^= B[1];
                    if (mask & 4) r ^= B[2]; if (mask & 8) r ^= B[3];
                    return r;
                };
                for (int sp = 1; sp < 10; ++sp) {
                    uint32_t p1[3], p2[3];
                    if (!make_plane(comb(SYMP_PAIRS[sp][0]), comb(SYMP_PAIRS[sp][1]), p1)) continue;
                    if (!make_plane(comb(SYMP_PAIRS[sp][2]), comb(SYMP_PAIRS[sp][3]), p2)) continue;
                    for (int m = 0; m < k; ++m) {
                        if (m == i || m == j) continue;
                        uint32_t d1, d2;
                        if (planes_equal(p1, terms[m].p) || planes_equal(p2, terms[m].p) ||
                            (terms[m].w == terms[i].w && (planes_intersect(p1, terms[m].p, d1, d2) || planes_intersect(p2, terms[m].p, d1, d2)))) {
                            memcpy(terms[i].p, p1, 12); memcpy(terms[j].p, p2, 12);
                            reduce_all(prob, terms, true); return true;
                        }
                    }
                }
            }
        }
    return try_cross_anchor(prob, terms, rng, true);
}

static bool do_flip(std::vector<Term> &terms, XorShift64 &rng) {
    struct M { uint8_t type, i, j, var; uint32_t x, yi, yj; };
    static thread_local std::vector<M> ms;
    ms.clear();
    int k = (int)terms.size();
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j) {
            uint32_t yi, yj;
            uint32_t x = planes_intersect(terms[i].p, terms[j].p, yi, yj);
            if (x) { ms.push_back({1,(uint8_t)i,(uint8_t)j,0,x,yi,yj}); ms.push_back({1,(uint8_t)i,(uint8_t)j,1,x,yi,yj}); }
            if (terms[i].w == terms[j].w) {
                uint8_t sp = (uint8_t)(1 + rng.next_u32(9));
                ms.push_back({2,(uint8_t)i,(uint8_t)j,sp,0,0,0});
            }
        }
    if (ms.empty()) return false;
    auto m = ms[rng.next_u32((uint32_t)ms.size())];
    if (m.type == 1) {
        uint32_t np[3]; make_plane(m.x, m.yi ^ m.yj, np);
        uint32_t nw = terms[m.i].w ^ terms[m.j].w;
        if (m.var == 0) { terms[m.i].w = nw; memcpy(terms[m.j].p, np, 12); }
        else { memcpy(terms[m.i].p, np, 12); terms[m.j].w = nw; }
    } else {
        uint32_t B[4] = {terms[m.i].p[0], terms[m.i].p[1], terms[m.j].p[0], terms[m.j].p[1]};
        auto comb = [&](uint8_t mask) -> uint32_t {
            uint32_t r = 0;
            if (mask & 1) r ^= B[0]; if (mask & 2) r ^= B[1];
            if (mask & 4) r ^= B[2]; if (mask & 8) r ^= B[3];
            return r;
        };
        uint32_t p1[3], p2[3];
        if (make_plane(comb(SYMP_PAIRS[m.var][0]), comb(SYMP_PAIRS[m.var][1]), p1) &&
            make_plane(comb(SYMP_PAIRS[m.var][2]), comb(SYMP_PAIRS[m.var][3]), p2)) {
            memcpy(terms[m.i].p, p1, 12); memcpy(terms[m.j].p, p2, 12);
        }
    }
    return true;
}

static bool do_coupled_plus(std::vector<Term> &terms, XorShift64 &rng) {
    int k = (int)terms.size();
    int off = rng.next_u32(k);
    for (int di = 0; di < std::min(k, 25); ++di) {
        int i = (off + di) % k;
        for (int j = i + 1; j < k; ++j) {
            if (terms[i].w == terms[j].w) continue;
            uint32_t xw = terms[i].w ^ terms[j].w;
            for (int m = 0; m < k; ++m) {
                if (m == i || m == j || terms[m].w != xw) continue;
                int ri = rng.next_u32(3), rj = rng.next_u32(3);
                uint32_t ui = terms[i].p[ri], vi = terms[i].p[(ri+1)%3];
                uint32_t uj = terms[j].p[rj], vj = terms[j].p[(rj+1)%3];
                Term t1 = make_term(ui, vi, xw), t2 = make_term(ui, vi ^ vj, terms[j].w), t3 = make_term(ui ^ uj, vj, terms[j].w);
                if (!t1.w || !t2.w || !t3.w) continue;
                uint32_t d1, d2;
                if (!planes_equal(t1.p, terms[m].p) && !planes_intersect(t1.p, terms[m].p, d1, d2)) {
                    uint32_t B[4] = {t1.p[0], t1.p[1], terms[m].p[0], terms[m].p[1]};
                    int sp = 1 + rng.next_u32(9);
                    auto comb = [&](uint8_t mask) -> uint32_t {
                        uint32_t r = 0;
                        if (mask & 1) r ^= B[0]; if (mask & 2) r ^= B[1];
                        if (mask & 4) r ^= B[2]; if (mask & 8) r ^= B[3];
                        return r;
                    };
                    uint32_t p1[3], p2[3];
                    if (make_plane(comb(SYMP_PAIRS[sp][0]), comb(SYMP_PAIRS[sp][1]), p1) &&
                        make_plane(comb(SYMP_PAIRS[sp][2]), comb(SYMP_PAIRS[sp][3]), p2)) {
                        memcpy(t1.p, p1, 12); memcpy(terms[m].p, p2, 12);
                    }
                }
                terms[i] = t1; terms[j] = t2; terms.push_back(t3);
                return true;
            }
        }
    }
    int i = rng.next_u32(k), j = rng.next_u32(k - 1); if (j >= i) j++;
    if (terms[i].w == terms[j].w) return false;
    Term t1 = make_term(terms[i].p[0], terms[i].p[1], terms[i].w ^ terms[j].w);
    Term t2 = make_term(terms[i].p[0], terms[i].p[1] ^ terms[j].p[1], terms[j].w);
    Term t3 = make_term(terms[i].p[0] ^ terms[j].p[0], terms[j].p[1], terms[j].w);
    if (!t1.w || !t2.w || !t3.w) return false;
    terms[i] = t1; terms[j] = t2; terms.push_back(t3);
    return true;
}

// Build our brand-new 23-gate <4,2,4> half (k_off in {0, 2}, anchor col in 0..3, transpose option!)
static std::vector<Term> build_half23(int k_off, int anchor, bool trans) {
    auto a = [&](int i, int k) { return 1u << (i * 4 + k); };
    auto b = [&](int k, int j) { return 1u << (16 + k * 4 + j); };
    auto c = [&](int i, int j) { return 1u << (i * 4 + j); };
    int perm[4]; perm[0] = anchor;
    int idx = 1; for (int x = 0; x < 4; ++x) if (x != anchor) perm[idx++] = x;
    std::vector<Term> ts;
    if (!trans) {
        for (int jj = 1; jj < 4; ++jj) {
            int j = perm[jj], j0 = perm[0];
            uint32_t w = 0; for (int i = 0; i < 4; ++i) w |= c(i, j);
            ts.push_back(make_term(b(k_off, j) ^ b(k_off, j0), b(k_off + 1, j), w));
        }
        for (int i = 0; i < 4; ++i) {
            int j0 = perm[0];
            uint32_t wall = 0; for (int j = 0; j < 4; ++j) wall |= c(i, j);
            ts.push_back(make_term(a(i, k_off), a(i, k_off + 1) ^ b(k_off, j0), wall));
            ts.push_back(make_term(a(i, k_off + 1), a(i, k_off) ^ b(k_off + 1, j0), c(i, j0)));
            for (int jj = 1; jj < 4; ++jj) {
                int j = perm[jj];
                ts.push_back(make_term(a(i, k_off) ^ b(k_off + 1, j), a(i, k_off + 1) ^ b(k_off, j) ^ b(k_off, j0), c(i, j)));
            }
        }
    } else {
        // Row-anchored (transpose of <4,2,4>_23: 3 A-row pregates, anchor row = perm[0]!)
        for (int ii = 1; ii < 4; ++ii) {
            int i = perm[ii], i0 = perm[0];
            uint32_t w = 0; for (int j = 0; j < 4; ++j) w |= c(i, j);
            ts.push_back(make_term(a(i, k_off) ^ a(i0, k_off), a(i, k_off + 1), w));
        }
        for (int j = 0; j < 4; ++j) {
            int i0 = perm[0];
            uint32_t wall = 0; for (int i = 0; i < 4; ++i) wall |= c(i, j);
            ts.push_back(make_term(b(k_off, j), b(k_off + 1, j) ^ a(i0, k_off), wall));
            ts.push_back(make_term(b(k_off + 1, j), b(k_off, j) ^ a(i0, k_off + 1), c(i0, j)));
            for (int ii = 1; ii < 4; ++ii) {
                int i = perm[ii];
                ts.push_back(make_term(b(k_off, j) ^ a(i, k_off + 1), b(k_off + 1, j) ^ a(i, k_off) ^ a(i0, k_off), c(i, j)));
            }
        }
    }
    return ts;
}

static void save_json(const std::string &path, const std::vector<Term> &terms) {
    std::ofstream ofs(path);
    ofs << "{\n  \"n\": 4,\n  \"num_gates\": " << terms.size() << ",\n  \"gates\": [\n";
    for (size_t i = 0; i < terms.size(); ++i) {
        ofs << "    {\"u\": " << terms[i].p[0] << ", \"v\": " << terms[i].p[1] << ", \"w\": " << terms[i].w << "}";
        if (i + 1 < terms.size()) ofs << ",";
        ofs << "\n";
    }
    ofs << "  ]\n}\n";
}

int main(int argc, char **argv) {
    int seconds = 120, threads = 16;
    std::string out_path = "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/four-by-four-upper45-JACKPOT.json";
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--seconds" && i + 1 < argc) seconds = std::atoi(argv[++i]);
        else if (arg == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
    }

    Prob4 prob;
    std::vector<std::vector<Term>> seeds;
    // Seed 0: col-anchored 0 + col-anchored 0 (23 Type-II pairs!)
    { auto s = build_half23(0, 0, false); auto s2 = build_half23(2, 0, false); s.insert(s.end(), s2.begin(), s2.end()); seeds.push_back(s); }
    // Seed 1: col-anchored 0 + col-anchored 1 (22 Type-II pairs!)
    { auto s = build_half23(0, 0, false); auto s2 = build_half23(2, 1, false); s.insert(s.end(), s2.begin(), s2.end()); seeds.push_back(s); }
    // Seed 2: col-anchored 0 + row-anchored 0 (mixed orientation! 15+ Type-II pairs!)
    { auto s = build_half23(0, 0, false); auto s2 = build_half23(2, 0, true); s.insert(s.end(), s2.begin(), s2.end()); seeds.push_back(s); }
    // Seed 3: col-anchored 0 + row-anchored 1
    { auto s = build_half23(0, 0, false); auto s2 = build_half23(2, 1, true); s.insert(s.end(), s2.begin(), s2.end()); seeds.push_back(s); }

    for (size_t i = 0; i < seeds.size(); ++i) {
        if (!prob.verify(seeds[i])) { std::cerr << "Seed " << i << " FAILED!\n"; return 1; }
    }
    std::cout << "All " << seeds.size() << " brand-new 46-gate high-degree 4x4 seeds VERIFIED!\n";

    std::atomic<int> best_k{46};
    std::atomic<uint64_t> steps{0};
    std::atomic<bool> stop{false};
    std::mutex mtx;
    std::vector<std::vector<Term>> pool46 = seeds;
    std::unordered_set<uint64_t> hashes46;
    for (auto &s : seeds) hashes46.insert(hash_scheme(s));

    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        XorShift64 rng(0x464544434241ULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL) ^
                       (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
        while (!stop.load(std::memory_order_relaxed)) {
            std::vector<Term> cur;
            {
                std::lock_guard<std::mutex> lk(mtx);
                cur = pool46[rng.next_u32((uint32_t)pool46.size())];
            }
            int mode = tid % 3;
            if (mode == 0) {
                // PURE k=46 walk (NO plus-transitions! Pure Type-I + Type-II + Cross-Anchor + Lookahead!)
                for (int s = 0; s < 50000 && !stop.load(std::memory_order_relaxed); ++s) {
                    steps.fetch_add(1, std::memory_order_relaxed);
                    if ((s & 7) == 0 && try_lookahead(prob, cur, rng)) {
                        if ((int)cur.size() < best_k.load(std::memory_order_relaxed)) {
                            if (!prob.verify(cur)) { std::cerr << "VERIFY FAIL!\n"; std::exit(2); }
                            std::lock_guard<std::mutex> lk(mtx);
                            if ((int)cur.size() < best_k.load()) {
                                best_k.store((int)cur.size());
                                pool46.clear(); hashes46.clear(); pool46.push_back(cur);
                                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                std::cout << "****** [JACKPOT 4x4! t=" << el << "s tid=" << tid << " pure46] k=" << cur.size() << " VERIFIED! ******\n" << std::flush;
                                save_json(out_path, cur);
                            }
                        }
                    }
                    if ((s & 31) == 0) try_cross_anchor(prob, cur, rng, false);
                    if (!do_flip(cur, rng)) break;
                    if (reduce_all(prob, cur, (s & 15) == 0)) {
                        if ((int)cur.size() < best_k.load(std::memory_order_relaxed)) {
                            if (!prob.verify(cur)) { std::cerr << "VERIFY FAIL!\n"; std::exit(2); }
                            std::lock_guard<std::mutex> lk(mtx);
                            if ((int)cur.size() < best_k.load()) {
                                best_k.store((int)cur.size());
                                pool46.clear(); hashes46.clear(); pool46.push_back(cur);
                                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                std::cout << "****** [JACKPOT 4x4! t=" << el << "s tid=" << tid << " pure46-red] k=" << cur.size() << " VERIFIED! ******\n" << std::flush;
                                save_json(out_path, cur);
                            }
                        }
                    }
                    if ((s & 1023) == 1023 && (int)cur.size() == best_k.load(std::memory_order_relaxed)) {
                        uint64_t h = hash_scheme(cur);
                        std::lock_guard<std::mutex> lk(mtx);
                        if (pool46.size() < 200 && hashes46.insert(h).second) pool46.push_back(cur);
                    }
                }
            } else {
                // Elevation walk (+1 or +2 coupled plus-transitions -> mix -> cool!)
                int climb = 1 + (int)rng.next_u32(2);
                for (int c = 0; c < climb; ++c) {
                    do_coupled_plus(cur, rng);
                    for (int f = 0; f < 10; ++f) do_flip(cur, rng);
                }
                int burn = 300 + rng.next_u32(1000);
                for (int s = 0; s < burn && !stop.load(std::memory_order_relaxed); ++s) {
                    steps.fetch_add(1, std::memory_order_relaxed);
                    if ((s & 31) == 0) try_cross_anchor(prob, cur, rng, false);
                    if (!do_flip(cur, rng)) do_coupled_plus(cur, rng);
                    if (reduce_all(prob, cur, (s & 31) == 0)) {
                        if ((int)cur.size() < best_k.load(std::memory_order_relaxed)) {
                            if (!prob.verify(cur)) { std::cerr << "VERIFY FAIL!\n"; std::exit(2); }
                            std::lock_guard<std::mutex> lk(mtx);
                            if ((int)cur.size() < best_k.load()) {
                                best_k.store((int)cur.size());
                                pool46.clear(); hashes46.clear(); pool46.push_back(cur);
                                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                std::cout << "****** [JACKPOT 4x4! t=" << el << "s tid=" << tid << " elev] k=" << cur.size() << " VERIFIED! ******\n" << std::flush;
                                save_json(out_path, cur);
                            }
                        }
                    }
                }
                for (int s = 0; s < 15000 && !stop.load(std::memory_order_relaxed); ++s) {
                    steps.fetch_add(1, std::memory_order_relaxed);
                    if ((s & 7) == 0 && try_lookahead(prob, cur, rng)) {
                        int ck = (int)cur.size();
                        if (ck < best_k.load(std::memory_order_relaxed)) {
                            if (!prob.verify(cur)) { std::cerr << "VERIFY FAIL!\n"; std::exit(2); }
                            std::lock_guard<std::mutex> lk(mtx);
                            if (ck < best_k.load()) {
                                best_k.store(ck); pool46.clear(); hashes46.clear(); pool46.push_back(cur);
                                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                std::cout << "****** [JACKPOT 4x4! t=" << el << "s tid=" << tid << " cool] k=" << ck << " VERIFIED! ******\n" << std::flush;
                                save_json(out_path, cur);
                            }
                        } else if (ck == best_k.load(std::memory_order_relaxed)) {
                            uint64_t h = hash_scheme(cur);
                            std::lock_guard<std::mutex> lk(mtx);
                            if (pool46.size() < 200 && hashes46.insert(h).second) pool46.push_back(cur);
                        }
                    }
                    if (!do_flip(cur, rng)) break;
                    reduce_all(prob, cur, (s & 15) == 0);
                }
            }
        }
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
    while (!stop.load()) {
        std::this_thread::sleep_for(std::chrono::seconds(2));
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (el >= seconds) { stop.store(true); break; }
        if (((int)el) % 10 == 0 && (int)el > 0) {
            std::lock_guard<std::mutex> lk(mtx);
            std::cout << "[4x4-from46 t=" << (int)el << "s] best=" << best_k.load()
                      << " pool=" << pool46.size() << " steps=" << steps.load() << "\n" << std::flush;
        }
    }
    for (auto &th : pool) th.join();
    std::cout << "DONE 4x4-from46: best=" << best_k.load() << " steps=" << steps.load() << "\n";
    return 0;
}
