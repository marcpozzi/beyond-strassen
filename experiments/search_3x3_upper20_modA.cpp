// Modulo-(A x A) Alternating-Bivector Flip Graph Engine over F_2!
// Searches for minimum number `m` of mixed gates computing binary n x n matrix multiplication
// C = A * B modulo arbitrary quadratic A x A pregates!
// Whenever a low-m circuit is found, immediately compresses its residual A x A error tensor E_A
// to `p` pure A x A pregates, yielding a 100% VERIFIED full (m + p)-gate unrestricted circuit!
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread experiments/search_3x3_upper20_modA.cpp -o /tmp/modA_search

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
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

struct XorShift64 {
    uint64_t s;
    explicit XorShift64(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    inline uint64_t next() {
        uint64_t x = s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return s = x;
    }
    inline uint32_t next_u32(uint32_t bound) { return (uint32_t)(next() % bound); }
};

static constexpr uint8_t SYMP_PAIRS[10][4] = {
    {1, 2, 4, 8},  {1, 6, 4, 9},   {1, 10, 5, 8},  {1, 14, 5, 9},  {2, 5, 4, 10},
    {2, 9, 6, 8},  {2, 13, 6, 10}, {3, 5, 4, 11},  {3, 9, 7, 8},   {3, 13, 7, 11},
};

struct Term {
    uint32_t p[3];
    uint32_t w;
};

static inline bool make_plane(uint32_t u, uint32_t v, uint32_t out[3]) {
    if (u == 0 || v == 0 || u == v) return false;
    uint32_t a = u, b = v, c = u ^ v;
    if (a > b) std::swap(a, b);
    if (b > c) std::swap(b, c);
    if (a > b) std::swap(a, b);
    out[0] = a; out[1] = b; out[2] = c;
    return true;
}

// Make term canonicalized modulo A x A!
// - If both u, v are pure A (b_mask parts == 0) -> vanishes (w = 0)!
// - If one of the 3 plane vectors is pure A (say x = (a, 0)), then the other vector's A-part
//   cancels modulo A x A, so replace plane with { (a, 0), (0, b), (a, b) }!
static inline Term make_term_modA(uint32_t u, uint32_t v, uint32_t w, uint32_t a_mask, uint32_t b_mask) {
    Term t;
    t.p[0] = t.p[1] = t.p[2] = 0; t.w = 0;
    if (w == 0 || !make_plane(u, v, t.p)) return t;
    uint32_t b0 = t.p[0] & b_mask, b1 = t.p[1] & b_mask, b2 = t.p[2] & b_mask;
    if (b0 == 0 && b1 == 0) { t.p[0] = t.p[1] = t.p[2] = 0; return t; } // pure A x A -> 0!
    // Check if any of the 3 vectors has zero B-part (i.e. pure A!)
    for (int r = 0; r < 3; ++r) {
        if ((t.p[r] & b_mask) == 0) {
            uint32_t pureA = t.p[r];
            uint32_t pureB = t.p[(r + 1) % 3] & b_mask;
            if (!make_plane(pureA, pureB, t.p)) { t.p[0] = t.p[1] = t.p[2] = 0; return t; }
            t.w = w;
            return t;
        }
    }
    t.w = w;
    return t;
}

static inline Term make_term_raw(uint32_t u, uint32_t v, uint32_t w) {
    Term t;
    if (w == 0 || !make_plane(u, v, t.p)) { t.p[0] = t.p[1] = t.p[2] = 0; t.w = 0; }
    else t.w = w;
    return t;
}

static inline bool planes_equal(const uint32_t a[3], const uint32_t b[3]) {
    return a[0] == b[0] && a[1] == b[1];
}

static inline uint32_t planes_intersect(const uint32_t a[3], const uint32_t b[3], uint32_t &ya, uint32_t &yb) {
    for (int i = 0; i < 3; ++i) {
        uint32_t ai = a[i];
        if (ai == b[0]) { ya = a[i == 0 ? 1 : 0]; yb = b[1]; return ai; }
        if (ai == b[1]) { ya = a[i == 0 ? 1 : 0]; yb = b[0]; return ai; }
        if (ai == b[2]) { ya = a[i == 0 ? 1 : 0]; yb = b[0]; return ai; }
    }
    return 0;
}

struct Problem {
    int n, n2, n_vars, n_out;
    uint32_t a_mask, b_mask;
    int n_pairs_modA, n_words_modA;
    std::vector<std::array<uint32_t, 32>> target_rows;

    explicit Problem(int n_) : n(n_), n2(n_ * n_), n_vars(2 * n_ * n_), n_out(n_ * n_) {
        a_mask = (1u << n2) - 1u;
        b_mask = a_mask << n2;
        // Pairs (i < j) with j >= n2: count = n2*n2 + n2*(n2-1)/2
        n_pairs_modA = n2 * n2 + n2 * (n2 - 1) / 2;
        n_words_modA = (n_pairs_modA + 63) / 64;
        target_rows.assign(n_out, {});
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                int s = i * n + j;
                for (int k = 0; k < n; ++k) {
                    int a_idx = i * n + k, b_idx = n2 + k * n + j;
                    target_rows[s][a_idx] ^= (1u << b_idx);
                    target_rows[s][b_idx] ^= (1u << a_idx);
                }
            }
    }

    // Verify exact agreement on ALL A x B and B x B entries (ignoring A x A entries!)
    bool verify_modA(const std::vector<Term> &terms) const {
        std::vector<std::array<uint32_t, 32>> acc(n_out);
        for (int s = 0; s < n_out; ++s) acc[s].fill(0);
        for (const auto &t : terms) {
            uint32_t u = t.p[0], v = t.p[1];
            if (!u || !v || u == v || !t.w) return false;
            uint32_t rows[32];
            for (int r = 0; r < n_vars; ++r) {
                uint32_t row = 0;
                if ((u >> r) & 1u) row ^= v;
                if ((v >> r) & 1u) row ^= u;
                rows[r] = row;
            }
            for (int s = 0; s < n_out; ++s)
                if ((t.w >> s) & 1u)
                    for (int r = 0; r < n_vars; ++r) acc[s][r] ^= rows[r];
        }
        for (int s = 0; s < n_out; ++s) {
            for (int r = 0; r < n2; ++r) {
                if ((acc[s][r] & b_mask) != (target_rows[s][r] & b_mask)) return false;
            }
            for (int r = n2; r < n_vars; ++r) {
                if (acc[s][r] != target_rows[s][r]) return false;
            }
        }
        return true;
    }

    // Verify full exact agreement (including A x A == 0!)
    bool verify_full(const std::vector<Term> &terms) const {
        std::vector<std::array<uint32_t, 32>> acc(n_out);
        for (int s = 0; s < n_out; ++s) acc[s].fill(0);
        for (const auto &t : terms) {
            uint32_t u = t.p[0], v = t.p[1];
            if (!u || !v || u == v || !t.w) return false;
            uint32_t rows[32];
            for (int r = 0; r < n_vars; ++r) {
                uint32_t row = 0;
                if ((u >> r) & 1u) row ^= v;
                if ((v >> r) & 1u) row ^= u;
                rows[r] = row;
            }
            for (int s = 0; s < n_out; ++s)
                if ((t.w >> s) & 1u)
                    for (int r = 0; r < n_vars; ++r) acc[s][r] ^= rows[r];
        }
        for (int s = 0; s < n_out; ++s)
            for (int r = 0; r < n_vars; ++r)
                if (acc[s][r] != target_rows[s][r]) return false;
        return true;
    }

    inline void bivector_bits_modA(uint32_t u, uint32_t v, uint64_t out[8]) const {
        for (int w = 0; w < n_words_modA; ++w) out[w] = 0;
        int bit = 0;
        for (int i = 0; i < n_vars; ++i) {
            uint32_t row = 0;
            if ((u >> i) & 1u) row ^= v;
            if ((v >> i) & 1u) row ^= u;
            int j_start = std::max(i + 1, n2);
            if (j_start >= n_vars) continue;
            uint32_t slice = row >> j_start;
            int cnt = n_vars - j_start;
            int word = bit >> 6, shift = bit & 63;
            out[word] |= ((uint64_t)slice << shift);
            if (shift + cnt > 64) out[word + 1] |= ((uint64_t)slice >> (64 - shift));
            bit += cnt;
        }
    }
};

// Compress the pure A x A error tensor E_A = sum (u_A ^ v_A) (x) w_t into minimal pregates!
// Runs fast exact linear-dependence + same-plane + same-w symplectic reduction + short flip walk!
static std::vector<Term> compress_A_pregates(const Problem &prob, const std::vector<Term> &mixed_terms, XorShift64 &rng) {
    std::vector<Term> preg;
    for (const auto &t : mixed_terms) {
        uint32_t uA = t.p[0] & prob.a_mask;
        uint32_t vA = t.p[1] & prob.a_mask;
        Term p = make_term_raw(uA, vA, t.w);
        if (p.w) preg.push_back(p);
    }
    // Reduce pure A x A terms (on n2 variables!)
    auto reduce_pureA = [&](std::vector<Term> &ts) {
        bool changed = true;
        while (changed) {
            changed = false;
            for (int i = (int)ts.size() - 1; i >= 0; --i)
                if (!ts[i].w || !ts[i].p[0]) { ts.erase(ts.begin() + i); changed = true; }
            int k = (int)ts.size();
            for (int i = 0; i < k && !changed; ++i) {
                for (int j = i + 1; j < k; ++j) {
                    if (planes_equal(ts[i].p, ts[j].p)) {
                        ts[i].w ^= ts[j].w; ts.erase(ts.begin() + j); changed = true; break;
                    }
                    if (ts[i].w == ts[j].w) {
                        uint32_t yi, yj;
                        uint32_t x = planes_intersect(ts[i].p, ts[j].p, yi, yj);
                        if (x) {
                            ts[i] = make_term_raw(x, yi ^ yj, ts[i].w);
                            ts.erase(ts.begin() + j); changed = true; break;
                        }
                    }
                }
            }
            if (changed) continue;
            // Linear dependence in Alt_{n2}(F_2) (<= 120 bits -> 2 uint64_t words!)
            k = (int)ts.size();
            if (k > 1 && k <= 64) {
                uint64_t B[64][2], dep[64];
                int pw[64], pb[64], rk = 0;
                for (int idx = 0; idx < k; ++idx) {
                    uint64_t v[2] = {0, 0};
                    int bit = 0;
                    uint32_t u = ts[idx].p[0], vv = ts[idx].p[1];
                    for (int r = 0; r < prob.n2; ++r) {
                        uint32_t row = (((u >> r) & 1u) ? vv : 0u) ^ (((vv >> r) & 1u) ? u : 0u);
                        row >>= (r + 1);
                        int cnt = prob.n2 - 1 - r;
                        int w = bit >> 6, sh = bit & 63;
                        v[w] |= ((uint64_t)row << sh);
                        if (sh + cnt > 64) v[w + 1] |= ((uint64_t)row >> (64 - sh));
                        bit += cnt;
                    }
                    uint64_t d = (1ULL << idx);
                    for (int b = 0; b < rk; ++b)
                        if ((v[pw[b]] >> pb[b]) & 1ULL) { v[0] ^= B[b][0]; v[1] ^= B[b][1]; d ^= dep[b]; }
                    int w = v[0] ? 0 : (v[1] ? 1 : -1);
                    if (w == -1) {
                        int t0 = __builtin_ctzll(d);
                        uint32_t w0 = ts[t0].w;
                        uint64_t rest = d ^ (1ULL << t0);
                        while (rest) { int t = __builtin_ctzll(rest); rest &= rest - 1; ts[t].w ^= w0; }
                        ts.erase(ts.begin() + t0);
                        changed = true; break;
                    } else {
                        B[rk][0] = v[0]; B[rk][1] = v[1]; dep[rk] = d;
                        pw[rk] = w; pb[rk] = __builtin_ctzll(v[w]); rk++;
                    }
                }
            }
        }
    };

    reduce_pureA(preg);
    // Also run a quick 200-step flip reduction on preg!
    std::vector<Term> best = preg;
    for (int s = 0; s < 200 && !preg.empty(); ++s) {
        int k = (int)preg.size();
        // Find random Type-I or Type-II flip on preg
        struct M { int type, i, j; uint32_t x, yi, yj; };
        std::vector<M> ms;
        for (int i = 0; i < k; ++i)
            for (int j = i + 1; j < k; ++j) {
                uint32_t yi, yj;
                uint32_t x = planes_intersect(preg[i].p, preg[j].p, yi, yj);
                if (x) ms.push_back({1, i, j, x, yi, yj});
                if (preg[i].w == preg[j].w) ms.push_back({2, i, j, 0, 0, 0});
            }
        if (ms.empty()) break;
        auto m = ms[rng.next_u32((uint32_t)ms.size())];
        if (m.type == 1) {
            uint32_t np[3];
            make_plane(m.x, m.yi ^ m.yj, np);
            uint32_t nw = preg[m.i].w ^ preg[m.j].w;
            if (rng.next() & 1) { preg[m.i].w = nw; memcpy(preg[m.j].p, np, 12); }
            else { memcpy(preg[m.i].p, np, 12); preg[m.j].w = nw; }
        } else {
            uint32_t B[4] = {preg[m.i].p[0], preg[m.i].p[1], preg[m.j].p[0], preg[m.j].p[1]};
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
                memcpy(preg[m.i].p, p1, 12); memcpy(preg[m.j].p, p2, 12);
            }
        }
        reduce_pureA(preg);
        if (preg.size() < best.size()) best = preg;
    }
    return best;
}

static bool reduce_lindep_modA(const Problem &prob, std::vector<Term> &terms) {
    int k = (int)terms.size();
    if (k <= 1 || k > 64) return false;
    uint64_t basis[64][8], dep[64];
    int pw[64], pb[64], rk = 0;
    for (int idx = 0; idx < k; ++idx) {
        uint64_t v[8];
        prob.bivector_bits_modA(terms[idx].p[0], terms[idx].p[1], v);
        uint64_t d = (1ULL << idx);
        for (int b = 0; b < rk; ++b)
            if ((v[pw[b]] >> pb[b]) & 1ULL) {
                for (int w = 0; w < prob.n_words_modA; ++w) v[w] ^= basis[b][w];
                d ^= dep[b];
            }
        int w_piv = -1, b_piv = -1;
        for (int w = 0; w < prob.n_words_modA; ++w)
            if (v[w]) { w_piv = w; b_piv = __builtin_ctzll(v[w]); break; }
        if (w_piv == -1) {
            int t0 = __builtin_ctzll(d);
            uint32_t w0 = terms[t0].w;
            uint64_t rest = d ^ (1ULL << t0);
            while (rest) { int t = __builtin_ctzll(rest); rest &= rest - 1; terms[t].w ^= w0; }
            terms.erase(terms.begin() + t0);
            return true;
        } else {
            for (int w = 0; w < prob.n_words_modA; ++w) basis[rk][w] = v[w];
            dep[rk] = d; pw[rk] = w_piv; pb[rk] = b_piv; rk++;
        }
    }
    return false;
}

static bool reduce_all_modA(const Problem &prob, std::vector<Term> &terms, bool check_lindep = true) {
    bool any = false, changed = true;
    while (changed) {
        changed = false;
        for (int i = (int)terms.size() - 1; i >= 0; --i) {
            terms[i] = make_term_modA(terms[i].p[0], terms[i].p[1], terms[i].w, prob.a_mask, prob.b_mask);
            if (!terms[i].w || !terms[i].p[0]) {
                terms.erase(terms.begin() + i);
                changed = true; any = true;
            }
        }
        int k = (int)terms.size();
        for (int i = 0; i < k && !changed; ++i) {
            for (int j = i + 1; j < k; ++j) {
                if (planes_equal(terms[i].p, terms[j].p)) {
                    terms[i].w ^= terms[j].w;
                    terms.erase(terms.begin() + j);
                    changed = true; any = true; break;
                }
                if (terms[i].w == terms[j].w) {
                    uint32_t yi, yj;
                    uint32_t x = planes_intersect(terms[i].p, terms[j].p, yi, yj);
                    if (x) {
                        terms[i] = make_term_modA(x, yi ^ yj, terms[i].w, prob.a_mask, prob.b_mask);
                        terms.erase(terms.begin() + j);
                        changed = true; any = true; break;
                    }
                }
            }
        }
        if (changed) continue;
        if (check_lindep && reduce_lindep_modA(prob, terms)) {
            changed = true; any = true;
        }
    }
    return any;
}

// Cross-Anchor Quad modulo A x A: when a1 and a2 are pure A, P = (a1 ^ a2) VANISHES -> INSTANT 4-TO-3 REDUCTION!!
static bool try_cross_anchor_modA(const Problem &prob, std::vector<Term> &terms, XorShift64 &rng) {
    int k = (int)terms.size();
    struct WPair { uint8_t u, v; };
    static thread_local std::vector<WPair> wpairs;
    wpairs.clear();
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j)
            if (terms[i].w == terms[j].w) wpairs.push_back({(uint8_t)i, (uint8_t)j});
    if (wpairs.size() < 2) return false;

    for (size_t p = 0; p < wpairs.size(); ++p) {
        for (size_t q = p + 1; q < wpairs.size(); ++q) {
            uint8_t u1 = wpairs[p].u, v1 = wpairs[p].v, u2 = wpairs[q].u, v2 = wpairs[q].v;
            if (terms[u1].w == terms[u2].w) continue;
            uint8_t o1s[2][2] = {{u1, v1}, {v1, u1}}, o2s[2][2] = {{u2, v2}, {v2, u2}};
            for (int o1 = 0; o1 < 2; ++o1) {
                uint8_t t1 = o1s[o1][0], i1 = o1s[o1][1];
                for (int o2 = 0; o2 < 2; ++o2) {
                    uint8_t t2 = o2s[o2][0], i2 = o2s[o2][1];
                    uint32_t a2, x1, a1, x2;
                    uint32_t b1 = planes_intersect(terms[t2].p, terms[i1].p, a2, x1);
                    if (!b1) continue;
                    uint32_t b2 = planes_intersect(terms[t1].p, terms[i2].p, a1, x2);
                    if (!b2) continue;
                    uint32_t a1o[2] = {a1, a1 ^ b2}, a2o[2] = {a2, a2 ^ b1};
                    for (int c1 = 0; c1 < 2; ++c1) for (int c2 = 0; c2 < 2; ++c2) {
                        uint32_t ca1 = a1o[c1], ca2 = a2o[c2];
                        // Check if ca1 ^ ca2 is pure A x A (i.e. both ca1 and ca2 have 0 B-part!) -> INSTANT 4-TO-3 DROP!
                        if ((ca1 & prob.b_mask) == 0 && (ca2 & prob.b_mask) == 0) {
                            uint32_t w1 = terms[t1].w, w2 = terms[t2].w;
                            terms[t1] = make_term_modA(ca1 ^ b1, ca2 ^ b2, w1 ^ w2, prob.a_mask, prob.b_mask);
                            terms[i1] = make_term_modA(x1 ^ ca2 ^ b2, b1, w1, prob.a_mask, prob.b_mask);
                            terms[i2] = make_term_modA(x2 ^ ca1 ^ b1, b2, w2, prob.a_mask, prob.b_mask);
                            terms[t2].w = 0; // P vanished mod A x A!
                            reduce_all_modA(prob, terms, true);
                            return true;
                        }
                    }
                }
            }
        }
    }
    return false;
}

static bool do_random_flip_modA(const Problem &prob, std::vector<Term> &terms, XorShift64 &rng) {
    struct Move { uint8_t type, i, j, var; uint32_t x, yi, yj; };
    static thread_local std::vector<Move> moves;
    moves.clear();
    int k = (int)terms.size();
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            uint32_t yi, yj;
            uint32_t x = planes_intersect(terms[i].p, terms[j].p, yi, yj);
            if (x) {
                moves.push_back({1, (uint8_t)i, (uint8_t)j, 0, x, yi, yj});
                moves.push_back({1, (uint8_t)i, (uint8_t)j, 1, x, yi, yj});
            }
            if (terms[i].w == terms[j].w) {
                uint8_t sp = (uint8_t)(1 + rng.next_u32(9));
                moves.push_back({2, (uint8_t)i, (uint8_t)j, sp, 0, 0, 0});
                uint8_t sp2 = (uint8_t)(1 + rng.next_u32(9));
                if (sp2 != sp) moves.push_back({2, (uint8_t)i, (uint8_t)j, sp2, 0, 0, 0});
            }
        }
    }
    if (moves.empty()) return false;
    const Move &m = moves[rng.next_u32((uint32_t)moves.size())];
    if (m.type == 1) {
        uint32_t nw = terms[m.i].w ^ terms[m.j].w;
        Term np = make_term_modA(m.x, m.yi ^ m.yj, (m.var == 0) ? terms[m.j].w : terms[m.i].w, prob.a_mask, prob.b_mask);
        if (m.var == 0) { terms[m.i].w = nw; terms[m.j] = np; }
        else { terms[m.i] = np; terms[m.j].w = nw; }
    } else {
        uint32_t B[4] = {terms[m.i].p[0], terms[m.i].p[1], terms[m.j].p[0], terms[m.j].p[1]};
        auto comb = [&](uint8_t mask) -> uint32_t {
            uint32_t r = 0;
            if (mask & 1) r ^= B[0]; if (mask & 2) r ^= B[1];
            if (mask & 4) r ^= B[2]; if (mask & 8) r ^= B[3];
            return r;
        };
        uint32_t w = terms[m.i].w;
        terms[m.i] = make_term_modA(comb(SYMP_PAIRS[m.var][0]), comb(SYMP_PAIRS[m.var][1]), w, prob.a_mask, prob.b_mask);
        terms[m.j] = make_term_modA(comb(SYMP_PAIRS[m.var][2]), comb(SYMP_PAIRS[m.var][3]), w, prob.a_mask, prob.b_mask);
    }
    return true;
}

static bool do_coupled_plus_modA(const Problem &prob, std::vector<Term> &terms, XorShift64 &rng) {
    int k = (int)terms.size();
    if (k < 3) return false;
    // Try to find (i, j, m) with w_i ^ w_j == w_m
    int off = rng.next_u32(k);
    for (int di = 0; di < std::min(k, 25); ++di) {
        int i = (off + di) % k;
        for (int j = i + 1; j < k; ++j) {
            if (terms[i].w == terms[j].w) continue;
            uint32_t d1, d2;
            if (planes_equal(terms[i].p, terms[j].p) || planes_intersect(terms[i].p, terms[j].p, d1, d2)) continue;
            uint32_t xw = terms[i].w ^ terms[j].w;
            for (int m = 0; m < k; ++m) {
                if (m == i || m == j || terms[m].w != xw) continue;
                int ri = rng.next_u32(3), rj = rng.next_u32(3);
                uint32_t ui = terms[i].p[ri], vi = terms[i].p[(ri + 1) % 3];
                uint32_t uj = terms[j].p[rj], vj = terms[j].p[(rj + 1) % 3];
                uint32_t wj = terms[j].w;
                Term t1 = make_term_modA(ui, vi, xw, prob.a_mask, prob.b_mask);
                Term t2 = make_term_modA(ui, vi ^ vj, wj, prob.a_mask, prob.b_mask);
                Term t3 = make_term_modA(ui ^ uj, vj, wj, prob.a_mask, prob.b_mask);
                if (!t1.w || !t2.w || !t3.w) continue;
                if (!planes_equal(t1.p, terms[m].p) && !planes_intersect(t1.p, terms[m].p, d1, d2)) {
                    uint32_t B[4] = {t1.p[0], t1.p[1], terms[m].p[0], terms[m].p[1]};
                    int sp = 1 + rng.next_u32(9);
                    auto comb = [&](uint8_t mask) -> uint32_t {
                        uint32_t r = 0;
                        if (mask & 1) r ^= B[0]; if (mask & 2) r ^= B[1];
                        if (mask & 4) r ^= B[2]; if (mask & 8) r ^= B[3];
                        return r;
                    };
                    t1 = make_term_modA(comb(SYMP_PAIRS[sp][0]), comb(SYMP_PAIRS[sp][1]), xw, prob.a_mask, prob.b_mask);
                    terms[m] = make_term_modA(comb(SYMP_PAIRS[sp][2]), comb(SYMP_PAIRS[sp][3]), xw, prob.a_mask, prob.b_mask);
                }
                terms[i] = t1; terms[j] = t2; terms.push_back(t3);
                return true;
            }
        }
    }
    // Fallback
    int i = rng.next_u32(k), j = rng.next_u32(k - 1);
    if (j >= i) j++;
    if (terms[i].w == terms[j].w) return false;
    uint32_t ui = terms[i].p[0], vi = terms[i].p[1], uj = terms[j].p[0], vj = terms[j].p[1];
    uint32_t wi = terms[i].w, wj = terms[j].w;
    terms[i] = make_term_modA(ui, vi, wi ^ wj, prob.a_mask, prob.b_mask);
    terms[j] = make_term_modA(ui, vi ^ vj, wj, prob.a_mask, prob.b_mask);
    terms.push_back(make_term_modA(ui ^ uj, vj, wj, prob.a_mask, prob.b_mask));
    return true;
}

static std::vector<Term> seed_gsu_modA(const Problem &prob) {
    int n = prob.n;
    std::vector<Term> terms;
    auto a_bit = [&](int i, int j) { return 1u << (i * n + j); };
    auto b_bit = [&](int i, int j) { return 1u << (n * n + i * n + j); };
    auto c_bit = [&](int i, int j) { return 1u << (i * n + j); };
    for (int c = 0; c < n; ++c) {
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                terms.push_back(make_term_modA(a_bit(i, j) | b_bit(i, c), a_bit(j, i) | b_bit(j, c), c_bit(i, c) | c_bit(j, c), prob.a_mask, prob.b_mask));
        for (int i = 0; i < n; ++i) {
            uint32_t u = a_bit(i, i);
            for (int j = 0; j < n; ++j) if (j != i) u ^= a_bit(j, i) ^ b_bit(j, c);
            terms.push_back(make_term_modA(u, b_bit(i, c), c_bit(i, c), prob.a_mask, prob.b_mask));
        }
    }
    return terms;
}

static std::vector<Term> seed_winograd_modA(const Problem &prob) {
    int n = prob.n;
    std::vector<Term> terms;
    auto a_bit = [&](int i, int j) { return 1u << (i * n + j); };
    auto b_bit = [&](int i, int j) { return 1u << (n * n + i * n + j); };
    auto c_bit = [&](int i, int j) { return 1u << (i * n + j); };
    int pairs = n / 2;
    for (int j = 0; j < n; ++j) {
        uint32_t w = 0; for (int i = 0; i < n; ++i) w |= c_bit(i, j);
        for (int p = 0; p < pairs; ++p)
            terms.push_back(make_term_modA(b_bit(2*p, j), b_bit(2*p+1, j), w, prob.a_mask, prob.b_mask));
    }
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            for (int p = 0; p < pairs; ++p)
                terms.push_back(make_term_modA(a_bit(i, 2*p) | b_bit(2*p+1, j), a_bit(i, 2*p+1) | b_bit(2*p, j), c_bit(i, j), prob.a_mask, prob.b_mask));
            if (n % 2 == 1)
                terms.push_back(make_term_modA(a_bit(i, n-1), b_bit(n-1, j), c_bit(i, j), prob.a_mask, prob.b_mask));
        }
    return terms;
}

static std::vector<Term> seed_schoolbook_modA(const Problem &prob) {
    int n = prob.n;
    std::vector<Term> terms;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            for (int k = 0; k < n; ++k)
                terms.push_back(make_term_modA(1u << (i * n + k), 1u << (n * n + k * n + j), 1u << (i * n + j), prob.a_mask, prob.b_mask));
    return terms;
}

static std::vector<Term> seed_block_strassen_sym42(const Problem &prob) {
    static const std::vector<std::vector<int>> L = {{0,3},{2,3},{0},{3},{0,1},{0,2},{1,3}};
    static const std::vector<std::vector<int>> R = {{0,3},{0},{1,3},{0,2},{3},{0,1},{2,3}};
    static const std::vector<std::vector<int>> C = {{0,3,4,6},{2,4},{1,3},{0,1,2,5}};
    auto idx4 = [](int blk, int inn) { return ((blk / 2) * 2 + (inn / 2)) * 4 + ((blk % 2) * 2 + (inn % 2)); };
    // Inner 2x2 GSU mod A has 6 gates!
    Problem p2(2);
    auto inner = seed_gsu_modA(p2);
    std::vector<Term> terms;
    for (int to = 0; to < 7; ++to) {
        for (const auto &it : inner) {
            uint32_t u = 0, v = 0, w = 0;
            for (int bi = 0; bi < 4; ++bi) {
                if ((it.p[0] >> bi) & 1u) for (int bo : L[to]) u ^= (1u << idx4(bo, bi));
                if ((it.p[0] >> (4 + bi)) & 1u) for (int bo : R[to]) u ^= (1u << (16 + idx4(bo, bi)));
                if ((it.p[1] >> bi) & 1u) for (int bo : L[to]) v ^= (1u << idx4(bo, bi));
                if ((it.p[1] >> (4 + bi)) & 1u) for (int bo : R[to]) v ^= (1u << (16 + idx4(bo, bi)));
                if ((it.w >> bi) & 1u)
                    for (int co = 0; co < 4; ++co)
                        if (std::find(C[co].begin(), C[co].end(), to) != C[co].end())
                            w ^= (1u << idx4(co, bi));
            }
            terms.push_back(make_term_modA(u, v, w, prob.a_mask, prob.b_mask));
        }
    }
    return terms;
}

static void save_json(const std::string &path, int n, const std::vector<Term> &terms) {
    std::ofstream ofs(path);
    ofs << "{\n  \"n\": " << n << ",\n  \"num_gates\": " << terms.size() << ",\n  \"gates\": [\n";
    for (size_t i = 0; i < terms.size(); ++i) {
        ofs << "    {\"u\": " << terms[i].p[0] << ", \"v\": " << terms[i].p[1] << ", \"w\": " << terms[i].w << "}";
        if (i + 1 < terms.size()) ofs << ",";
        ofs << "\n";
    }
    ofs << "  ]\n}\n";
}

int main(int argc, char **argv) {
    int n = 3, seconds = 90, threads = 8;
    std::string out_path = "";
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--n" && i + 1 < argc) n = std::atoi(argv[++i]);
        else if (arg == "--seconds" && i + 1 < argc) seconds = std::atoi(argv[++i]);
        else if (arg == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
    }

    Problem prob(n);
    auto gsu = seed_gsu_modA(prob);
    auto wino = seed_winograd_modA(prob);
    auto sb = seed_schoolbook_modA(prob);
    std::vector<Term> s42;
    if (n == 4) s42 = seed_block_strassen_sym42(prob);

    if (!prob.verify_modA(gsu) || !prob.verify_modA(wino) || !prob.verify_modA(sb)) {
        std::cerr << "Seed verify_modA FAILED!\n"; return 1;
    }
    if (n == 4 && !prob.verify_modA(s42)) { std::cerr << "s42 verify_modA FAILED!\n"; return 1; }

    int init_full = (n == 3) ? 21 : (n == 4 ? 46 : 7);
    std::atomic<int> best_m{(int)gsu.size()};
    std::atomic<int> best_total{init_full};
    std::atomic<uint64_t> steps{0};
    std::atomic<bool> stop{false};
    std::mutex mtx;
    std::vector<std::vector<Term>> m_pool;
    m_pool.push_back(gsu);
    m_pool.push_back(wino);
    if (n == 4) m_pool.push_back(s42);

    auto t0 = std::chrono::steady_clock::now();
    std::cout << "Starting MOD-(A x A) Alternating Flip Graph: n=" << n
              << " init_m=" << gsu.size() << " init_full=" << init_full
              << " threads=" << threads << " time=" << seconds << "s\n" << std::flush;

    auto worker = [&](int tid) {
        XorShift64 rng(0xcafebabe01234567ULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL) ^
                       (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
        while (!stop.load(std::memory_order_relaxed)) {
            std::vector<Term> cur;
            int pick = (tid + (int)rng.next_u32(4)) % 4;
            if (pick == 0) {
                std::lock_guard<std::mutex> lk(mtx);
                cur = m_pool[rng.next_u32((uint32_t)m_pool.size())];
                int climb = 1 + (int)rng.next_u32(2);
                for (int c = 0; c < climb; ++c) {
                    do_coupled_plus_modA(prob, cur, rng);
                    for (int f = 0; f < 5; ++f) do_random_flip_modA(prob, cur, rng);
                }
            } else if (pick == 1) cur = wino;
            else if (pick == 2 && n == 4) cur = s42;
            else cur = sb;

            int local_m = (int)cur.size();
            int no_imp = 0;
            for (int s = 0; s < 30000 && !stop.load(std::memory_order_relaxed); ++s) {
                steps.fetch_add(1, std::memory_order_relaxed);
                if ((s & 15) == 0) try_cross_anchor_modA(prob, cur, rng);
                bool ok = do_random_flip_modA(prob, cur, rng);
                reduce_all_modA(prob, cur, (s & 15) == 0);
                int cm = (int)cur.size();
                if (cm < local_m) {
                    local_m = cm; no_imp = 0;
                    if (cm <= best_m.load(std::memory_order_relaxed)) {
                        if (!prob.verify_modA(cur)) { std::cerr << "BUG modA!\n"; std::exit(2); }
                        auto preg = compress_A_pregates(prob, cur, rng);
                        int tot = cm + (int)preg.size();
                        std::lock_guard<std::mutex> lk(mtx);
                        if (cm < best_m.load()) {
                            best_m.store(cm);
                            m_pool.clear(); m_pool.push_back(cur);
                            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                            std::cout << "!!! [NEW MOD-A BEST! t=" << el << "s tid=" << tid << "] n=" << n
                                      << " m=" << cm << " (+ " << preg.size() << " pregates = " << tot << ") !!!\n" << std::flush;
                        } else if (m_pool.size() < 60) {
                            m_pool.push_back(cur);
                        }
                        if (tot < best_total.load()) {
                            std::vector<Term> full = cur;
                            full.insert(full.end(), preg.begin(), preg.end());
                            if (prob.verify_full(full)) {
                                best_total.store(tot);
                                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                std::cout << "****** [JACKPOT FULL CIRCUIT! t=" << el << "s tid=" << tid
                                          << "] n=" << n << " TOTAL k=" << tot
                                          << " (m=" << cm << " + p=" << preg.size() << ") VERIFIED! ******\n" << std::flush;
                                if (!out_path.empty()) save_json(out_path, n, full);
                            }
                        }
                    }
                } else no_imp++;
                if (!ok || (no_imp > 400 && cm <= best_m.load(std::memory_order_relaxed) + 2)) {
                    do_coupled_plus_modA(prob, cur, rng);
                    no_imp = 0;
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
        if (((int)el) % 15 == 0 && (int)el > 0) {
            std::cout << "[modA t=" << (int)el << "s] n=" << n << " best_m=" << best_m.load()
                      << " best_full=" << best_total.load() << " steps=" << steps.load() << "\n" << std::flush;
        }
    }
    for (auto &th : pool) th.join();
    std::cout << "DONE modA n=" << n << ": best_m=" << best_m.load() << " best_full=" << best_total.load() << "\n";
    return 0;
}
