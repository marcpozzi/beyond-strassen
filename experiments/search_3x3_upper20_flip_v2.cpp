// v2 Ultra-fast multithreaded Alternating-Bivector Flip Graph engine over F_2
// Fixes v1 snap-back & cap bugs, adds:
//  - Elite pool of distinct circuits at best_k (prioritizing non-isolated vertices!)
//  - Cross-Anchor Quad 4-to-4 move (and immediate 4-to-3 reduction when pregate exists!)
//  - Controlled walk-level exploration (climb +r plus-transitions, burn-in walk, then reduce!)
//  - Dedicated Bilinear->Alternating bridge (finds rank-23 / rank-47 bilinear seeds, then unlocks Alt moves!)
//  - Per-strategy telemetry
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread experiments/search_3x3_upper20_flip_v2.cpp -o /tmp/flip_search_v2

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
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

struct XorShift64 {
    uint64_t s;
    explicit XorShift64(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    inline uint64_t next() {
        uint64_t x = s;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        return s = x;
    }
    inline uint32_t next_u32(uint32_t bound) {
        return (uint32_t)(next() % bound);
    }
};

static constexpr uint8_t SYMP_PAIRS[10][4] = {
    {1, 2, 4, 8},
    {1, 6, 4, 9},
    {1, 10, 5, 8},
    {1, 14, 5, 9},
    {2, 5, 4, 10},
    {2, 9, 6, 8},
    {2, 13, 6, 10},
    {3, 5, 4, 11},
    {3, 9, 7, 8},
    {3, 13, 7, 11},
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

static inline Term make_term(uint32_t u, uint32_t v, uint32_t w) {
    Term t;
    if (w == 0 || !make_plane(u, v, t.p)) {
        t.p[0] = t.p[1] = t.p[2] = 0;
        t.w = 0;
    } else {
        t.w = w;
    }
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

static uint64_t hash_scheme(const std::vector<Term> &terms) {
    // Order-independent hash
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

static std::pair<int, int> count_flips(const std::vector<Term> &terms) {
    int k = (int)terms.size(), t1 = 0, t2 = 0;
    uint32_t d1, d2;
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            if (planes_intersect(terms[i].p, terms[j].p, d1, d2)) t1++;
            if (terms[i].w == terms[j].w) t2++;
        }
    }
    return {t1, t2};
}

struct Problem {
    int n;
    int n_vars;
    int n_out;
    int n_pairs;
    int n_words;
    std::vector<std::array<uint32_t, 32>> target_rows;

    explicit Problem(int n_) : n(n_), n_vars(2 * n_ * n_), n_out(n_ * n_) {
        n_pairs = n_vars * (n_vars - 1) / 2;
        n_words = (n_pairs + 63) / 64;
        target_rows.assign(n_out, {});
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                int s = i * n + j;
                for (int k = 0; k < n; ++k) {
                    int a_idx = i * n + k;
                    int b_idx = n * n + k * n + j;
                    target_rows[s][a_idx] ^= (1u << b_idx);
                    target_rows[s][b_idx] ^= (1u << a_idx);
                }
            }
        }
    }

    bool verify(const std::vector<Term> &terms) const {
        std::vector<std::array<uint32_t, 32>> acc(n_out);
        for (int s = 0; s < n_out; ++s) acc[s].fill(0);
        for (const auto &t : terms) {
            uint32_t u = t.p[0], v = t.p[1];
            if (u == 0 || v == 0 || u == v || t.w == 0) return false;
            if ((t.p[0] ^ t.p[1]) != t.p[2]) return false;
            uint32_t rows[32];
            for (int r = 0; r < n_vars; ++r) {
                uint32_t row = 0;
                if ((u >> r) & 1u) row ^= v;
                if ((v >> r) & 1u) row ^= u;
                rows[r] = row;
            }
            for (int s = 0; s < n_out; ++s) {
                if ((t.w >> s) & 1u) {
                    for (int r = 0; r < n_vars; ++r) acc[s][r] ^= rows[r];
                }
            }
        }
        for (int s = 0; s < n_out; ++s)
            for (int r = 0; r < n_vars; ++r)
                if (acc[s][r] != target_rows[s][r]) return false;
        return true;
    }

    inline void bivector_bits(uint32_t u, uint32_t v, uint64_t out[8]) const {
        for (int w = 0; w < n_words; ++w) out[w] = 0;
        int bit = 0;
        for (int i = 0; i < n_vars; ++i) {
            uint32_t row = 0;
            if ((u >> i) & 1u) row ^= v;
            if ((v >> i) & 1u) row ^= u;
            row >>= (i + 1);
            int cnt = n_vars - 1 - i;
            int word = bit >> 6;
            int shift = bit & 63;
            out[word] |= ((uint64_t)row << shift);
            if (shift + cnt > 64) out[word + 1] |= ((uint64_t)row >> (64 - shift));
            bit += cnt;
        }
    }
};

static void decompose_alt_matrix(uint32_t rows[32], int n_vars, std::vector<std::pair<uint32_t, uint32_t>> &out) {
    out.clear();
    for (int i = 0; i < n_vars; ++i) {
        if (rows[i] == 0) continue;
        int j = __builtin_ctz(rows[i]);
        uint32_t a = rows[i];
        uint32_t b = rows[j];
        out.push_back({a, b});
        uint32_t mask = a | b;
        while (mask) {
            int r = __builtin_ctz(mask);
            mask &= mask - 1;
            if ((a >> r) & 1u) rows[r] ^= b;
            if ((b >> r) & 1u) rows[r] ^= a;
        }
    }
}

static bool reduce_linear_dependence(const Problem &prob, std::vector<Term> &terms) {
    int k = (int)terms.size();
    if (k <= 1 || k > 64) return false;
    uint64_t basis[64][8];
    uint64_t dep[64];
    int pivot_word[64];
    int pivot_bit[64];
    int rank = 0;

    for (int idx = 0; idx < k; ++idx) {
        uint64_t v[8];
        prob.bivector_bits(terms[idx].p[0], terms[idx].p[1], v);
        uint64_t d = (1ULL << idx);
        for (int b = 0; b < rank; ++b) {
            if ((v[pivot_word[b]] >> pivot_bit[b]) & 1ULL) {
                for (int w = 0; w < prob.n_words; ++w) v[w] ^= basis[b][w];
                d ^= dep[b];
            }
        }
        int pw = -1, pb = -1;
        for (int w = 0; w < prob.n_words; ++w) {
            if (v[w]) { pw = w; pb = __builtin_ctzll(v[w]); break; }
        }
        if (pw == -1) {
            int t0 = __builtin_ctzll(d);
            uint32_t w0 = terms[t0].w;
            uint64_t rest = d ^ (1ULL << t0);
            while (rest) {
                int t = __builtin_ctzll(rest);
                rest &= rest - 1;
                terms[t].w ^= w0;
            }
            terms.erase(terms.begin() + t0);
            return true;
        } else {
            for (int w = 0; w < prob.n_words; ++w) basis[rank][w] = v[w];
            dep[rank] = d;
            pivot_word[rank] = pw;
            pivot_bit[rank] = pb;
            rank++;
        }
    }
    return false;
}

static bool reduce_all(const Problem &prob, std::vector<Term> &terms, bool check_lindep = true) {
    bool any_reduced = false;
    bool changed = true;
    while (changed) {
        changed = false;
        for (int i = (int)terms.size() - 1; i >= 0; --i) {
            if (terms[i].w == 0 || terms[i].p[0] == 0) {
                terms.erase(terms.begin() + i);
                changed = true; any_reduced = true;
            }
        }
        int k = (int)terms.size();
        for (int i = 0; i < k && !changed; ++i) {
            for (int j = i + 1; j < k; ++j) {
                if (planes_equal(terms[i].p, terms[j].p)) {
                    terms[i].w ^= terms[j].w;
                    terms.erase(terms.begin() + j);
                    changed = true; any_reduced = true;
                    break;
                }
                if (terms[i].w == terms[j].w) {
                    uint32_t yi, yj;
                    uint32_t x = planes_intersect(terms[i].p, terms[j].p, yi, yj);
                    if (x) {
                        terms[i] = make_term(x, yi ^ yj, terms[i].w);
                        terms.erase(terms.begin() + j);
                        changed = true; any_reduced = true;
                        break;
                    }
                }
            }
        }
        if (changed) continue;

        k = (int)terms.size();
        uint8_t visited[64] = {};
        for (int i = 0; i < k && !changed; ++i) {
            if (visited[i]) continue;
            int grp[64], gcnt = 0;
            grp[gcnt++] = i;
            visited[i] = 1;
            for (int j = i + 1; j < k; ++j) {
                if (!visited[j] && terms[j].w == terms[i].w) {
                    grp[gcnt++] = j;
                    visited[j] = 1;
                }
            }
            if (gcnt >= 3) {
                uint32_t rows[32] = {};
                for (int g = 0; g < gcnt; ++g) {
                    uint32_t u = terms[grp[g]].p[0], v = terms[grp[g]].p[1];
                    for (int r = 0; r < prob.n_vars; ++r) {
                        if ((u >> r) & 1u) rows[r] ^= v;
                        if ((v >> r) & 1u) rows[r] ^= u;
                    }
                }
                std::vector<std::pair<uint32_t, uint32_t>> decomp;
                decompose_alt_matrix(rows, prob.n_vars, decomp);
                if ((int)decomp.size() < gcnt) {
                    uint32_t wval = terms[i].w;
                    for (int g = gcnt - 1; g >= 0; --g) terms.erase(terms.begin() + grp[g]);
                    for (auto &uv : decomp) terms.push_back(make_term(uv.first, uv.second, wval));
                    changed = true; any_reduced = true;
                }
            }
        }
        if (changed) continue;

        if (check_lindep && reduce_linear_dependence(prob, terms)) {
            changed = true; any_reduced = true;
        }
    }
    return any_reduced;
}

// Cross-Anchor Quad 4-to-4 move (or 4-to-3 reduction if pregate plane already exists!):
// Finds 4 distinct indices (t1, t2, a1_idx, a2_idx) with:
//   w(t1) == w(a1_idx) = w1,  w(t2) == w(a2_idx) = w2,  w1 != w2,
//   b1 in P(t2) ∩ P(a1_idx),  b2 in P(t1) ∩ P(a2_idx),
//   where t1 = (a1 ^ b2) (x) w1, t2 = (a2 ^ b1) (x) w2, a1_idx = (x1 ^ b1) (x) w1, a2_idx = (x2 ^ b2) (x) w2.
// Replaces those 4 terms with:
//   G  = ((a1^b1) ^ (a2^b2)) (x) (w1^w2)
//   A1'= ((x1^a2^b2) ^ b1) (x) w1
//   A2'= ((x2^a1^b1) ^ b2) (x) w2
//   P  = (a1 ^ a2) (x) (w1^w2)
// Note: if only_reducing=true, only executes if P matches an existing plane (immediate rank drop!)
static bool try_cross_anchor_quad(const Problem &prob, std::vector<Term> &terms, XorShift64 &rng, bool only_reducing) {
    int k = (int)terms.size();
    struct Quad {
        uint8_t t1, t2, i1, i2;
        uint32_t a1, a2, b1, b2, x1, x2;
        bool reduces;
    };
    static thread_local std::vector<Quad> quads;
    quads.clear();

    // Find all equal-w pairs (u, v) first!
    struct WPair { uint8_t u, v; };
    static thread_local std::vector<WPair> wpairs;
    wpairs.clear();
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j)
            if (terms[i].w == terms[j].w) wpairs.push_back({(uint8_t)i, (uint8_t)j});
    if (wpairs.size() < 2) return false;

    for (size_t p = 0; p < wpairs.size(); ++p) {
        for (size_t q = p + 1; q < wpairs.size(); ++q) {
            uint8_t u1 = wpairs[p].u, v1 = wpairs[p].v;
            uint8_t u2 = wpairs[q].u, v2 = wpairs[q].v;
            if (terms[u1].w == terms[u2].w) continue;
            // Try the 4 assignments of (t1, i1) in {(u1,v1),(v1,u1)} and (t2, i2) in {(u2,v2),(v2,u2)}
            uint8_t opts1[2][2] = {{u1, v1}, {v1, u1}};
            uint8_t opts2[2][2] = {{u2, v2}, {v2, u2}};
            for (int o1 = 0; o1 < 2; ++o1) {
                uint8_t t1 = opts1[o1][0], i1 = opts1[o1][1];
                for (int o2 = 0; o2 < 2; ++o2) {
                    uint8_t t2 = opts2[o2][0], i2 = opts2[o2][1];
                    uint32_t a2, x1, a1, x2;
                    uint32_t b1 = planes_intersect(terms[t2].p, terms[i1].p, a2, x1);
                    if (!b1) continue;
                    uint32_t b2 = planes_intersect(terms[t1].p, terms[i2].p, a1, x2);
                    if (!b2) continue;
                    // For a1, we actually have 2 choices in P(t1)\{b2}: a1 or a1^b2!
                    // And for a2, 2 choices in P(t2)\{b1}: a2 or a2^b1!
                    uint32_t a1_opts[2] = {a1, a1 ^ b2};
                    uint32_t a2_opts[2] = {a2, a2 ^ b1};
                    for (int c1 = 0; c1 < 2; ++c1) {
                        for (int c2 = 0; c2 < 2; ++c2) {
                            uint32_t ca1 = a1_opts[c1], ca2 = a2_opts[c2];
                            uint32_t pp[3];
                            if (!make_plane(ca1, ca2, pp)) continue;
                            bool red = false;
                            for (int m = 0; m < k; ++m) {
                                if (m == t1 || m == t2 || m == i1 || m == i2) continue;
                                if (planes_equal(pp, terms[m].p)) { red = true; break; }
                            }
                            if (red) {
                                // Execute immediately!
                                uint32_t w1 = terms[t1].w, w2 = terms[t2].w;
                                terms[t1] = make_term(ca1 ^ b1, ca2 ^ b2, w1 ^ w2);
                                terms[i1] = make_term(x1 ^ ca2 ^ b2, b1, w1);
                                terms[i2] = make_term(x2 ^ ca1 ^ b1, b2, w2);
                                terms[t2] = make_term(ca1, ca2, w1 ^ w2);
                                reduce_all(prob, terms, true);
                                return true;
                            }
                            if (!only_reducing && quads.size() < 256) {
                                quads.push_back({t1, t2, i1, i2, ca1, ca2, b1, b2, x1, x2, false});
                            }
                        }
                    }
                }
            }
        }
    }
    if (only_reducing || quads.empty()) return false;
    const Quad &Q = quads[rng.next_u32((uint32_t)quads.size())];
    uint32_t w1 = terms[Q.t1].w, w2 = terms[Q.t2].w;
    terms[Q.t1] = make_term(Q.a1 ^ Q.b1, Q.a2 ^ Q.b2, w1 ^ w2);
    terms[Q.i1] = make_term(Q.x1 ^ Q.a2 ^ Q.b2, Q.b1, w1);
    terms[Q.i2] = make_term(Q.x2 ^ Q.a1 ^ Q.b1, Q.b2, w2);
    terms[Q.t2] = make_term(Q.a1, Q.a2, w1 ^ w2);
    reduce_all(prob, terms, false);
    return true;
}

// 1-step lookahead reduction: checks Type-I, Type-II, and Cross-Anchor Quad reductions!
static bool try_lookahead_reduce(const Problem &prob, std::vector<Term> &terms, XorShift64 &rng, bool bilinear_only = false) {
    int k = (int)terms.size();
    uint32_t a_mask = (1u << (prob.n * prob.n)) - 1u;
    uint32_t b_mask = a_mask << (prob.n * prob.n);

    // Check Type-I flips
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            uint32_t yi, yj;
            uint32_t x = planes_intersect(terms[i].p, terms[j].p, yi, yj);
            if (!x) continue;
            if (bilinear_only) {
                bool xA = (x & b_mask) == 0, xB = (x & a_mask) == 0;
                if (!xA && !xB) continue;
                uint32_t ri = 0, rj = 0;
                for (int t = 0; t < 3; ++t) {
                    uint32_t v = terms[i].p[t];
                    if (v != x && ((xA && (v & a_mask) == 0) || (xB && (v & b_mask) == 0))) ri = v;
                    uint32_t v2 = terms[j].p[t];
                    if (v2 != x && ((xA && (v2 & a_mask) == 0) || (xB && (v2 & b_mask) == 0))) rj = v2;
                }
                if (!ri || !rj) continue;
                yi = ri; yj = rj;
            }
            uint32_t np[3];
            if (!make_plane(x, yi ^ yj, np)) continue;
            uint32_t nw = terms[i].w ^ terms[j].w;
            for (int choice = 0; choice < 2; ++choice) {
                const uint32_t *pa = (choice == 0) ? terms[i].p : np;
                uint32_t wa = (choice == 0) ? nw : terms[i].w;
                const uint32_t *pb = (choice == 0) ? np : terms[j].p;
                uint32_t wb = (choice == 0) ? terms[j].w : nw;
                bool hit = false;
                for (int m = 0; m < k; ++m) {
                    if (m == i || m == j) continue;
                    if (planes_equal(np, terms[m].p)) { hit = true; break; }
                    uint32_t d1, d2;
                    if (terms[m].w == wa && planes_intersect(pa, terms[m].p, d1, d2)) { hit = true; break; }
                    if (terms[m].w == wb && planes_intersect(pb, terms[m].p, d1, d2)) { hit = true; break; }
                }
                if (hit) {
                    Term ta, tb;
                    memcpy(ta.p, pa, 12); ta.w = wa;
                    memcpy(tb.p, pb, 12); tb.w = wb;
                    terms[i] = ta; terms[j] = tb;
                    reduce_all(prob, terms, !bilinear_only);
                    return true;
                }
            }
        }
    }
    if (!bilinear_only) {
        // Check Type-II symplectic flips
        for (int i = 0; i < k; ++i) {
            for (int j = i + 1; j < k; ++j) {
                if (terms[i].w != terms[j].w) continue;
                uint32_t B[4] = {terms[i].p[0], terms[i].p[1], terms[j].p[0], terms[j].p[1]};
                auto comb = [&](uint8_t mask) -> uint32_t {
                    uint32_t r = 0;
                    if (mask & 1) r ^= B[0];
                    if (mask & 2) r ^= B[1];
                    if (mask & 4) r ^= B[2];
                    if (mask & 8) r ^= B[3];
                    return r;
                };
                for (int sp = 1; sp < 10; ++sp) {
                    uint32_t p1[3], p2[3];
                    if (!make_plane(comb(SYMP_PAIRS[sp][0]), comb(SYMP_PAIRS[sp][1]), p1)) continue;
                    if (!make_plane(comb(SYMP_PAIRS[sp][2]), comb(SYMP_PAIRS[sp][3]), p2)) continue;
                    bool hit = false;
                    for (int m = 0; m < k; ++m) {
                        if (m == i || m == j) continue;
                        if (planes_equal(p1, terms[m].p) || planes_equal(p2, terms[m].p)) { hit = true; break; }
                        uint32_t d1, d2;
                        if (terms[m].w == terms[i].w) {
                            if (planes_intersect(p1, terms[m].p, d1, d2) || planes_intersect(p2, terms[m].p, d1, d2)) {
                                hit = true; break;
                            }
                        }
                    }
                    if (hit) {
                        memcpy(terms[i].p, p1, 12);
                        memcpy(terms[j].p, p2, 12);
                        reduce_all(prob, terms, true);
                        return true;
                    }
                }
            }
        }
        // Also check Cross-Anchor Quad 4-to-3 reduction!
        if (try_cross_anchor_quad(prob, terms, rng, true)) return true;
    } else {
        // Bilinear same-w lookahead
        for (int i = 0; i < k; ++i) {
            for (int j = i + 1; j < k; ++j) {
                if (terms[i].w != terms[j].w) continue;
                uint32_t a1 = 0, b1 = 0, a2 = 0, b2 = 0;
                for (int t = 0; t < 3; ++t) {
                    if ((terms[i].p[t] & b_mask) == 0) a1 = terms[i].p[t];
                    else if ((terms[i].p[t] & a_mask) == 0) b1 = terms[i].p[t];
                    if ((terms[j].p[t] & b_mask) == 0) a2 = terms[j].p[t];
                    else if ((terms[j].p[t] & a_mask) == 0) b2 = terms[j].p[t];
                }
                if (!a1 || !b1 || !a2 || !b2) continue;
                uint32_t cands[2][4] = {{a1 ^ a2, b1, a2, b1 ^ b2}, {a1, b1 ^ b2, a1 ^ a2, b2}};
                for (int c = 0; c < 2; ++c) {
                    uint32_t p1[3], p2[3];
                    if (!make_plane(cands[c][0], cands[c][1], p1)) continue;
                    if (!make_plane(cands[c][2], cands[c][3], p2)) continue;
                    bool hit = false;
                    for (int m = 0; m < k; ++m) {
                        if (m == i || m == j) continue;
                        if (planes_equal(p1, terms[m].p) || planes_equal(p2, terms[m].p)) { hit = true; break; }
                        uint32_t d1, d2;
                        if (terms[m].w == terms[i].w &&
                            (planes_intersect(p1, terms[m].p, d1, d2) || planes_intersect(p2, terms[m].p, d1, d2))) {
                            hit = true; break;
                        }
                    }
                    if (hit) {
                        memcpy(terms[i].p, p1, 12);
                        memcpy(terms[j].p, p2, 12);
                        reduce_all(prob, terms, false);
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

static bool do_random_flip(const Problem &prob, std::vector<Term> &terms, XorShift64 &rng, bool bilinear_only) {
    struct Move {
        uint8_t type;
        uint8_t i, j;
        uint8_t variant;
        uint32_t x, yi, yj;
    };
    static thread_local std::vector<Move> moves;
    moves.clear();
    int k = (int)terms.size();
    uint32_t a_mask = (1u << (prob.n * prob.n)) - 1u;
    uint32_t b_mask = a_mask << (prob.n * prob.n);

    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            uint32_t yi, yj;
            uint32_t x = planes_intersect(terms[i].p, terms[j].p, yi, yj);
            if (x) {
                if (bilinear_only) {
                    bool xA = (x & b_mask) == 0, xB = (x & a_mask) == 0;
                    if (!xA && !xB) continue;
                    uint32_t ri = 0, rj = 0;
                    for (int t = 0; t < 3; ++t) {
                        uint32_t v = terms[i].p[t];
                        if (v != x && ((xA && (v & a_mask) == 0) || (xB && (v & b_mask) == 0))) ri = v;
                        uint32_t v2 = terms[j].p[t];
                        if (v2 != x && ((xA && (v2 & a_mask) == 0) || (xB && (v2 & b_mask) == 0))) rj = v2;
                    }
                    if (ri && rj) {
                        moves.push_back({1, (uint8_t)i, (uint8_t)j, 0, x, ri, rj});
                        moves.push_back({1, (uint8_t)i, (uint8_t)j, 1, x, ri, rj});
                    }
                } else {
                    moves.push_back({1, (uint8_t)i, (uint8_t)j, 0, x, yi, yj});
                    moves.push_back({1, (uint8_t)i, (uint8_t)j, 1, x, yi, yj});
                }
            }
            if (terms[i].w == terms[j].w) {
                if (!bilinear_only) {
                    uint8_t sp = (uint8_t)(1 + rng.next_u32(9));
                    moves.push_back({2, (uint8_t)i, (uint8_t)j, sp, 0, 0, 0});
                    uint8_t sp2 = (uint8_t)(1 + rng.next_u32(9));
                    if (sp2 != sp) moves.push_back({2, (uint8_t)i, (uint8_t)j, sp2, 0, 0, 0});
                } else {
                    uint32_t a1 = 0, b1 = 0, a2 = 0, b2 = 0;
                    for (int t = 0; t < 3; ++t) {
                        if ((terms[i].p[t] & b_mask) == 0) a1 = terms[i].p[t];
                        else if ((terms[i].p[t] & a_mask) == 0) b1 = terms[i].p[t];
                        if ((terms[j].p[t] & b_mask) == 0) a2 = terms[j].p[t];
                        else if ((terms[j].p[t] & a_mask) == 0) b2 = terms[j].p[t];
                    }
                    if (a1 && b1 && a2 && b2 && a1 != a2 && b1 != b2) {
                        moves.push_back({3, (uint8_t)i, (uint8_t)j, 0, a1, b1, a2});
                        moves.push_back({3, (uint8_t)i, (uint8_t)j, 1, a1, b1, a2});
                    }
                }
            }
        }
    }
    if (moves.empty()) return false;
    const Move &m = moves[rng.next_u32((uint32_t)moves.size())];
    if (m.type == 1) {
        uint32_t np[3];
        make_plane(m.x, m.yi ^ m.yj, np);
        uint32_t nw = terms[m.i].w ^ terms[m.j].w;
        if (m.variant == 0) {
            terms[m.i].w = nw;
            memcpy(terms[m.j].p, np, 12);
        } else {
            memcpy(terms[m.i].p, np, 12);
            terms[m.j].w = nw;
        }
    } else if (m.type == 2) {
        uint32_t B[4] = {terms[m.i].p[0], terms[m.i].p[1], terms[m.j].p[0], terms[m.j].p[1]};
        auto comb = [&](uint8_t mask) -> uint32_t {
            uint32_t r = 0;
            if (mask & 1) r ^= B[0];
            if (mask & 2) r ^= B[1];
            if (mask & 4) r ^= B[2];
            if (mask & 8) r ^= B[3];
            return r;
        };
        uint32_t p1[3], p2[3];
        if (make_plane(comb(SYMP_PAIRS[m.variant][0]), comb(SYMP_PAIRS[m.variant][1]), p1) &&
            make_plane(comb(SYMP_PAIRS[m.variant][2]), comb(SYMP_PAIRS[m.variant][3]), p2)) {
            memcpy(terms[m.i].p, p1, 12);
            memcpy(terms[m.j].p, p2, 12);
        }
    } else if (m.type == 3) {
        uint32_t a1 = m.x, b1 = m.yi, a2 = m.yj, b2 = 0;
        for (int t = 0; t < 3; ++t)
            if ((terms[m.j].p[t] & a_mask) == 0) b2 = terms[m.j].p[t];
        if (m.variant == 0) {
            terms[m.i] = make_term(a1 ^ a2, b1, terms[m.i].w);
            terms[m.j] = make_term(a2, b1 ^ b2, terms[m.j].w);
        } else {
            terms[m.i] = make_term(a1, b1 ^ b2, terms[m.i].w);
            terms[m.j] = make_term(a1 ^ a2, b2, terms[m.j].w);
        }
    }
    return true;
}

static bool do_plus_transition(const Problem &prob, std::vector<Term> &terms, XorShift64 &rng, bool bilinear_only) {
    int k = (int)terms.size();
    if (k < 2) return false;
    uint32_t a_mask = (1u << (prob.n * prob.n)) - 1u;
    uint32_t b_mask = a_mask << (prob.n * prob.n);

    if (bilinear_only) {
        for (int tries = 0; tries < 40; ++tries) {
            int i = rng.next_u32(k);
            int j = rng.next_u32(k - 1);
            if (j >= i) j++;
            if (terms[i].w == terms[j].w) continue;
            uint32_t a1 = 0, b1 = 0, a2 = 0, b2 = 0;
            for (int t = 0; t < 3; ++t) {
                if ((terms[i].p[t] & b_mask) == 0) a1 = terms[i].p[t];
                else if ((terms[i].p[t] & a_mask) == 0) b1 = terms[i].p[t];
                if ((terms[j].p[t] & b_mask) == 0) a2 = terms[j].p[t];
                else if ((terms[j].p[t] & a_mask) == 0) b2 = terms[j].p[t];
            }
            if (!a1 || !b1 || !a2 || !b2 || a1 == a2 || b1 == b2) continue;
            uint32_t w1 = terms[i].w, w2 = terms[j].w;
            terms[i] = make_term(a1, b1, w1 ^ w2);
            terms[j] = make_term(a1, b1 ^ b2, w2);
            terms.push_back(make_term(a1 ^ a2, b2, w2));
            return true;
        }
        return false;
    }

    int mode = rng.next_u32(3);
    if (mode == 0) {
        for (int tries = 0; tries < 25; ++tries) {
            int i = rng.next_u32(k), j = rng.next_u32(k - 1);
            if (j >= i) j++;
            if (terms[i].w == terms[j].w) continue;
            uint32_t d1, d2;
            if (planes_equal(terms[i].p, terms[j].p) || planes_intersect(terms[i].p, terms[j].p, d1, d2)) continue;
            uint32_t wi = terms[i].w, wj = terms[j].w;
            uint32_t B[4] = {terms[i].p[0], terms[i].p[1], terms[j].p[0], terms[j].p[1]};
            int sp = 1 + rng.next_u32(9);
            auto comb = [&](uint8_t mask) -> uint32_t {
                uint32_t r = 0;
                if (mask & 1) r ^= B[0];
                if (mask & 2) r ^= B[1];
                if (mask & 4) r ^= B[2];
                if (mask & 8) r ^= B[3];
                return r;
            };
            uint32_t p1[3], p2[3];
            if (!make_plane(comb(SYMP_PAIRS[sp][0]), comb(SYMP_PAIRS[sp][1]), p1)) continue;
            if (!make_plane(comb(SYMP_PAIRS[sp][2]), comb(SYMP_PAIRS[sp][3]), p2)) continue;
            Term extra = terms[i];
            extra.w = wi ^ wj;
            memcpy(terms[i].p, p1, 12); terms[i].w = wj;
            memcpy(terms[j].p, p2, 12); terms[j].w = wj;
            terms.push_back(extra);
            return true;
        }
    } else if (mode == 1) {
        for (int tries = 0; tries < 25; ++tries) {
            int i = rng.next_u32(k), j = rng.next_u32(k - 1);
            if (j >= i) j++;
            if (terms[i].w == terms[j].w) continue;
            int ui_idx = rng.next_u32(3), x_idx = rng.next_u32(3);
            uint32_t u = terms[i].p[ui_idx], v = terms[i].p[(ui_idx + 1) % 3];
            uint32_t x = terms[j].p[x_idx], yj = terms[j].p[(x_idx + 1) % 3];
            if (x == terms[i].p[0] || x == terms[i].p[1] || x == terms[i].p[2]) continue;
            uint32_t wi = terms[i].w, wj = terms[j].w;
            Term t_keep = make_term(u, v ^ x, wi);
            Term t1, t2;
            if (rng.next_u32(2) == 0) {
                t1 = make_term(u, x, wi ^ wj);
                t2 = make_term(x, u ^ yj, wj);
            } else {
                t1 = make_term(x, u ^ yj, wi);
                t2 = make_term(x, yj, wi ^ wj);
            }
            if (t_keep.w == 0 || t1.w == 0 || t2.w == 0) continue;
            terms[i] = t_keep; terms[j] = t1; terms.push_back(t2);
            return true;
        }
    }
    for (int tries = 0; tries < 25; ++tries) {
        int i = rng.next_u32(k), j = rng.next_u32(k - 1);
        if (j >= i) j++;
        if (terms[i].w == terms[j].w) continue;
        uint32_t d1, d2;
        if (planes_equal(terms[i].p, terms[j].p) || planes_intersect(terms[i].p, terms[j].p, d1, d2)) continue;
        int ri = rng.next_u32(3), rj = rng.next_u32(3);
        uint32_t ui = terms[i].p[ri], vi = terms[i].p[(ri + 1) % 3];
        uint32_t uj = terms[j].p[rj], vj = terms[j].p[(rj + 1) % 3];
        uint32_t wi = terms[i].w, wj = terms[j].w;
        Term t1 = make_term(ui, vi, wi ^ wj);
        Term t2 = make_term(ui, vi ^ vj, wj);
        Term t3 = make_term(ui ^ uj, vj, wj);
        if (t1.w == 0 || t2.w == 0 || t3.w == 0) continue;
        terms[i] = t1; terms[j] = t2; terms.push_back(t3);
        return true;
    }
    return false;
}

// ============================================================
// Seeds & Symmetries
// ============================================================

static std::vector<Term> seed_general_sharing_upper(int n) {
    std::vector<Term> terms;
    auto a_bit = [&](int i, int j) { return 1u << (i * n + j); };
    auto b_bit = [&](int i, int j) { return 1u << (n * n + i * n + j); };
    auto c_bit = [&](int i, int j) { return 1u << (i * n + j); };
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            uint32_t w = 0;
            for (int c = 0; c < n; ++c) w |= c_bit(i, c) | c_bit(j, c);
            terms.push_back(make_term(a_bit(i, j), a_bit(j, i), w));
        }
    for (int c = 0; c < n; ++c) {
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                terms.push_back(make_term(a_bit(i, j) | b_bit(i, c), a_bit(j, i) | b_bit(j, c), c_bit(i, c) | c_bit(j, c)));
        for (int i = 0; i < n; ++i) {
            uint32_t u = a_bit(i, i);
            for (int j = 0; j < n; ++j) if (j != i) u ^= a_bit(j, i) ^ b_bit(j, c);
            terms.push_back(make_term(u, b_bit(i, c), c_bit(i, c)));
        }
    }
    return terms;
}

static std::vector<Term> seed_schoolbook(int n) {
    std::vector<Term> terms;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            for (int k = 0; k < n; ++k)
                terms.push_back(make_term(1u << (i * n + k), 1u << (n * n + k * n + j), 1u << (i * n + j)));
    return terms;
}

static std::vector<Term> seed_strassen49() {
    static const std::vector<std::vector<int>> L = {{0,3},{2,3},{0},{3},{0,1},{0,2},{1,3}};
    static const std::vector<std::vector<int>> R = {{0,3},{0},{1,3},{0,2},{3},{0,1},{2,3}};
    static const std::vector<std::vector<int>> C = {{0,3,4,6},{2,4},{1,3},{0,1,2,5}};
    auto idx4 = [](int blk, int inn) {
        return ((blk / 2) * 2 + (inn / 2)) * 4 + ((blk % 2) * 2 + (inn % 2));
    };
    std::vector<Term> terms;
    for (int to = 0; to < 7; ++to) {
        for (int ti = 0; ti < 7; ++ti) {
            uint32_t u = 0, v = 0, w = 0;
            for (int bo : L[to]) for (int bi : L[ti]) u |= (1u << idx4(bo, bi));
            for (int bo : R[to]) for (int bi : R[ti]) v |= (1u << (16 + idx4(bo, bi)));
            for (int co = 0; co < 4; ++co)
                if (std::find(C[co].begin(), C[co].end(), to) != C[co].end())
                    for (int ci = 0; ci < 4; ++ci)
                        if (std::find(C[ci].begin(), C[ci].end(), ti) != C[ci].end())
                            w |= (1u << idx4(co, ci));
            terms.push_back(make_term(u, v, w));
        }
    }
    return terms;
}

static std::vector<Term> seed_winograd(int n) {
    std::vector<Term> terms;
    auto a_bit = [&](int i, int j) { return 1u << (i * n + j); };
    auto b_bit = [&](int i, int j) { return 1u << (n * n + i * n + j); };
    auto c_bit = [&](int i, int j) { return 1u << (i * n + j); };
    int pairs = n / 2;
    for (int i = 0; i < n; ++i) {
        uint32_t w = 0;
        for (int j = 0; j < n; ++j) w |= c_bit(i, j);
        for (int p = 0; p < pairs; ++p) terms.push_back(make_term(a_bit(i, 2*p), a_bit(i, 2*p+1), w));
    }
    for (int j = 0; j < n; ++j) {
        uint32_t w = 0;
        for (int i = 0; i < n; ++i) w |= c_bit(i, j);
        for (int p = 0; p < pairs; ++p) terms.push_back(make_term(b_bit(2*p, j), b_bit(2*p+1, j), w));
    }
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            for (int p = 0; p < pairs; ++p)
                terms.push_back(make_term(a_bit(i, 2*p) | b_bit(2*p+1, j), a_bit(i, 2*p+1) | b_bit(2*p, j), c_bit(i, j)));
            if (n % 2 == 1)
                terms.push_back(make_term(a_bit(i, n-1), b_bit(n-1, j), c_bit(i, j)));
        }
    }
    return terms;
}

static void random_invertible_matrix(int n, XorShift64 &rng, uint8_t M[4][4], uint8_t Minv[4][4]) {
    memset(M, 0, 16); memset(Minv, 0, 16);
    for (int i = 0; i < n; ++i) { M[i][i] = 1; Minv[i][i] = 1; }
    for (int step = 0; step < 25; ++step) {
        int r1 = rng.next_u32(n), r2 = rng.next_u32(n - 1);
        if (r2 >= r1) r2++;
        for (int c = 0; c < n; ++c) M[r1][c] ^= M[r2][c];
        for (int r = 0; r < n; ++r) Minv[r][r2] ^= Minv[r][r1];
    }
}

static std::vector<Term> apply_symmetry(int n, const std::vector<Term> &src, XorShift64 &rng) {
    uint8_t P[4][4], Pinv[4][4], Q[4][4], Qinv[4][4], R[4][4], Rinv[4][4];
    random_invertible_matrix(n, rng, P, Pinv);
    random_invertible_matrix(n, rng, Q, Qinv);
    random_invertible_matrix(n, rng, R, Rinv);
    bool do_tr = (rng.next_u32(2) == 1);
    uint32_t var_map[32] = {}, out_map[16] = {};
    for (int a = 0; a < n; ++a)
        for (int b = 0; b < n; ++b) {
            uint32_t ma = 0, mb = 0, mc = 0;
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j) {
                    if (P[a][i] & Q[j][b]) ma |= (1u << (i * n + j));
                    if (Qinv[a][i] & R[j][b]) mb |= (1u << (n * n + i * n + j));
                    if (Pinv[i][a] & Rinv[b][j]) mc |= (1u << (i * n + j));
                }
            var_map[a * n + b] = ma;
            var_map[n * n + a * n + b] = mb;
            out_map[a * n + b] = mc;
        }
    std::vector<Term> res; res.reserve(src.size());
    for (const auto &t : src) {
        uint32_t u = 0, v = 0, w = 0;
        for (int k = 0; k < 2 * n * n; ++k) {
            if ((t.p[0] >> k) & 1u) u ^= var_map[k];
            if ((t.p[1] >> k) & 1u) v ^= var_map[k];
        }
        for (int s = 0; s < n * n; ++s)
            if ((t.w >> s) & 1u) w ^= out_map[s];
        if (do_tr) {
            auto sw = [&](uint32_t x) {
                uint32_t y = 0;
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j) {
                        if ((x >> (i * n + j)) & 1u) y |= (1u << (n * n + j * n + i));
                        if ((x >> (n * n + i * n + j)) & 1u) y |= (1u << (j * n + i));
                    }
                return y;
            };
            auto tr = [&](uint32_t x) {
                uint32_t y = 0;
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j)
                        if ((x >> (i * n + j)) & 1u) y |= (1u << (j * n + i));
                return y;
            };
            u = sw(u); v = sw(v); w = tr(w);
        }
        res.push_back(make_term(u, v, w));
    }
    return res;
}

static void save_scheme_json(const std::string &path, int n, const std::vector<Term> &terms) {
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
    int n = 3, target_k = 20, seconds = 60, threads = 16;
    std::string out_path = "";
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--n" && i + 1 < argc) n = std::atoi(argv[++i]);
        else if (arg == "--target" && i + 1 < argc) target_k = std::atoi(argv[++i]);
        else if (arg == "--seconds" && i + 1 < argc) seconds = std::atoi(argv[++i]);
        else if (arg == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
    }

    Problem prob(n);
    auto gsu = seed_general_sharing_upper(n);
    auto sb = seed_schoolbook(n);
    auto wino = seed_winograd(n);
    std::vector<Term> s49;
    if (n == 4) s49 = seed_strassen49();

    std::atomic<int> global_best{(int)gsu.size()};
    std::atomic<int> best_bil{(n == 4) ? 49 : (n == 3 ? 27 : 8)};
    std::atomic<int> best_from_bil{(n == 4) ? 49 : (n == 3 ? 27 : 8)};
    std::atomic<uint64_t> total_steps{0};
    std::atomic<uint64_t> elite_discoveries{0};
    std::atomic<bool> stop_flag{false};

    std::mutex pool_mtx;
    std::vector<Term> best_terms = gsu;
    // Elite pool: distinct schemes at rank <= global_best (and also best_bil bilinear schemes!)
    std::vector<std::vector<Term>> elite_pool;
    std::unordered_set<uint64_t> elite_hashes;
    elite_pool.push_back(gsu);
    elite_hashes.insert(hash_scheme(gsu));

    std::vector<std::vector<Term>> bil_pool;
    std::unordered_set<uint64_t> bil_hashes;
    if (n == 4) { bil_pool.push_back(s49); bil_hashes.insert(hash_scheme(s49)); }
    else { bil_pool.push_back(sb); bil_hashes.insert(hash_scheme(sb)); }

    auto t_start = std::chrono::steady_clock::now();

    auto register_scheme = [&](const std::vector<Term> &cur, int tid, const char *src_tag) {
        int cur_k = (int)cur.size();
        int gb = global_best.load(std::memory_order_relaxed);
        if (cur_k > gb) return;
        uint64_t h = hash_scheme(cur);
        std::lock_guard<std::mutex> lk(pool_mtx);
        if (cur_k < (int)best_terms.size()) {
            if (!prob.verify(cur)) { std::cerr << "BUG: verify failed!\n"; std::exit(2); }
            best_terms = cur;
            global_best.store(cur_k, std::memory_order_relaxed);
            elite_pool.clear();
            elite_hashes.clear();
            elite_pool.push_back(cur);
            elite_hashes.insert(h);
            auto [t1, t2] = count_flips(cur);
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
            std::cout << "[NEW BEST! t=" << el << "s tid=" << tid << " src=" << src_tag
                      << "] n=" << n << " k=" << cur_k << " (flips=" << t1 << "/" << t2 << ") VERIFIED!\n" << std::flush;
            if (!out_path.empty()) save_scheme_json(out_path, n, best_terms);
            if (cur_k < target_k) stop_flag.store(true);
        } else if (cur_k == (int)best_terms.size() && elite_hashes.find(h) == elite_hashes.end()) {
            if (elite_pool.size() < 200 && prob.verify(cur)) {
                elite_pool.push_back(cur);
                elite_hashes.insert(h);
                elite_discoveries.fetch_add(1, std::memory_order_relaxed);
                auto [t1, t2] = count_flips(cur);
                if (t1 + t2 > 0) {
                    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                    std::cout << "[NON-ISOLATED k=" << cur_k << " t=" << el << "s tid=" << tid << " src=" << src_tag
                              << "] flips=" << t1 << "/" << t2 << " pool=" << elite_pool.size() << "\n" << std::flush;
                }
            }
        }
    };

    std::cout << "Starting v2 Alternating-Bivector Flip Graph: n=" << n
              << ", target<=" << target_k << ", threads=" << threads
              << ", time=" << seconds << "s\n" << std::flush;

    auto worker = [&](int tid) {
        XorShift64 rng(0xabcdef1234567890ULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL) ^
                       (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());

        while (!stop_flag.load(std::memory_order_relaxed)) {
            int role = tid % 4;
            if (role == 0) {
                // ROLE 0: Bilinear Flip Graph Producer -> builds diverse low-rank bilinear schemes (23 for 3x3, 47 for 4x4)
                // and IMMEDIATELY attacks them with Cross-Anchor Quad + Alternating walk!
                std::vector<Term> cur;
                {
                    std::lock_guard<std::mutex> lk(pool_mtx);
                    cur = bil_pool[rng.next_u32((uint32_t)bil_pool.size())];
                }
                if (rng.next_u32(2) == 0) cur = apply_symmetry(n, cur, rng);
                int bil_target = (n == 4) ? 47 : (n == 3 ? 23 : 7);
                int local_b = (int)cur.size();
                int no_imp = 0;
                for (int s = 0; s < 15000 && !stop_flag.load(std::memory_order_relaxed); ++s) {
                    total_steps.fetch_add(1, std::memory_order_relaxed);
                    bool ok = do_random_flip(prob, cur, rng, true);
                    reduce_all(prob, cur, false);
                    if ((s & 3) == 0) try_lookahead_reduce(prob, cur, rng, true);
                    if ((int)cur.size() < local_b) {
                        local_b = (int)cur.size();
                        no_imp = 0;
                        if (local_b <= best_bil.load(std::memory_order_relaxed)) {
                            std::lock_guard<std::mutex> lk(pool_mtx);
                            if (local_b < best_bil.load()) {
                                best_bil.store(local_b);
                                bil_pool.clear(); bil_hashes.clear();
                                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                                std::cout << "[BILINEAR BEST t=" << el << "s] n=" << n << " bil_k=" << local_b << "\n" << std::flush;
                            }
                            uint64_t bh = hash_scheme(cur);
                            if (local_b == best_bil.load() && bil_pool.size() < 100 && bil_hashes.insert(bh).second) {
                                bil_pool.push_back(cur);
                            }
                        }
                        if (local_b <= bil_target && s > 1000) break;
                    } else {
                        no_imp++;
                    }
                    if (!ok || (no_imp > 180 && (int)cur.size() < local_b + 2)) {
                        do_plus_transition(prob, cur, rng, true);
                        no_imp = 0;
                    }
                }
                // Now UNLOCK Alternating-Bivector + Cross-Anchor Quad moves from this low-rank bilinear scheme!
                int alt_best = (int)cur.size();
                int no_imp2 = 0;
                for (int s = 0; s < 20000 && !stop_flag.load(std::memory_order_relaxed); ++s) {
                    total_steps.fetch_add(1, std::memory_order_relaxed);
                    // Try Cross-Anchor Quad occasionally!
                    if ((s & 15) == 0) try_cross_anchor_quad(prob, cur, rng, false);
                    bool ok = do_random_flip(prob, cur, rng, false);
                    reduce_all(prob, cur, (s & 15) == 0);
                    if ((s & 7) == 0 && (int)cur.size() > global_best.load(std::memory_order_relaxed)) {
                        try_lookahead_reduce(prob, cur, rng, false);
                    } else if ((int)cur.size() <= global_best.load(std::memory_order_relaxed)) {
                        try_lookahead_reduce(prob, cur, rng, false);
                    }
                    int ck = (int)cur.size();
                    if (ck < alt_best) {
                        alt_best = ck; no_imp2 = 0;
                        if (ck < best_from_bil.load(std::memory_order_relaxed)) {
                            best_from_bil.store(ck);
                            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                            std::cout << "[BIL->ALT BEST t=" << el << "s] n=" << n << " k=" << ck << "\n" << std::flush;
                        }
                        register_scheme(cur, tid, "bil->alt");
                    } else no_imp2++;
                    if (!ok || (no_imp2 > 250 && ck < alt_best + 2)) {
                        do_plus_transition(prob, cur, rng, false);
                        no_imp2 = 0;
                    }
                }
            } else if (role == 1 || role == 2) {
                // ROLE 1 & 2: Controlled Elevation Walk from Elite Pool (NO snap-back!)
                std::vector<Term> cur;
                {
                    std::lock_guard<std::mutex> lk(pool_mtx);
                    cur = elite_pool[rng.next_u32((uint32_t)elite_pool.size())];
                }
                if (rng.next_u32(3) != 0) cur = apply_symmetry(n, cur, rng);
                uint64_t start_hash = hash_scheme(cur);
                int base_k = (int)cur.size();
                // Climb +1, +2, or +3 via plus-transitions BEFORE walking!
                int climb = 1 + (int)rng.next_u32(3); // +1, +2, +3
                for (int c = 0; c < climb; ++c) {
                    do_plus_transition(prob, cur, rng, false);
                    // Take a few random flips immediately after each plus-transition (NO lookahead!)
                    for (int f = 0; f < 5; ++f) {
                        do_random_flip(prob, cur, rng, false);
                    }
                }
                // Phase A: Pure Burn-in Walk (NO greedy lookahead, ONLY natural reductions if rank < base_k!)
                int burn_in = 80 + (int)rng.next_u32(400);
                int max_cap = base_k + climb + 1;
                for (int s = 0; s < burn_in && !stop_flag.load(std::memory_order_relaxed); ++s) {
                    total_steps.fetch_add(1, std::memory_order_relaxed);
                    if ((s & 31) == 0) try_cross_anchor_quad(prob, cur, rng, false);
                    bool ok = do_random_flip(prob, cur, rng, false);
                    // Only run basic merge (not lookahead) so we don't snap back trivially
                    reduce_all(prob, cur, (s & 31) == 0);
                    if ((int)cur.size() <= base_k) {
                        if (hash_scheme(cur) != start_hash) {
                            register_scheme(cur, tid, "elev-burn");
                        }
                        if ((int)cur.size() < base_k) break;
                        // Re-climb so we keep exploring!
                        do_plus_transition(prob, cur, rng, false);
                    }
                    if (!ok && (int)cur.size() < max_cap) do_plus_transition(prob, cur, rng, false);
                }
                // Phase B: Cooling / Descent Walk! Now enable lookahead to drop as low as possible!
                int cool_steps = 4000;
                int no_imp = 0;
                int local_min = (int)cur.size();
                for (int s = 0; s < cool_steps && !stop_flag.load(std::memory_order_relaxed); ++s) {
                    total_steps.fetch_add(1, std::memory_order_relaxed);
                    if ((s & 3) == 0) {
                        if (try_lookahead_reduce(prob, cur, rng, false)) {
                            if ((int)cur.size() <= global_best.load(std::memory_order_relaxed)) {
                                register_scheme(cur, tid, "elev-cool");
                            }
                            continue;
                        }
                    }
                    bool ok = do_random_flip(prob, cur, rng, false);
                    reduce_all(prob, cur, (s & 15) == 0);
                    int ck = (int)cur.size();
                    if (ck <= global_best.load(std::memory_order_relaxed)) {
                        register_scheme(cur, tid, "elev-cool");
                    }
                    if (ck < local_min) { local_min = ck; no_imp = 0; }
                    else no_imp++;
                    if (!ok || (no_imp > 300 && ck <= local_min)) {
                        if (ck < base_k + 3) {
                            do_plus_transition(prob, cur, rng, false);
                            no_imp = 0;
                        } else break;
                    }
                }
            } else {
                // ROLE 3: Winograd / Schoolbook / Strassen pure Alternating-Bivector Descent!
                std::vector<Term> cur;
                int pick = rng.next_u32(3);
                if (pick == 0) cur = apply_symmetry(n, wino, rng);
                else if (pick == 1 && n == 4) cur = apply_symmetry(n, s49, rng);
                else cur = apply_symmetry(n, sb, rng);
                int local_min = (int)cur.size();
                int no_imp = 0;
                for (int s = 0; s < 25000 && !stop_flag.load(std::memory_order_relaxed); ++s) {
                    total_steps.fetch_add(1, std::memory_order_relaxed);
                    if ((s & 31) == 0) try_cross_anchor_quad(prob, cur, rng, false);
                    bool ok = do_random_flip(prob, cur, rng, false);
                    reduce_all(prob, cur, (s & 15) == 0);
                    if ((s & 7) == 0) try_lookahead_reduce(prob, cur, rng, false);
                    int ck = (int)cur.size();
                    if (ck < local_min) {
                        local_min = ck; no_imp = 0;
                        if (ck <= global_best.load(std::memory_order_relaxed)) {
                            register_scheme(cur, tid, "raw-alt");
                        }
                    } else no_imp++;
                    if (!ok || (no_imp > 200 && ck < local_min + 2)) {
                        do_plus_transition(prob, cur, rng, false);
                        no_imp = 0;
                    }
                }
            }
        }
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);

    while (!stop_flag.load()) {
        std::this_thread::sleep_for(std::chrono::seconds(2));
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        if (el >= seconds) { stop_flag.store(true); break; }
        if (((int)el) % 10 == 0 && (int)el > 0) {
            std::cout << "[status t=" << (int)el << "s] n=" << n
                      << " best=" << global_best.load()
                      << " best_bil=" << best_bil.load()
                      << " best_bil->alt=" << best_from_bil.load()
                      << " elites=" << elite_discoveries.load()
                      << " steps=" << total_steps.load() << "\n" << std::flush;
        }
    }
    for (auto &th : pool) th.join();
    std::cout << "DONE n=" << n << ": best=" << global_best.load()
              << " best_bil=" << best_bil.load()
              << " best_bil->alt=" << best_from_bil.load()
              << " elites=" << elite_discoveries.load() << "\n";
    if (!prob.verify(best_terms)) { std::cerr << "FINAL VERIFY FAILED!\n"; return 1; }
    if (!out_path.empty()) save_scheme_json(out_path, n, best_terms);
    return 0;
}
