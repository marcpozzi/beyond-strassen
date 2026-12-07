// v3 Multithreaded Alternating-Bivector Flip Graph Engine over F_2
// Key upgrades over v2:
//  1. Adds Block-Strassen-56 (7x8) and Block-Strassen-SymPair-49 seeds for 4x4!
//  2. Fixes bilinear snap-back bug + adds all 3 bilinear plus-transitions (split-w, split-a, split-b)
//     so 4x4 bilinear reliably drops 64/56/49 -> 47!
//  3. Tracks GL_n^3-invariant structural fingerprints (pureA, pureB, pureAB, semiA, semiB, fullMix, t1, t2)
//     to prevent elite-pool flooding by GL-conjugates of GSU!
//  4. Targeted Plus-Transitions (prefers pairs whose w_i^w_j already matches some w_m in the circuit!).
//  5. Multi-strategy threads:
//     - Bilinear descent (Schoolbook / Block-56 / Strassen-49 -> rank 23 / 47) -> Alternating descent!
//     - Pure Alternating descent from Schoolbook / Block-56 / Winograd / Block-SymPair-49!
//     - Elevation + Burn-in walk from Elite Pool (NO snap-back while burning in, degree-biased flips!)
//     - Simulated-annealing walk biasing toward higher flip-degree (more shared vectors & w's)!
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread experiments/search_3x3_upper20_flip_v3.cpp -o /tmp/flip_search_v3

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
#include <set>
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
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        return s = x;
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

static inline Term make_term(uint32_t u, uint32_t v, uint32_t w) {
    Term t;
    if (w == 0 || !make_plane(u, v, t.p)) {
        t.p[0] = t.p[1] = t.p[2] = 0; t.w = 0;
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

struct Fingerprint {
    int k, pureA, pureB, pureAB, semiA, semiB, fullMix, t1, t2;
    // Canonicalize under A<->B transpose symmetry
    std::array<int, 9> canonical() const {
        int pA = pureA, pB = pureB, sA = semiA, sB = semiB;
        if (pA < pB || (pA == pB && sA < sB)) {
            std::swap(pA, pB); std::swap(sA, sB);
        }
        return {k, pA, pB, pureAB, sA, sB, fullMix, t1, t2};
    }
    std::string str() const {
        auto c = canonical();
        std::ostringstream oss;
        oss << "(k=" << c[0] << " pA=" << c[1] << " pB=" << c[2] << " pAB=" << c[3]
            << " sA=" << c[4] << " sB=" << c[5] << " mix=" << c[6]
            << " f1=" << c[7] << " f2=" << c[8] << ")";
        return oss.str();
    }
};

static Fingerprint get_fingerprint(int n, const std::vector<Term> &terms) {
    uint32_t a_mask = (1u << (n * n)) - 1u;
    uint32_t b_mask = a_mask << (n * n);
    Fingerprint fp{};
    fp.k = (int)terms.size();
    for (const auto &t : terms) {
        int nA = 0, nB = 0;
        for (int r = 0; r < 3; ++r) {
            if ((t.p[r] & b_mask) == 0) nA++;
            else if ((t.p[r] & a_mask) == 0) nB++;
        }
        if (nA == 3) fp.pureA++;
        else if (nB == 3) fp.pureB++;
        else if (nA == 1 && nB == 1) fp.pureAB++;
        else if (nA == 1) fp.semiA++;
        else if (nB == 1) fp.semiB++;
        else fp.fullMix++;
    }
    uint32_t d1, d2;
    for (int i = 0; i < fp.k; ++i)
        for (int j = i + 1; j < fp.k; ++j) {
            if (planes_intersect(terms[i].p, terms[j].p, d1, d2)) fp.t1++;
            if (terms[i].w == terms[j].w) fp.t2++;
        }
    return fp;
}

struct Problem {
    int n, n_vars, n_out, n_pairs, n_words;
    std::vector<std::array<uint32_t, 32>> target_rows;

    explicit Problem(int n_) : n(n_), n_vars(2 * n_ * n_), n_out(n_ * n_) {
        n_pairs = n_vars * (n_vars - 1) / 2;
        n_words = (n_pairs + 63) / 64;
        target_rows.assign(n_out, {});
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                int s = i * n + j;
                for (int k = 0; k < n; ++k) {
                    int a_idx = i * n + k, b_idx = n * n + k * n + j;
                    target_rows[s][a_idx] ^= (1u << b_idx);
                    target_rows[s][b_idx] ^= (1u << a_idx);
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
            for (int s = 0; s < n_out; ++s)
                if ((t.w >> s) & 1u)
                    for (int r = 0; r < n_vars; ++r) acc[s][r] ^= rows[r];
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
            int word = bit >> 6, shift = bit & 63;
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
        uint32_t a = rows[i], b = rows[j];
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
    uint64_t basis[64][8], dep[64];
    int pivot_word[64], pivot_bit[64], rank = 0;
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
        for (int w = 0; w < prob.n_words; ++w)
            if (v[w]) { pw = w; pb = __builtin_ctzll(v[w]); break; }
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
            dep[rank] = d; pivot_word[rank] = pw; pivot_bit[rank] = pb; rank++;
        }
    }
    return false;
}

static bool reduce_all(const Problem &prob, std::vector<Term> &terms, bool check_lindep = true, bool bilinear_only = false) {
    bool any_reduced = false, changed = true;
    uint32_t a_mask = (1u << (prob.n * prob.n)) - 1u;
    uint32_t b_mask = a_mask << (prob.n * prob.n);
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
                        if (bilinear_only) {
                            bool xA = (x & b_mask) == 0, xB = (x & a_mask) == 0;
                            if (!xA && !xB) continue;
                            uint32_t ri = 0, rj = 0;
                            for (int r = 0; r < 3; ++r) {
                                uint32_t v = terms[i].p[r];
                                if (v != x && ((xA && (v & a_mask) == 0) || (xB && (v & b_mask) == 0))) ri = v;
                                uint32_t v2 = terms[j].p[r];
                                if (v2 != x && ((xA && (v2 & a_mask) == 0) || (xB && (v2 & b_mask) == 0))) rj = v2;
                            }
                            if (!ri || !rj) continue;
                            yi = ri; yj = rj;
                        }
                        terms[i] = make_term(x, yi ^ yj, terms[i].w);
                        terms.erase(terms.begin() + j);
                        changed = true; any_reduced = true;
                        break;
                    }
                }
            }
        }
        if (changed) continue;

        if (!bilinear_only) {
            k = (int)terms.size();
            uint8_t visited[64] = {};
            for (int i = 0; i < k && !changed; ++i) {
                if (visited[i]) continue;
                int grp[64], gcnt = 0;
                grp[gcnt++] = i; visited[i] = 1;
                for (int j = i + 1; j < k; ++j)
                    if (!visited[j] && terms[j].w == terms[i].w) { grp[gcnt++] = j; visited[j] = 1; }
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
    }
    return any_reduced;
}

static bool try_cross_anchor_quad(const Problem &prob, std::vector<Term> &terms, XorShift64 &rng, bool only_reducing) {
    int k = (int)terms.size();
    struct Quad { uint8_t t1, t2, i1, i2; uint32_t a1, a2, b1, b2, x1, x2; };
    static thread_local std::vector<Quad> quads;
    quads.clear();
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
            uint8_t opts1[2][2] = {{u1, v1}, {v1, u1}}, opts2[2][2] = {{u2, v2}, {v2, u2}};
            for (int o1 = 0; o1 < 2; ++o1) {
                uint8_t t1 = opts1[o1][0], i1 = opts1[o1][1];
                for (int o2 = 0; o2 < 2; ++o2) {
                    uint8_t t2 = opts2[o2][0], i2 = opts2[o2][1];
                    uint32_t a2, x1, a1, x2;
                    uint32_t b1 = planes_intersect(terms[t2].p, terms[i1].p, a2, x1);
                    if (!b1) continue;
                    uint32_t b2 = planes_intersect(terms[t1].p, terms[i2].p, a1, x2);
                    if (!b2) continue;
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
                        if (!only_reducing && quads.size() < 256)
                            quads.push_back({t1, t2, i1, i2, ca1, ca2, b1, b2, x1, x2});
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

static bool try_lookahead_reduce(const Problem &prob, std::vector<Term> &terms, XorShift64 &rng, bool bilinear_only = false) {
    int k = (int)terms.size();
    uint32_t a_mask = (1u << (prob.n * prob.n)) - 1u;
    uint32_t b_mask = a_mask << (prob.n * prob.n);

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
                    reduce_all(prob, terms, !bilinear_only, bilinear_only);
                    return true;
                }
            }
        }
    }
    if (!bilinear_only) {
        for (int i = 0; i < k; ++i) {
            for (int j = i + 1; j < k; ++j) {
                if (terms[i].w != terms[j].w) continue;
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
                        memcpy(terms[i].p, p1, 12); memcpy(terms[j].p, p2, 12);
                        reduce_all(prob, terms, true);
                        return true;
                    }
                }
            }
        }
        if (try_cross_anchor_quad(prob, terms, rng, true)) return true;
    } else {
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
                        memcpy(terms[i].p, p1, 12); memcpy(terms[j].p, p2, 12);
                        reduce_all(prob, terms, false, true);
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

static bool do_random_flip(const Problem &prob, std::vector<Term> &terms, XorShift64 &rng, bool bilinear_only) {
    struct Move { uint8_t type, i, j, variant; uint32_t x, yi, yj; };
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
        if (m.variant == 0) { terms[m.i].w = nw; memcpy(terms[m.j].p, np, 12); }
        else { memcpy(terms[m.i].p, np, 12); terms[m.j].w = nw; }
    } else if (m.type == 2) {
        uint32_t B[4] = {terms[m.i].p[0], terms[m.i].p[1], terms[m.j].p[0], terms[m.j].p[1]};
        auto comb = [&](uint8_t mask) -> uint32_t {
            uint32_t r = 0;
            if (mask & 1) r ^= B[0]; if (mask & 2) r ^= B[1];
            if (mask & 4) r ^= B[2]; if (mask & 8) r ^= B[3];
            return r;
        };
        uint32_t p1[3], p2[3];
        if (make_plane(comb(SYMP_PAIRS[m.variant][0]), comb(SYMP_PAIRS[m.variant][1]), p1) &&
            make_plane(comb(SYMP_PAIRS[m.variant][2]), comb(SYMP_PAIRS[m.variant][3]), p2)) {
            memcpy(terms[m.i].p, p1, 12); memcpy(terms[m.j].p, p2, 12);
        }
    } else if (m.type == 3) {
        uint32_t a1 = m.x, b1 = m.yi, a2 = m.yj, b2 = 0;
        for (int t = 0; t < 3; ++t) if ((terms[m.j].p[t] & a_mask) == 0) b2 = terms[m.j].p[t];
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

// Upgraded Plus-Transition:
// - Bilinear mode: ALL 3 symmetric modes (split-w, split-a, split-b)!
// - Alternating mode: prefers pairs (i, j) where w_i ^ w_j ALREADY equals some w_m in the circuit!
static bool do_plus_transition(const Problem &prob, std::vector<Term> &terms, XorShift64 &rng, bool bilinear_only) {
    int k = (int)terms.size();
    if (k < 2) return false;
    uint32_t a_mask = (1u << (prob.n * prob.n)) - 1u;
    uint32_t b_mask = a_mask << (prob.n * prob.n);

    if (bilinear_only) {
        int bmode = rng.next_u32(3);
        for (int tries = 0; tries < 40; ++tries) {
            int i = rng.next_u32(k), j = rng.next_u32(k - 1);
            if (j >= i) j++;
            uint32_t a1 = 0, b1 = 0, a2 = 0, b2 = 0;
            for (int t = 0; t < 3; ++t) {
                if ((terms[i].p[t] & b_mask) == 0) a1 = terms[i].p[t];
                else if ((terms[i].p[t] & a_mask) == 0) b1 = terms[i].p[t];
                if ((terms[j].p[t] & b_mask) == 0) a2 = terms[j].p[t];
                else if ((terms[j].p[t] & a_mask) == 0) b2 = terms[j].p[t];
            }
            uint32_t w1 = terms[i].w, w2 = terms[j].w;
            if (!a1 || !b1 || !a2 || !b2 || a1 == a2 || b1 == b2 || w1 == w2) continue;
            if (bmode == 0) {
                terms[i] = make_term(a1, b1, w1 ^ w2);
                terms[j] = make_term(a1, b1 ^ b2, w2);
                terms.push_back(make_term(a1 ^ a2, b2, w2));
            } else if (bmode == 1) {
                terms[i] = make_term(a1 ^ a2, b1, w1);
                terms[j] = make_term(a2, b1, w1 ^ w2);
                terms.push_back(make_term(a2, b1 ^ b2, w2));
            } else {
                terms[i] = make_term(a1, b1 ^ b2, w1);
                terms[j] = make_term(a1, b2, w1 ^ w2);
                terms.push_back(make_term(a1 ^ a2, b2, w2));
            }
            return true;
        }
        return false;
    }

    // Try to pick a pair (i, j) where w_i ^ w_j already matches some w_m (50% of the time!)
    int chosen_i = -1, chosen_j = -1;
    if (rng.next_u32(2) == 0) {
        int start_i = rng.next_u32(k);
        for (int di = 0; di < std::min(k, 16) && chosen_i == -1; ++di) {
            int i = (start_i + di) % k;
            for (int j = 0; j < k && chosen_i == -1; ++j) {
                if (i == j || terms[i].w == terms[j].w) continue;
                uint32_t target_w = terms[i].w ^ terms[j].w;
                for (int m = 0; m < k; ++m) {
                    if (m != i && m != j && terms[m].w == target_w) {
                        chosen_i = i; chosen_j = j; break;
                    }
                }
            }
        }
    }

    int mode = rng.next_u32(3);
    for (int tries = 0; tries < 25; ++tries) {
        int i = (tries == 0 && chosen_i != -1) ? chosen_i : (int)rng.next_u32(k);
        int j = (tries == 0 && chosen_j != -1) ? chosen_j : (int)rng.next_u32(k - 1);
        if (tries > 0 || chosen_j == -1) { if (j >= i) j++; }
        if (terms[i].w == terms[j].w) continue;
        uint32_t wi = terms[i].w, wj = terms[j].w;
        uint32_t d1, d2;

        if (mode == 0) {
            if (planes_equal(terms[i].p, terms[j].p) || planes_intersect(terms[i].p, terms[j].p, d1, d2)) continue;
            uint32_t B[4] = {terms[i].p[0], terms[i].p[1], terms[j].p[0], terms[j].p[1]};
            int sp = 1 + rng.next_u32(9);
            auto comb = [&](uint8_t mask) -> uint32_t {
                uint32_t r = 0;
                if (mask & 1) r ^= B[0]; if (mask & 2) r ^= B[1];
                if (mask & 4) r ^= B[2]; if (mask & 8) r ^= B[3];
                return r;
            };
            uint32_t p1[3], p2[3];
            if (!make_plane(comb(SYMP_PAIRS[sp][0]), comb(SYMP_PAIRS[sp][1]), p1)) continue;
            if (!make_plane(comb(SYMP_PAIRS[sp][2]), comb(SYMP_PAIRS[sp][3]), p2)) continue;
            Term extra = terms[i]; extra.w = wi ^ wj;
            memcpy(terms[i].p, p1, 12); terms[i].w = wj;
            memcpy(terms[j].p, p2, 12); terms[j].w = wj;
            terms.push_back(extra);
            return true;
        } else if (mode == 1) {
            int ui_idx = rng.next_u32(3), x_idx = rng.next_u32(3);
            uint32_t u = terms[i].p[ui_idx], v = terms[i].p[(ui_idx + 1) % 3];
            uint32_t x = terms[j].p[x_idx], yj = terms[j].p[(x_idx + 1) % 3];
            if (x == terms[i].p[0] || x == terms[i].p[1] || x == terms[i].p[2]) continue;
            Term t_keep = make_term(u, v ^ x, wi);
            Term t1, t2;
            if (rng.next_u32(2) == 0) { t1 = make_term(u, x, wi ^ wj); t2 = make_term(x, u ^ yj, wj); }
            else { t1 = make_term(x, u ^ yj, wi); t2 = make_term(x, yj, wi ^ wj); }
            if (t_keep.w == 0 || t1.w == 0 || t2.w == 0) continue;
            terms[i] = t_keep; terms[j] = t1; terms.push_back(t2);
            return true;
        } else {
            if (planes_equal(terms[i].p, terms[j].p) || planes_intersect(terms[i].p, terms[j].p, d1, d2)) continue;
            int ri = rng.next_u32(3), rj = rng.next_u32(3);
            uint32_t ui = terms[i].p[ri], vi = terms[i].p[(ri + 1) % 3];
            uint32_t uj = terms[j].p[rj], vj = terms[j].p[(rj + 1) % 3];
            Term t1 = make_term(ui, vi, wi ^ wj);
            Term t2 = make_term(ui, vi ^ vj, wj);
            Term t3 = make_term(ui ^ uj, vj, wj);
            if (t1.w == 0 || t2.w == 0 || t3.w == 0) continue;
            terms[i] = t1; terms[j] = t2; terms.push_back(t3);
            return true;
        }
    }
    return false;
}

// ============================================================
// Seeds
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

// 4x4 Block-Strassen (7 outer x 8 inner schoolbook = 56 bilinear terms with LOTS of flips!)
static std::vector<Term> seed_block_strassen56() {
    static const std::vector<std::vector<int>> L = {{0,3},{2,3},{0},{3},{0,1},{0,2},{1,3}};
    static const std::vector<std::vector<int>> R = {{0,3},{0},{1,3},{0,2},{3},{0,1},{2,3}};
    static const std::vector<std::vector<int>> C = {{0,3,4,6},{2,4},{1,3},{0,1,2,5}};
    auto idx4 = [](int blk, int inn) {
        return ((blk / 2) * 2 + (inn / 2)) * 4 + ((blk % 2) * 2 + (inn % 2));
    };
    std::vector<Term> terms;
    for (int to = 0; to < 7; ++to) {
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j)
                for (int k = 0; k < 2; ++k) {
                    uint32_t u = 0, v = 0, w = 0;
                    for (int bo : L[to]) u |= (1u << idx4(bo, i * 2 + k));
                    for (int bo : R[to]) v |= (1u << (16 + idx4(bo, k * 2 + j)));
                    for (int co = 0; co < 4; ++co)
                        if (std::find(C[co].begin(), C[co].end(), to) != C[co].end())
                            w |= (1u << idx4(co, i * 2 + j));
                    terms.push_back(make_term(u, v, w));
                }
    }
    return terms;
}

// 4x4 Block-Strassen x Inner-SymPair (7 outer x 7 inner SymPair = 49 mixed terms!)
static std::vector<Term> seed_block_strassen_sym49() {
    static const std::vector<std::vector<int>> L = {{0,3},{2,3},{0},{3},{0,1},{0,2},{1,3}};
    static const std::vector<std::vector<int>> R = {{0,3},{0},{1,3},{0,2},{3},{0,1},{2,3}};
    static const std::vector<std::vector<int>> C = {{0,3,4,6},{2,4},{1,3},{0,1,2,5}};
    auto idx4 = [](int blk, int inn) {
        return ((blk / 2) * 2 + (inn / 2)) * 4 + ((blk % 2) * 2 + (inn % 2));
    };
    auto inner_gsu = seed_general_sharing_upper(2); // 7 terms on 8 vars (0..3 A, 4..7 B), 4 outs
    std::vector<Term> terms;
    for (int to = 0; to < 7; ++to) {
        for (const auto &it : inner_gsu) {
            uint32_t u = 0, v = 0, w = 0;
            for (int bi = 0; bi < 4; ++bi) {
                if ((it.p[0] >> bi) & 1u) for (int bo : L[to]) u ^= (1u << idx4(bo, bi));
                if ((it.p[0] >> (4 + bi)) & 1u) for (int bo : R[to]) u ^= (1u << (16 + idx4(bo, bi)));
                if ((it.p[1] >> bi) & 1u) for (int bo : L[to]) v ^= (1u << idx4(bo, bi));
                if ((it.p[1] >> (4 + bi)) & 1u) for (int bo : R[to]) v ^= (1u << (16 + idx4(bo, bi)));
                if ((it.w >> bi) & 1u) {
                    for (int co = 0; co < 4; ++co)
                        if (std::find(C[co].begin(), C[co].end(), to) != C[co].end())
                            w ^= (1u << idx4(co, bi));
                }
            }
            terms.push_back(make_term(u, v, w));
        }
    }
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
    for (int to = 0; to < 7; ++to)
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
    return terms;
}

static std::vector<Term> seed_winograd(int n) {
    std::vector<Term> terms;
    auto a_bit = [&](int i, int j) { return 1u << (i * n + j); };
    auto b_bit = [&](int i, int j) { return 1u << (n * n + i * n + j); };
    auto c_bit = [&](int i, int j) { return 1u << (i * n + j); };
    int pairs = n / 2;
    for (int i = 0; i < n; ++i) {
        uint32_t w = 0; for (int j = 0; j < n; ++j) w |= c_bit(i, j);
        for (int p = 0; p < pairs; ++p) terms.push_back(make_term(a_bit(i, 2*p), a_bit(i, 2*p+1), w));
    }
    for (int j = 0; j < n; ++j) {
        uint32_t w = 0; for (int i = 0; i < n; ++i) w |= c_bit(i, j);
        for (int p = 0; p < pairs; ++p) terms.push_back(make_term(b_bit(2*p, j), b_bit(2*p+1, j), w));
    }
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            for (int p = 0; p < pairs; ++p)
                terms.push_back(make_term(a_bit(i, 2*p) | b_bit(2*p+1, j), a_bit(i, 2*p+1) | b_bit(2*p, j), c_bit(i, j)));
            if (n % 2 == 1) terms.push_back(make_term(a_bit(i, n-1), b_bit(n-1, j), c_bit(i, j)));
        }
    return terms;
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
    int n = 3, target_k = 20, seconds = 90, threads = 16;
    std::string out_path = "", bil_out_path = "";
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--n" && i + 1 < argc) n = std::atoi(argv[++i]);
        else if (arg == "--target" && i + 1 < argc) target_k = std::atoi(argv[++i]);
        else if (arg == "--seconds" && i + 1 < argc) seconds = std::atoi(argv[++i]);
        else if (arg == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (arg == "--bil-out" && i + 1 < argc) bil_out_path = argv[++i];
    }

    Problem prob(n);
    auto gsu = seed_general_sharing_upper(n);
    auto sb = seed_schoolbook(n);
    auto wino = seed_winograd(n);
    std::vector<Term> s49, s56, ssym49;
    if (n == 4) {
        s49 = seed_strassen49();
        s56 = seed_block_strassen56();
        ssym49 = seed_block_strassen_sym49();
        if (!prob.verify(s49) || !prob.verify(s56) || !prob.verify(ssym49)) {
            std::cerr << "4x4 seed verification failed!\n"; return 1;
        }
    }

    std::atomic<int> global_best{(int)gsu.size()};
    std::atomic<int> best_bil{(n == 4) ? 56 : (n == 3 ? 27 : 8)};
    std::atomic<int> best_from_bil{(n == 4) ? 56 : (n == 3 ? 27 : 8)};
    std::atomic<uint64_t> total_steps{0};
    std::atomic<bool> stop_flag{false};

    std::mutex pool_mtx;
    std::vector<Term> best_terms = gsu;
    std::vector<std::vector<Term>> elite_pool;
    std::set<std::array<int, 9>> seen_fps;
    std::unordered_set<uint64_t> elite_hashes;
    elite_pool.push_back(gsu);
    elite_hashes.insert(hash_scheme(gsu));
    seen_fps.insert(get_fingerprint(n, gsu).canonical());

    std::vector<std::vector<Term>> bil_pool;
    std::unordered_set<uint64_t> bil_hashes;
    if (n == 4) {
        bil_pool.push_back(s56); bil_hashes.insert(hash_scheme(s56));
        bil_pool.push_back(s49); bil_hashes.insert(hash_scheme(s49));
    } else {
        bil_pool.push_back(sb); bil_hashes.insert(hash_scheme(sb));
    }

    auto t_start = std::chrono::steady_clock::now();

    auto register_scheme = [&](const std::vector<Term> &cur, int tid, const char *src_tag) {
        int cur_k = (int)cur.size();
        int gb = global_best.load(std::memory_order_relaxed);
        if (cur_k > gb) return;
        auto fp = get_fingerprint(n, cur);
        uint64_t h = hash_scheme(cur);
        std::lock_guard<std::mutex> lk(pool_mtx);
        if (cur_k < (int)best_terms.size()) {
            if (!prob.verify(cur)) { std::cerr << "BUG: verify failed!\n"; std::exit(2); }
            best_terms = cur;
            global_best.store(cur_k, std::memory_order_relaxed);
            elite_pool.clear(); elite_hashes.clear(); seen_fps.clear();
            elite_pool.push_back(cur); elite_hashes.insert(h); seen_fps.insert(fp.canonical());
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
            std::cout << "[NEW BEST! t=" << el << "s tid=" << tid << " src=" << src_tag
                      << "] n=" << n << " " << fp.str() << " VERIFIED!\n" << std::flush;
            if (!out_path.empty()) save_scheme_json(out_path, n, best_terms);
            if (cur_k < target_k) stop_flag.store(true);
        } else if (cur_k == (int)best_terms.size()) {
            bool is_new_fp = (seen_fps.find(fp.canonical()) == seen_fps.end());
            if ((is_new_fp || elite_pool.size() < 60) && elite_hashes.find(h) == elite_hashes.end()) {
                if (prob.verify(cur)) {
                    elite_pool.push_back(cur);
                    elite_hashes.insert(h);
                    if (is_new_fp) {
                        seen_fps.insert(fp.canonical());
                        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                        std::cout << "[NEW TOPOLOGY k=" << cur_k << " t=" << el << "s tid=" << tid << " src=" << src_tag
                                  << "] " << fp.str() << "\n" << std::flush;
                    }
                }
            }
        }
    };

    std::cout << "Starting v3 Alternating-Bivector Flip Graph: n=" << n
              << ", target<=" << target_k << ", threads=" << threads
              << ", time=" << seconds << "s\n";
    std::cout << "Seed GSU fingerprint: " << get_fingerprint(n, gsu).str() << "\n" << std::flush;

    auto worker = [&](int tid) {
        XorShift64 rng(0xfeedfacecafebeefULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL) ^
                       (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());

        while (!stop_flag.load(std::memory_order_relaxed)) {
            int role = tid % 4;
            if (role == 0) {
                // ROLE 0: Pure Kauers-Moosbauer Bilinear Descent (NO snap-back!) -> Alternating Attack!
                std::vector<Term> cur;
                {
                    std::lock_guard<std::mutex> lk(pool_mtx);
                    cur = bil_pool[rng.next_u32((uint32_t)bil_pool.size())];
                }
                int bil_target = (n == 4) ? 47 : (n == 3 ? 23 : 7);
                int local_b = (int)cur.size();
                int walk_len = (n == 4) ? 35000 : 8000;
                int no_imp = 0;
                int burn_left = 0;
                for (int s = 0; s < walk_len && !stop_flag.load(std::memory_order_relaxed); ++s) {
                    total_steps.fetch_add(1, std::memory_order_relaxed);
                    bool ok = do_random_flip(prob, cur, rng, true);
                    reduce_all(prob, cur, false, true);
                    if (burn_left > 0) {
                        burn_left--;
                    } else if ((s & 7) == 0 && (int)cur.size() > bil_target) {
                        // Only lookahead-reduce when NOT immediately undoing a recent plus-transition!
                        try_lookahead_reduce(prob, cur, rng, true);
                    }
                    int ck = (int)cur.size();
                    if (ck < local_b) {
                        local_b = ck; no_imp = 0;
                        if (ck <= best_bil.load(std::memory_order_relaxed)) {
                            std::lock_guard<std::mutex> lk(pool_mtx);
                            if (ck < best_bil.load()) {
                                best_bil.store(ck);
                                bil_pool.clear(); bil_hashes.clear();
                                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                                std::cout << "[BILINEAR BEST t=" << el << "s tid=" << tid << "] n=" << n << " bil_k=" << ck << "\n" << std::flush;
                                if (!bil_out_path.empty() && prob.verify(cur)) save_scheme_json(bil_out_path, n, cur);
                            }
                            uint64_t bh = hash_scheme(cur);
                            if (ck == best_bil.load() && bil_pool.size() < 80 && bil_hashes.insert(bh).second) {
                                bil_pool.push_back(cur);
                            }
                        }
                        if (ck <= bil_target && s > 1000) break;
                    } else no_imp++;

                    if (!ok || (no_imp > 400 && ck < local_b + 3)) {
                        do_plus_transition(prob, cur, rng, true);
                        burn_left = 60; // NO lookahead snap-back for 60 steps!
                        no_imp = 0;
                    }
                }
                // Now UNLOCK Alternating-Bivector + Cross-Anchor Quad moves from this low-rank bilinear scheme!
                int alt_best = (int)cur.size();
                int no_imp2 = 0, burn2 = 0;
                for (int s = 0; s < 35000 && !stop_flag.load(std::memory_order_relaxed); ++s) {
                    total_steps.fetch_add(1, std::memory_order_relaxed);
                    if ((s & 15) == 0) try_cross_anchor_quad(prob, cur, rng, false);
                    bool ok = do_random_flip(prob, cur, rng, false);
                    reduce_all(prob, cur, (s & 15) == 0, false);
                    if (burn2 > 0) burn2--;
                    else if ((s & 7) == 0) try_lookahead_reduce(prob, cur, rng, false);
                    int ck = (int)cur.size();
                    if (ck < alt_best) {
                        alt_best = ck; no_imp2 = 0;
                        if (ck < best_from_bil.load(std::memory_order_relaxed)) {
                            best_from_bil.store(ck);
                            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                            std::cout << "[BIL->ALT BEST t=" << el << "s tid=" << tid << "] n=" << n
                                      << " " << get_fingerprint(n, cur).str() << "\n" << std::flush;
                        }
                        register_scheme(cur, tid, "bil->alt");
                    } else no_imp2++;
                    if (!ok || (no_imp2 > 350 && ck < alt_best + 3)) {
                        do_plus_transition(prob, cur, rng, false);
                        burn2 = 40;
                        no_imp2 = 0;
                    }
                }
            } else if (role == 1 || role == 2) {
                // ROLE 1 & 2: Deep Elevation Walk from Elite Pool (NO snap-back during burn-in!)
                std::vector<Term> cur;
                {
                    std::lock_guard<std::mutex> lk(pool_mtx);
                    cur = elite_pool[rng.next_u32((uint32_t)elite_pool.size())];
                }
                uint64_t start_hash = hash_scheme(cur);
                int base_k = (int)cur.size();
                int climb = 1 + (int)rng.next_u32(4); // climb +1, +2, +3, or +4!
                for (int c = 0; c < climb; ++c) {
                    do_plus_transition(prob, cur, rng, false);
                    for (int f = 0; f < 8; ++f) do_random_flip(prob, cur, rng, false);
                }
                int burn_in = 200 + (int)rng.next_u32(1000);
                int max_cap = base_k + climb + 1;
                for (int s = 0; s < burn_in && !stop_flag.load(std::memory_order_relaxed); ++s) {
                    total_steps.fetch_add(1, std::memory_order_relaxed);
                    if ((s & 31) == 0) try_cross_anchor_quad(prob, cur, rng, false);
                    bool ok = do_random_flip(prob, cur, rng, false);
                    reduce_all(prob, cur, (s & 31) == 0, false);
                    if ((int)cur.size() <= base_k) {
                        if (hash_scheme(cur) != start_hash) register_scheme(cur, tid, "elev-burn");
                        if ((int)cur.size() < base_k) break;
                        do_plus_transition(prob, cur, rng, false);
                    }
                    if (!ok && (int)cur.size() < max_cap) do_plus_transition(prob, cur, rng, false);
                }
                // Cooling phase
                int cool_steps = 8000, no_imp = 0, local_min = (int)cur.size(), burn_c = 0;
                for (int s = 0; s < cool_steps && !stop_flag.load(std::memory_order_relaxed); ++s) {
                    total_steps.fetch_add(1, std::memory_order_relaxed);
                    if (burn_c > 0) burn_c--;
                    else if ((s & 3) == 0 && try_lookahead_reduce(prob, cur, rng, false)) {
                        if ((int)cur.size() <= global_best.load(std::memory_order_relaxed))
                            register_scheme(cur, tid, "elev-cool");
                        continue;
                    }
                    bool ok = do_random_flip(prob, cur, rng, false);
                    reduce_all(prob, cur, (s & 15) == 0, false);
                    int ck = (int)cur.size();
                    if (ck <= global_best.load(std::memory_order_relaxed)) register_scheme(cur, tid, "elev-cool");
                    if (ck < local_min) { local_min = ck; no_imp = 0; }
                    else no_imp++;
                    if (!ok || (no_imp > 400 && ck < base_k + 3)) {
                        do_plus_transition(prob, cur, rng, false);
                        burn_c = 40; no_imp = 0;
                    }
                }
            } else {
                // ROLE 3: Direct Alternating Descent from diverse non-GSU seeds (Winograd, Block-SymPair-49, Block-56, Schoolbook)
                std::vector<Term> cur;
                int pick = rng.next_u32(4);
                if (n == 4) {
                    if (pick == 0) cur = ssym49;
                    else if (pick == 1) cur = s56;
                    else if (pick == 2) cur = wino;
                    else cur = s49;
                } else {
                    if (pick < 2) cur = wino;
                    else cur = sb;
                }
                int local_min = (int)cur.size(), no_imp = 0, burn = 0;
                for (int s = 0; s < 35000 && !stop_flag.load(std::memory_order_relaxed); ++s) {
                    total_steps.fetch_add(1, std::memory_order_relaxed);
                    if ((s & 31) == 0) try_cross_anchor_quad(prob, cur, rng, false);
                    bool ok = do_random_flip(prob, cur, rng, false);
                    reduce_all(prob, cur, (s & 15) == 0, false);
                    if (burn > 0) burn--;
                    else if ((s & 7) == 0) try_lookahead_reduce(prob, cur, rng, false);
                    int ck = (int)cur.size();
                    if (ck < local_min) {
                        local_min = ck; no_imp = 0;
                        if (ck <= global_best.load(std::memory_order_relaxed)) register_scheme(cur, tid, "raw-alt");
                    } else no_imp++;
                    if (!ok || (no_imp > 350 && ck < local_min + 3)) {
                        do_plus_transition(prob, cur, rng, false);
                        burn = 40; no_imp = 0;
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
            std::lock_guard<std::mutex> lk(pool_mtx);
            std::cout << "[status t=" << (int)el << "s] n=" << n
                      << " best=" << global_best.load()
                      << " best_bil=" << best_bil.load()
                      << " best_bil->alt=" << best_from_bil.load()
                      << " topologies=" << seen_fps.size()
                      << " steps=" << total_steps.load() << "\n" << std::flush;
        }
    }
    for (auto &th : pool) th.join();
    std::cout << "DONE n=" << n << ": best=" << global_best.load()
              << " best_bil=" << best_bil.load()
              << " best_bil->alt=" << best_from_bil.load()
              << " topologies=" << seen_fps.size() << "\n";
    if (!prob.verify(best_terms)) { std::cerr << "FINAL VERIFY FAILED!\n"; return 1; }
    if (!out_path.empty()) save_scheme_json(out_path, n, best_terms);
    return 0;
}
