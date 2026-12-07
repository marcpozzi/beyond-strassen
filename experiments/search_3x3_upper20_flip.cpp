// Ultra-fast multithreaded Alternating-Bivector Flip Graph engine over F_2
// Searches for depth-1 unrestricted XOR-AND circuits (alternating tensor decompositions
// sum_{t=1}^k (u_t ^ v_t) (x) w_t in Alt_{2n^2}(F_2) (x) F_2^{n^2})
// for binary n x n matrix multiplication (n = 2, 3, 4).
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread experiments/search_3x3_upper20_flip.cpp -o /tmp/flip_search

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

// All 10 complementary hyperbolic 2-plane pairs in F_2^4 for omega = e1^f1 + e2^f2
// Bits: 1=u1, 2=v1, 4=u2, 8=v2. Pair 0 is identity {1,2,4,8}.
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
    uint32_t p[3]; // sorted nonzero vectors of the 2-plane: p[0] < p[1] < p[2], p[0]^p[1]^p[2] == 0
    uint32_t w;    // nonzero output bitmask (n^2 bits)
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

// Returns shared vector x if planes intersect (and are not equal), or 0 if disjoint.
// Also sets yi, yj to a second vector in each plane.
static inline uint32_t planes_intersect(const uint32_t a[3], const uint32_t b[3], uint32_t &ya, uint32_t &yb) {
    for (int i = 0; i < 3; ++i) {
        uint32_t ai = a[i];
        if (ai == b[0]) { ya = a[i == 0 ? 1 : 0]; yb = b[1]; return ai; }
        if (ai == b[1]) { ya = a[i == 0 ? 1 : 0]; yb = b[0]; return ai; }
        if (ai == b[2]) { ya = a[i == 0 ? 1 : 0]; yb = b[0]; return ai; }
    }
    return 0;
}

// Fast exact verification of a scheme against n x n matrix multiplication
struct Problem {
    int n;
    int n_vars;   // 2*n*n (<= 32)
    int n_out;    // n*n (<= 16)
    int n_pairs;  // n_vars*(n_vars-1)/2 (<= 496)
    int n_words;  // ceil(n_pairs / 64) (<= 8)
    // Target skew matrices: target_rows[s][r] is bitmask of row r in slice s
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
            // Compute u v^T ^ v u^T rows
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
        for (int s = 0; s < n_out; ++s) {
            for (int r = 0; r < n_vars; ++r) {
                if (acc[s][r] != target_rows[s][r]) return false;
            }
        }
        return true;
    }

    // Build packed bivector bitset (up to 8 uint64_t words) for linear dependence check
    inline void bivector_bits(uint32_t u, uint32_t v, uint64_t out[8]) const {
        for (int w = 0; w < n_words; ++w) out[w] = 0;
        int bit = 0;
        for (int i = 0; i < n_vars; ++i) {
            uint32_t row = 0;
            if ((u >> i) & 1u) row ^= v;
            if ((v >> i) & 1u) row ^= u;
            row >>= (i + 1);
            int cnt = n_vars - 1 - i;
            // Insert cnt bits of row starting at position `bit`
            int word = bit >> 6;
            int shift = bit & 63;
            out[word] |= ((uint64_t)row << shift);
            if (shift + cnt > 64) {
                out[word + 1] |= ((uint64_t)row >> (64 - shift));
            }
            bit += cnt;
        }
    }
};

// Symplectic Gram-Schmidt decomposition of an alternating matrix rows[0..n_vars-1]
// into minimal number of rank-2 bivectors (u, v).
static void decompose_alt_matrix(uint32_t rows[32], int n_vars, std::vector<std::pair<uint32_t, uint32_t>> &out) {
    out.clear();
    for (int i = 0; i < n_vars; ++i) {
        if (rows[i] == 0) continue;
        int j = __builtin_ctz(rows[i]);
        uint32_t a = rows[i];
        uint32_t b = rows[j];
        out.push_back({a, b});
        // Subtract a ^ b = a b^T ^ b a^T from rows
        uint32_t mask = a | b;
        while (mask) {
            int r = __builtin_ctz(mask);
            mask &= mask - 1;
            if ((a >> r) & 1u) rows[r] ^= b;
            if ((b >> r) & 1u) rows[r] ^= a;
        }
    }
}

// Check if bivectors in `terms` are linearly dependent over F_2 (works up to 64 terms).
// If dependent, eliminates one term and returns true.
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
            if (v[w]) {
                pw = w;
                pb = __builtin_ctzll(v[w]);
                break;
            }
        }
        if (pw == -1) {
            // Linear dependence found! d is the mask of terms summing to 0.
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

// Exhaustively apply all immediate reductions (degenerate, same-plane, same-w intersection,
// same-w group skew-rank, and optionally global linear dependence).
static bool reduce_all(const Problem &prob, std::vector<Term> &terms, bool check_lindep = true) {
    bool any_reduced = false;
    bool changed = true;
    while (changed) {
        changed = false;
        // 1. Remove zero/degenerate terms
        for (int i = (int)terms.size() - 1; i >= 0; --i) {
            if (terms[i].w == 0 || terms[i].p[0] == 0) {
                terms.erase(terms.begin() + i);
                changed = true; any_reduced = true;
            }
        }
        int k = (int)terms.size();
        // 2. Pairwise same-plane or (same-w & intersecting-plane)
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
                        Term merged = make_term(x, yi ^ yj, terms[i].w);
                        terms[i] = merged;
                        terms.erase(terms.begin() + j);
                        changed = true; any_reduced = true;
                        break;
                    }
                }
            }
        }
        if (changed) continue;

        // 3. Group-same-w skew-rank reduction (for groups of size >= 3)
        k = (int)terms.size();
        std::vector<uint8_t> visited(k, 0);
        for (int i = 0; i < k && !changed; ++i) {
            if (visited[i]) continue;
            std::vector<int> grp;
            grp.push_back(i);
            visited[i] = 1;
            for (int j = i + 1; j < k; ++j) {
                if (!visited[j] && terms[j].w == terms[i].w) {
                    grp.push_back(j);
                    visited[j] = 1;
                }
            }
            if ((int)grp.size() >= 3) {
                uint32_t rows[32] = {};
                for (int idx : grp) {
                    uint32_t u = terms[idx].p[0], v = terms[idx].p[1];
                    for (int r = 0; r < prob.n_vars; ++r) {
                        if ((u >> r) & 1u) rows[r] ^= v;
                        if ((v >> r) & 1u) rows[r] ^= u;
                    }
                }
                std::vector<std::pair<uint32_t, uint32_t>> decomp;
                decompose_alt_matrix(rows, prob.n_vars, decomp);
                if (decomp.size() < grp.size()) {
                    uint32_t wval = terms[i].w;
                    // Erase in reverse index order
                    for (int g = (int)grp.size() - 1; g >= 0; --g) {
                        terms.erase(terms.begin() + grp[g]);
                    }
                    for (auto &uv : decomp) {
                        terms.push_back(make_term(uv.first, uv.second, wval));
                    }
                    changed = true; any_reduced = true;
                }
            }
        }
        if (changed) continue;

        // 4. Global linear dependence of bivectors
        if (check_lindep && reduce_linear_dependence(prob, terms)) {
            changed = true; any_reduced = true;
        }
    }
    return any_reduced;
}

// 1-step lookahead reduction: checks if ANY single Type-I or Type-II flip creates an immediate reduction!
static bool try_lookahead_reduce(const Problem &prob, std::vector<Term> &terms) {
    int k = (int)terms.size();
    // Check Type-I flips
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            uint32_t yi, yj;
            uint32_t x = planes_intersect(terms[i].p, terms[j].p, yi, yj);
            if (!x) continue;
            uint32_t np[3];
            if (!make_plane(x, yi ^ yj, np)) continue;
            uint32_t nw = terms[i].w ^ terms[j].w;
            // Check both choices A and B
            // Choice A: (p_i, nw) and (np, w_j)
            // Choice B: (np, w_i) and (p_j, nw)
            for (int choice = 0; choice < 2; ++choice) {
                const uint32_t *pa = (choice == 0) ? terms[i].p : np;
                uint32_t wa = (choice == 0) ? nw : terms[i].w;
                const uint32_t *pb = (choice == 0) ? np : terms[j].p;
                uint32_t wb = (choice == 0) ? terms[j].w : nw;
                bool hit = false;
                for (int m = 0; m < k; ++m) {
                    if (m == i || m == j) continue;
                    if (planes_equal(np, terms[m].p)) { hit = true; break; }
                    uint32_t dummy1, dummy2;
                    if (terms[m].w == wa && planes_intersect(pa, terms[m].p, dummy1, dummy2)) { hit = true; break; }
                    if (terms[m].w == wb && planes_intersect(pb, terms[m].p, dummy1, dummy2)) { hit = true; break; }
                }
                if (hit) {
                    Term ta, tb;
                    memcpy(ta.p, pa, 12); ta.w = wa;
                    memcpy(tb.p, pb, 12); tb.w = wb;
                    terms[i] = ta;
                    terms[j] = tb;
                    reduce_all(prob, terms, true);
                    return true;
                }
            }
        }
    }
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
    return false;
}

// Execute one random rank-preserving flip (Type-I or Type-II).
// If bilinear_only=true, only flips keeping A-vectors and B-vectors separated (pure A x B terms).
static bool do_random_flip(const Problem &prob, std::vector<Term> &terms, XorShift64 &rng, bool bilinear_only) {
    struct Move {
        uint8_t type; // 1 = Type-I, 2 = Type-II
        uint8_t i, j;
        uint8_t variant;
        uint32_t x, yi, yj;
    };
    static thread_local std::vector<Move> moves;
    moves.clear();
    int k = (int)terms.size();
    uint32_t a_mask = (1u << (prob.n * prob.n)) - 1u;
    uint32_t b_mask = a_mask << (prob.n * prob.n);

    auto is_pure_ab = [&](uint32_t u, uint32_t v) -> bool {
        bool uA = (u & b_mask) == 0;
        bool uB = (u & a_mask) == 0;
        bool vA = (v & b_mask) == 0;
        bool vB = (v & a_mask) == 0;
        return (uA && vB) || (uB && vA);
    };

    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            uint32_t yi, yj;
            uint32_t x = planes_intersect(terms[i].p, terms[j].p, yi, yj);
            if (x) {
                if (bilinear_only) {
                    // Only allow if x is pure A or pure B and yi^yj is on the opposite side
                    bool xA = (x & b_mask) == 0;
                    bool xB = (x & a_mask) == 0;
                    if (!xA && !xB) continue;
                    // pick pure representatives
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
                    // Weight Type-II slightly less than 9x to balance Type-I and Type-II
                    uint8_t sp = (uint8_t)(1 + rng.next_u32(9));
                    moves.push_back({2, (uint8_t)i, (uint8_t)j, sp, 0, 0, 0});
                    uint8_t sp2 = (uint8_t)(1 + rng.next_u32(9));
                    if (sp2 != sp) moves.push_back({2, (uint8_t)i, (uint8_t)j, sp2, 0, 0, 0});
                } else {
                    // In bilinear mode, equal-w flip is standard (a1^a2, b1) + (a2, b1^b2)
                    uint32_t a1 = 0, b1 = 0, a2 = 0, b2 = 0;
                    for (int t = 0; t < 3; ++t) {
                        if ((terms[i].p[t] & b_mask) == 0) a1 = terms[i].p[t];
                        else if ((terms[i].p[t] & a_mask) == 0) b1 = terms[i].p[t];
                        if ((terms[j].p[t] & b_mask) == 0) a2 = terms[j].p[t];
                        else if ((terms[j].p[t] & a_mask) == 0) b2 = terms[j].p[t];
                    }
                    if (a1 && b1 && a2 && b2 && is_pure_ab(a1 ^ a2, b1)) {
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
        // Bilinear same-w flip: a1*b1 + a2*b2 = (a1^a2)*b1 + a2*(b1^b2) or a1*(b1^b2) + (a1^a2)*b2
        uint32_t a1 = m.x, b1 = m.yi, a2 = m.yj, b2 = 0;
        for (int t = 0; t < 3; ++t) {
            if ((terms[m.j].p[t] & a_mask) == 0) b2 = terms[m.j].p[t];
        }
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

// Smart Plus-Transitions (k -> k+1) that cannot be immediately undone by reduce_all
static bool do_plus_transition(const Problem &prob, std::vector<Term> &terms, XorShift64 &rng, bool bilinear_only) {
    int k = (int)terms.size();
    if (k < 2) return false;
    uint32_t a_mask = (1u << (prob.n * prob.n)) - 1u;
    uint32_t b_mask = a_mask << (prob.n * prob.n);

    if (bilinear_only) {
        // Bilinear KM plus-transition: pick two terms with distinct a, b, w
        for (int tries = 0; tries < 30; ++tries) {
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
            // a1*b1*w1 + a2*b2*w2 = a1*b1*(w1^w2) + a1*(b1^b2)*w2 + (a1^a2)*b2*w2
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
        // Mode 0: Targeted w-split + immediate Type-II symplectic swap!
        // Split (P_i, w_i) into (P_i, w_j) + (P_i, w_i ^ w_j), then symp-swap (P_i, w_j) with (P_j, w_j)!
        for (int tries = 0; tries < 20; ++tries) {
            int i = rng.next_u32(k);
            int j = rng.next_u32(k - 1);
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
            // Original terms[i] becomes (P_i, wi ^ wj)
            Term extra = terms[i];
            extra.w = wi ^ wj;
            memcpy(terms[i].p, p1, 12); terms[i].w = wj;
            memcpy(terms[j].p, p2, 12); terms[j].w = wj;
            terms.push_back(extra);
            return true;
        }
    } else if (mode == 1) {
        // Mode 1: Targeted vector-split + immediate Type-I flip!
        // Take (u^v) (x) w_i and vector x in P_j (x not in P_i):
        // (u^v)(x)w_i = (u^x)(x)w_i + (u^(v^x))(x)w_i
        // Then Type-I flip (u^x)(x)w_i with (x^y_j)(x)w_j!
        for (int tries = 0; tries < 20; ++tries) {
            int i = rng.next_u32(k);
            int j = rng.next_u32(k - 1);
            if (j >= i) j++;
            if (terms[i].w == terms[j].w) continue;
            int ui_idx = rng.next_u32(3);
            int vi_idx = (ui_idx + 1) % 3;
            uint32_t u = terms[i].p[ui_idx];
            uint32_t v = terms[i].p[vi_idx];
            int x_idx = rng.next_u32(3);
            int yj_idx = (x_idx + 1) % 3;
            uint32_t x = terms[j].p[x_idx];
            uint32_t yj = terms[j].p[yj_idx];
            if (x == terms[i].p[0] || x == terms[i].p[1] || x == terms[i].p[2]) continue;
            uint32_t wi = terms[i].w, wj = terms[j].w;
            // (u^x)(x)wi + (x^yj)(x)wj -> either (u^x)(x)(wi^wj) + (x^(u^yj))(x)wj
            //                             or     (x^(u^yj))(x)wi + (x^yj)(x)(wi^wj)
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
            terms[i] = t_keep;
            terms[j] = t1;
            terms.push_back(t2);
            return true;
        }
    }
    // Mode 2 (fallback): KM 2-to-3 alternating plus-transition + random symp swap on the two w_j terms!
    for (int tries = 0; tries < 20; ++tries) {
        int i = rng.next_u32(k);
        int j = rng.next_u32(k - 1);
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
        terms[i] = t1;
        terms[j] = t2;
        terms.push_back(t3);
        return true;
    }
    return false;
}

// ============================================================
// Seed generators
// ============================================================

static std::vector<Term> seed_general_sharing_upper(int n) {
    std::vector<Term> terms;
    auto a_bit = [&](int i, int j) { return 1u << (i * n + j); };
    auto b_bit = [&](int i, int j) { return 1u << (n * n + i * n + j); };
    auto c_bit = [&](int i, int j) { return 1u << (i * n + j); };

    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            uint32_t w = 0;
            for (int c = 0; c < n; ++c) w |= c_bit(i, c) | c_bit(j, c);
            terms.push_back(make_term(a_bit(i, j), a_bit(j, i), w));
        }
    }
    for (int c = 0; c < n; ++c) {
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                uint32_t u = a_bit(i, j) | b_bit(i, c);
                uint32_t v = a_bit(j, i) | b_bit(j, c);
                uint32_t w = c_bit(i, c) | c_bit(j, c);
                terms.push_back(make_term(u, v, w));
            }
        }
        for (int i = 0; i < n; ++i) {
            uint32_t u = a_bit(i, i);
            for (int j = 0; j < n; ++j) {
                if (j != i) u ^= a_bit(j, i) ^ b_bit(j, c);
            }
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
        int r = (blk / 2) * 2 + (inn / 2);
        int c = (blk % 2) * 2 + (inn % 2);
        return r * 4 + c;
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

// Winograd 1968 scheme for even n (n=2: 8, n=4: 48) or odd n (n=3: 24)
static std::vector<Term> seed_winograd(int n) {
    std::vector<Term> terms;
    auto a_bit = [&](int i, int j) { return 1u << (i * n + j); };
    auto b_bit = [&](int i, int j) { return 1u << (n * n + i * n + j); };
    auto c_bit = [&](int i, int j) { return 1u << (i * n + j); };
    int pairs = n / 2;
    // Row factors of A
    for (int i = 0; i < n; ++i) {
        uint32_t w = 0;
        for (int j = 0; j < n; ++j) w |= c_bit(i, j);
        for (int p = 0; p < pairs; ++p) {
            terms.push_back(make_term(a_bit(i, 2*p), a_bit(i, 2*p+1), w));
        }
    }
    // Col factors of B
    for (int j = 0; j < n; ++j) {
        uint32_t w = 0;
        for (int i = 0; i < n; ++i) w |= c_bit(i, j);
        for (int p = 0; p < pairs; ++p) {
            terms.push_back(make_term(b_bit(2*p, j), b_bit(2*p+1, j), w));
        }
    }
    // Main mixed products
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            for (int p = 0; p < pairs; ++p) {
                uint32_t u = a_bit(i, 2*p) | b_bit(2*p+1, j);
                uint32_t v = a_bit(i, 2*p+1) | b_bit(2*p, j);
                terms.push_back(make_term(u, v, c_bit(i, j)));
            }
            if (n % 2 == 1) {
                terms.push_back(make_term(a_bit(i, n-1), b_bit(n-1, j), c_bit(i, j)));
            }
        }
    }
    return terms;
}

// Random GL(n, F_2)^3 + transpose symmetry applied to a seed!
// Wait: A -> P A Q, B -> Q^{-1} B R, C -> P C R (or transpose A->B^T, B->A^T, C->C^T).
// Actually we apply the inverse transform on variables so the circuit still computes C = A*B!
static void random_invertible_matrix(int n, XorShift64 &rng, uint8_t M[4][4], uint8_t Minv[4][4]) {
    // Generate random invertible n x n matrix over F_2 by random row operations on I
    memset(M, 0, 16);
    memset(Minv, 0, 16);
    for (int i = 0; i < n; ++i) { M[i][i] = 1; Minv[i][i] = 1; }
    for (int step = 0; step < 30; ++step) {
        int r1 = rng.next_u32(n);
        int r2 = rng.next_u32(n - 1);
        if (r2 >= r1) r2++;
        // M: row r1 ^= row r2; Minv: col r2 ^= col r1 (wait: E*M -> Minv*E^{-1}, E^{-1}=E)
        for (int c = 0; c < n; ++c) M[r1][c] ^= M[r2][c];
        for (int r = 0; r < n; ++r) Minv[r][r2] ^= Minv[r][r1];
    }
}

static std::vector<Term> apply_symmetry(int n, const std::vector<Term> &src, XorShift64 &rng) {
    uint8_t P[4][4], Pinv[4][4], Q[4][4], Qinv[4][4], R[4][4], Rinv[4][4];
    random_invertible_matrix(n, rng, P, Pinv);
    random_invertible_matrix(n, rng, Q, Qinv);
    random_invertible_matrix(n, rng, R, Rinv);
    bool do_transpose = (rng.next_u32(2) == 1);

    // If A' = P A Q, B' = Q^{-1} B R, then A' B' = P (A B) R, so A B = P^{-1} (A' B') R^{-1}.
    // For any linear form u on (A', B'), substitute A'_{ab} = sum P_{ai} Q_{jb} A_{ij},
    // B'_{ab} = sum Qinv_{ai} R_{jb} B_{ij}.
    // Wait: let's precompute map from variable bit in (A', B') to mask of original (A, B),
    // and map from output bit of C' = A' B' to mask of original C = P^{-1} C' R^{-1}!
    uint32_t var_map[32] = {};
    for (int a = 0; a < n; ++a) {
        for (int b = 0; b < n; ++b) {
            uint32_t ma = 0, mb = 0;
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    if (P[a][i] & Q[j][b]) ma |= (1u << (i * n + j));
                    if (Qinv[a][i] & R[j][b]) mb |= (1u << (n * n + i * n + j));
                }
            }
            var_map[a * n + b] = ma;
            var_map[n * n + a * n + b] = mb;
        }
    }
    uint32_t out_map[16] = {};
    for (int a = 0; a < n; ++a) {
        for (int b = 0; b < n; ++b) {
            uint32_t mc = 0;
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    if (Pinv[i][a] & Rinv[b][j]) mc |= (1u << (i * n + j));
                }
            }
            out_map[a * n + b] = mc;
        }
    }

    std::vector<Term> res;
    res.reserve(src.size());
    for (const auto &t : src) {
        uint32_t u = 0, v = 0, w = 0;
        for (int k = 0; k < 2 * n * n; ++k) {
            if ((t.p[0] >> k) & 1u) u ^= var_map[k];
            if ((t.p[1] >> k) & 1u) v ^= var_map[k];
        }
        for (int s = 0; s < n * n; ++s) {
            if ((t.w >> s) & 1u) w ^= out_map[s];
        }
        if (do_transpose) {
            // Swap A_{ij} <-> B_{ji}, C_{ij} -> C_{ji}
            auto swap_var = [&](uint32_t x) {
                uint32_t y = 0;
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j) {
                        if ((x >> (i * n + j)) & 1u) y |= (1u << (n * n + j * n + i));
                        if ((x >> (n * n + i * n + j)) & 1u) y |= (1u << (j * n + i));
                    }
                return y;
            };
            auto tr_out = [&](uint32_t x) {
                uint32_t y = 0;
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j)
                        if ((x >> (i * n + j)) & 1u) y |= (1u << (j * n + i));
                return y;
            };
            u = swap_var(u);
            v = swap_var(v);
            w = tr_out(w);
        }
        res.push_back(make_term(u, v, w));
    }
    return res;
}

static void save_scheme_json(const std::string &path, int n, const std::vector<Term> &terms) {
    std::ofstream ofs(path);
    ofs << "{\n";
    ofs << "  \"n\": " << n << ",\n";
    ofs << "  \"num_gates\": " << terms.size() << ",\n";
    ofs << "  \"gates\": [\n";
    for (size_t i = 0; i < terms.size(); ++i) {
        ofs << "    {\"u\": " << terms[i].p[0] << ", \"v\": " << terms[i].p[1] << ", \"w\": " << terms[i].w << "}";
        if (i + 1 < terms.size()) ofs << ",";
        ofs << "\n";
    }
    ofs << "  ]\n";
    ofs << "}\n";
}

int main(int argc, char **argv) {
    int n = 3;
    int target_k = 20;
    int seconds = 60;
    int threads = 16;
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
    if (!prob.verify(gsu)) { std::cerr << "GSU seed verification FAILED!\n"; return 1; }
    if (!prob.verify(sb)) { std::cerr << "Schoolbook seed verification FAILED!\n"; return 1; }
    if (!prob.verify(wino)) { std::cerr << "Winograd seed verification FAILED!\n"; return 1; }

    std::vector<std::vector<Term>> base_seeds;
    base_seeds.push_back(gsu);
    base_seeds.push_back(wino);
    base_seeds.push_back(sb);
    if (n == 4) {
        auto s49 = seed_strassen49();
        if (!prob.verify(s49)) { std::cerr << "Strassen-49 seed verification FAILED!\n"; return 1; }
        base_seeds.push_back(s49);
    }

    // Verify symmetry transform
    {
        XorShift64 test_rng(12345);
        auto sym_test = apply_symmetry(n, gsu, test_rng);
        if (!prob.verify(sym_test)) { std::cerr << "Symmetry verification FAILED!\n"; return 1; }
    }

    std::cout << "Starting Alternating-Bivector Flip Graph Search: n=" << n
              << ", target<=" << target_k << ", threads=" << threads
              << ", time=" << seconds << "s\n" << std::flush;

    std::atomic<int> global_best{(int)gsu.size()};
    std::atomic<uint64_t> total_steps{0};
    std::atomic<uint64_t> total_restarts{0};
    std::atomic<bool> stop_flag{false};
    std::mutex best_mtx;
    std::vector<Term> best_terms = gsu;

    auto t_start = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        XorShift64 rng(0x123456789abcdef0ULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL) ^
                       (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());

        while (!stop_flag.load(std::memory_order_relaxed)) {
            total_restarts.fetch_add(1, std::memory_order_relaxed);
            // Pick a starting strategy per restart
            std::vector<Term> cur;
            int strat = (tid + (int)rng.next_u32(100)) % 6;
            bool bil_warmup = false;
            if (strat == 0 || strat == 1) {
                // Start from current global best (with random symmetry!)
                {
                    std::lock_guard<std::mutex> lk(best_mtx);
                    cur = best_terms;
                }
                if (rng.next_u32(3) != 0) cur = apply_symmetry(n, cur, rng);
            } else if (strat == 2) {
                cur = apply_symmetry(n, base_seeds[0], rng); // GSU
            } else if (strat == 3 && n == 4) {
                cur = apply_symmetry(n, base_seeds.back(), rng); // Strassen-49
                bil_warmup = (rng.next_u32(2) == 0);
            } else if (strat == 4) {
                cur = apply_symmetry(n, base_seeds[1], rng); // Winograd
            } else {
                cur = apply_symmetry(n, base_seeds[2], rng); // Schoolbook
                bil_warmup = (rng.next_u32(2) == 0);
            }

            // Optional bilinear warmup (quickly drops 49->47 or 27->23!)
            if (bil_warmup) {
                int bil_steps = (n == 4) ? 8000 : 3000;
                int bil_cap = (int)cur.size() + 2;
                int no_imp = 0;
                for (int s = 0; s < bil_steps && !stop_flag.load(std::memory_order_relaxed); ++s) {
                    bool ok = do_random_flip(prob, cur, rng, true);
                    reduce_all(prob, cur, false);
                    if (try_lookahead_reduce(prob, cur)) no_imp = 0;
                    else no_imp++;
                    if (!ok || (no_imp > 150 && (int)cur.size() < bil_cap)) {
                        do_plus_transition(prob, cur, rng, true);
                        no_imp = 0;
                    }
                    if ((n == 3 && (int)cur.size() <= 23) || (n == 4 && (int)cur.size() <= 47)) break;
                }
            }

            // Main Alternating-Bivector Flip Graph walk!
            int max_steps = (n == 4) ? 25000 : 40000;
            int plus_cap_delta = 1 + (int)rng.next_u32(3); // +1, +2, or +3 above local best
            int local_best = (int)cur.size();
            int steps_since_imp = 0;
            int plus_interval = 40 + (int)rng.next_u32(200);

            for (int step = 0; step < max_steps && !stop_flag.load(std::memory_order_relaxed); ++step) {
                total_steps.fetch_add(1, std::memory_order_relaxed);
                int cur_k = (int)cur.size();

                // Record global improvement!
                if (cur_k < global_best.load(std::memory_order_relaxed)) {
                    if (prob.verify(cur)) {
                        std::lock_guard<std::mutex> lk(best_mtx);
                        if (cur_k < (int)best_terms.size()) {
                            best_terms = cur;
                            global_best.store(cur_k, std::memory_order_relaxed);
                            auto now = std::chrono::steady_clock::now();
                            double el = std::chrono::duration<double>(now - t_start).count();
                            std::cout << "[NEW BEST! t=" << el << "s, tid=" << tid << "] n=" << n
                                      << " k=" << cur_k << " (VERIFIED!)\n" << std::flush;
                            if (!out_path.empty()) save_scheme_json(out_path, n, best_terms);
                            if (cur_k <= target_k) {
                                // Keep going a bit? No, save immediately; if way below target keep pushing!
                                if (cur_k < target_k) stop_flag.store(true);
                            }
                        }
                    } else {
                        std::cerr << "BUG: verification failed inside worker!\n";
                        std::exit(2);
                    }
                }
                if (cur_k < local_best) {
                    local_best = cur_k;
                    steps_since_imp = 0;
                } else {
                    steps_since_imp++;
                }

                // Try lookahead reduction periodically (or whenever k <= global_best + 2)
                if ((step & 7) == 0 || cur_k <= global_best.load(std::memory_order_relaxed) + 2) {
                    if (try_lookahead_reduce(prob, cur)) {
                        continue;
                    }
                }

                // Periodic global linear dependence check
                if ((step & 31) == 0) {
                    if (reduce_all(prob, cur, true)) continue;
                }

                // Decide between rank-preserving flip and plus-transition
                int cap = std::min(global_best.load(std::memory_order_relaxed) + plus_cap_delta, (n == 4 ? 54 : 26));
                bool flipped = do_random_flip(prob, cur, rng, false);
                if (flipped) {
                    reduce_all(prob, cur, (step & 15) == 0);
                }

                if (!flipped || (steps_since_imp > 0 && (steps_since_imp % plus_interval) == 0)) {
                    if ((int)cur.size() < cap) {
                        do_plus_transition(prob, cur, rng, false);
                        reduce_all(prob, cur, false);
                    } else if (!flipped) {
                        // Stuck at cap with no flips -> restart from local/global best!
                        break;
                    }
                }
            }
        }
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);

    while (!stop_flag.load()) {
        std::this_thread::sleep_for(std::chrono::seconds(2));
        auto now = std::chrono::steady_clock::now();
        double el = std::chrono::duration<double>(now - t_start).count();
        if (el >= seconds) {
            stop_flag.store(true);
            break;
        }
        if (((int)el) % 10 == 0 && (int)el > 0) {
            std::cout << "[status t=" << (int)el << "s] best=" << global_best.load()
                      << ", steps=" << total_steps.load()
                      << ", restarts=" << total_restarts.load() << "\n" << std::flush;
        }
    }

    for (auto &th : pool) th.join();

    std::cout << "DONE. Final best for n=" << n << ": k=" << global_best.load()
              << " (steps=" << total_steps.load() << ", restarts=" << total_restarts.load() << ")\n";
    if (!prob.verify(best_terms)) {
        std::cerr << "FINAL VERIFICATION FAILED!\n";
        return 1;
    }
    if (!out_path.empty()) save_scheme_json(out_path, n, best_terms);
    return 0;
}
