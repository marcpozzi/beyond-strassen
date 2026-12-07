#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>

// Exact 100%-exhaustive unrestricted single-column 35-plane oracle dichotomy:
//
// For a 2x2 matrix A = [[a, b], [c, d]] and vector x = (x0, x1) over F_2,
// given an ARBITRARY Boolean oracle of a 2-dimensional linear functional plane
// P = span(p(A), q(A)) (equivalently, all affine combinations of
// {1, a, b, c, d, x0, x1, p(A) & q(A)} are free):
//
//   - On the 18 planes of orbit O06 (rep (a, d)):             MC(Ax | oracle(P)) = 3.
//   - On ALL 17 remaining planes (O03: 3, O04: 3, O05: 9,
//     O07: 2):                                                MC(Ax | oracle(P)) = 4.
//
// Soundness of the exhaustive 3-gate check (arbitrary depth & nonlinear feedback):
//   Let B = span(1, a, b, c, d, x0, x1, p&q). Suppose a 3-gate circuit (G1, G2, G3)
//   computes both outputs o1 = ax0 ^ bx1 and o2 = cx0 ^ dx1.
//   1. After G2, G3 adds at most 1 dimension, so at least one nonzero combination
//      outs[t] in {o1, o2, o1^o2} lies in span(B, G1, G2).
//   2. We verify exhaustively that for EVERY reduced first gate G1 over B and EVERY t,
//      outs[t] is NOT in span(B, G1).
//   3. Hence G2 = outs[t] mod span(B, G1), so span(B, G1, G2) = span(B, G1, outs[t]).
//   4. Therefore a 3-gate circuit exists if and only if for some reduced G1 and some t,
//      1 gate over span(B, G1) can compute outs[t] AND 1 gate over span(B, G1, outs[t])
//      can compute the remaining output others[t].

namespace {

using u64 = uint64_t;

u64 var_tt(int bit) {
    u64 t = 0;
    for (int x = 0; x < 64; ++x) {
        if ((x >> bit) & 1) t |= (1ULL << x);
    }
    return t;
}

uint8_t mul2(uint8_t x, uint8_t y) {
    int x0 = (x >> 0) & 1, x1 = (x >> 1) & 1, x2 = (x >> 2) & 1, x3 = (x >> 3) & 1;
    int y0 = (y >> 0) & 1, y1 = (y >> 1) & 1, y2 = (y >> 2) & 1, y3 = (y >> 3) & 1;
    return static_cast<uint8_t>(
        ((x0 & y0) ^ (x1 & y2)) |
        (((x0 & y1) ^ (x1 & y3)) << 1) |
        (((x2 & y0) ^ (x3 & y2)) << 2) |
        (((x2 & y1) ^ (x3 & y3)) << 3));
}

int det2(uint8_t x) {
    return (((x >> 0) & 1) & ((x >> 3) & 1)) ^ (((x >> 1) & 1) & ((x >> 2) & 1));
}

// Canonical sorted triple (u, v, u^v) for a 2-plane of nonzero functionals in (F_2^4)*
std::array<uint8_t, 3> make_plane(uint8_t u, uint8_t v) {
    assert(u != 0 && v != 0 && u != v);
    std::array<uint8_t, 3> p = {u, v, static_cast<uint8_t>(u ^ v)};
    std::sort(p.begin(), p.end());
    return p;
}

uint8_t dual_lr(uint8_t L, uint8_t R, uint8_t f) {
    // Pullback functional A -> <f, L A R>
    uint8_t out = 0;
    for (int b = 0; b < 4; ++b) {
        uint8_t e = static_cast<uint8_t>(1u << b);
        uint8_t img = mul2(mul2(L, e), R);
        if (__builtin_parity(f & img) & 1) out |= static_cast<uint8_t>(1u << b);
    }
    return out;
}

struct Span64 {
    std::vector<u64> rref;
    bool add(u64 x) {
        for (u64 r : rref) {
            int p = 63 - __builtin_clzll(r);
            if ((x >> p) & 1) x ^= r;
        }
        if (!x) return false;
        int p = 63 - __builtin_clzll(x);
        for (u64& r : rref) {
            if ((r >> p) & 1) r ^= x;
        }
        rref.push_back(x);
        return true;
    }
    u64 reduce(u64 x) const {
        for (u64 r : rref) {
            int p = 63 - __builtin_clzll(r);
            if ((x >> p) & 1) x ^= r;
        }
        return x;
    }
    bool contains(u64 x) const { return reduce(x) == 0; }
};

bool can_finish_in_1_gate(const std::vector<u64>& basis, u64 target) {
    int k = static_cast<int>(basis.size());
    int sz = 1 << k;
    std::vector<u64> aff(sz, 0);
    for (int m = 1; m < sz; ++m) {
        int b = __builtin_ctz(m);
        aff[m] = aff[m ^ (1 << b)] ^ basis[b];
    }
    Span64 sp;
    for (u64 b : basis) sp.add(b);
    if (sp.contains(target)) return true;
    for (int i = 1; i < sz; ++i) {
        u64 u = aff[i];
        if (u == ~0ULL) continue;
        for (int j = i + 1; j < sz; ++j) {
            u64 v = aff[j];
            if (v == ~0ULL) continue;
            if (sp.contains((u & v) ^ target)) return true;
        }
    }
    return false;
}

struct OrbitSpec {
    std::string name;
    std::string label;
    uint8_t pmask;
    uint8_t qmask;
    int expected_size;
    int expected_mc;
};

int check_plane_mc(uint8_t pmask, uint8_t qmask, size_t& distinct_g1_out) {
    u64 v[6];
    for (int i = 0; i < 6; ++i) v[i] = var_tt(i);
    u64 p = 0, q = 0;
    for (int i = 0; i < 4; ++i) {
        if (pmask & (1u << i)) p ^= v[i];
        if (qmask & (1u << i)) q ^= v[i];
    }
    u64 pq = p & q;
    u64 o1 = (v[0] & v[4]) ^ (v[1] & v[5]);
    u64 o2 = (v[2] & v[4]) ^ (v[3] & v[5]);
    u64 outs[3] = {o1, o2, o1 ^ o2};
    u64 others[3] = {o2, o1, o1};

    std::vector<u64> base = {~0ULL, v[0], v[1], v[2], v[3], v[4], v[5], pq};
    const int sz = 1 << 8;
    std::vector<u64> aff0(sz, 0);
    for (int m = 1; m < sz; ++m) {
        int b = __builtin_ctz(m);
        aff0[m] = aff0[m ^ (1 << b)] ^ base[b];
    }
    Span64 sp0;
    for (u64 b : base) sp0.add(b);
    assert(sp0.rref.size() == 8);

    std::vector<u64> g1_list;
    g1_list.reserve(10000);
    for (int i = 1; i < sz; ++i) {
        if (aff0[i] == ~0ULL) continue;
        for (int j = i + 1; j < sz; ++j) {
            if (aff0[j] == ~0ULL) continue;
            u64 g = sp0.reduce(aff0[i] & aff0[j]);
            if (g) g1_list.push_back(g);
        }
    }
    std::sort(g1_list.begin(), g1_list.end());
    g1_list.erase(std::unique(g1_list.begin(), g1_list.end()), g1_list.end());
    distinct_g1_out = g1_list.size();

    // First assert that NO single gate G1 can put any outs[t] into span(base, G1)
    for (u64 g1 : g1_list) {
        Span64 sp1 = sp0;
        sp1.add(g1);
        for (int t = 0; t < 3; ++t) {
            assert(!sp1.contains(outs[t]));
        }
    }

    // Exhaustively test all 3-gate arbitrary-depth unrestricted circuits
    for (u64 g1 : g1_list) {
        std::vector<u64> b1 = base;
        b1.push_back(g1);
        for (int t = 0; t < 3; ++t) {
            if (can_finish_in_1_gate(b1, outs[t])) {
                std::vector<u64> b2 = b1;
                b2.push_back(outs[t]);
                if (can_finish_in_1_gate(b2, others[t])) {
                    return 3;
                }
            }
        }
    }
    return 4;
}

} // namespace

int main() {
    // 1. Classify all 35 2-planes of (F_2^4)* under GL_2 x GL_2
    std::vector<uint8_t> gl2;
    for (uint8_t m = 0; m < 16; ++m) {
        if (det2(m)) gl2.push_back(m);
    }
    assert(gl2.size() == 6);

    std::set<std::array<uint8_t, 3>> all_planes;
    for (uint8_t u = 1; u < 16; ++u) {
        for (uint8_t v = u + 1; v < 16; ++v) {
            all_planes.insert(make_plane(u, v));
        }
    }
    assert(all_planes.size() == 35);

    const std::vector<OrbitSpec> specs = {
        {"O06", "(a, d)",         1, 8, 18, 3},
        {"O03", "(c, d)",         4, 8,  3, 4},
        {"O04", "(b, d)",         2, 8,  3, 4},
        {"O05", "(c, a+d)",       4, 9,  9, 4},
        {"O07", "(b+c, a+b+d)",   6, 11, 2, 4},
    };

    std::set<std::array<uint8_t, 3>> covered;
    int total_mc3 = 0, total_mc4 = 0;

    std::cout << "# Exact 35-plane single-column oracle dichotomy: MC(A x | oracle(p(A), q(A)))\n";
    std::cout << "# Exhaustive over all reduced first gates and arbitrary-depth unrestricted 3-gate circuits.\n";

    for (const auto& s : specs) {
        std::set<std::array<uint8_t, 3>> orb;
        auto base_plane = make_plane(s.pmask, s.qmask);
        for (uint8_t L : gl2) {
            for (uint8_t R : gl2) {
                uint8_t np = dual_lr(L, R, base_plane[0]);
                uint8_t nq = dual_lr(L, R, base_plane[1]);
                orb.insert(make_plane(np, nq));
            }
        }
        assert(static_cast<int>(orb.size()) == s.expected_size);
        for (const auto& pl : orb) {
            assert(covered.insert(pl).second);
        }

        size_t distinct_g1 = 0;
        int mc = check_plane_mc(s.pmask, s.qmask, distinct_g1);
        assert(mc == s.expected_mc);
        if (mc == 3) total_mc3 += s.expected_size;
        else total_mc4 += s.expected_size;

        std::cout << s.name << " rep=" << s.label
                  << " planes=" << s.expected_size
                  << " distinct_G1=" << distinct_g1
                  << " exact_MC=" << mc << "\n";
    }

    assert(covered == all_planes);
    assert(total_mc3 == 18 && total_mc4 == 17);
    std::cout << "TOTAL planes=35 mc3=" << total_mc3 << " mc4=" << total_mc4 << "\n";
    return 0;
}
