#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

// Exact exhaustive verification of the depth-1 / degree-<=2-gate coupled-column
// pregate obstruction for 2x2 binary matrix multiplication AB with one free
// matrix-only quadratic pregate H = p(A)q(A).
//
// Mathematical equivalence:
//   Over F_2, the homogeneous degree-2 part of any product of two affine forms
//   in the 8 inputs (a,b,c,d, e,f,g,h) is a rank-1 alternating form u ^ v in
//   Lambda^2(F_2^8) (dim = C(8,2) = 28). There are exactly
//     (2^8 - 1)(2^8 - 2) / 6 = 10,795
//   distinct nonzero rank-1 alternating forms in Lambda^2(F_2^8).
//
//   Given one matrix-only pregate H = p(A)q(A) (there are exactly
//   (2^4 - 1)(2^4 - 2) / 6 = 35 distinct nonzero rank-1 forms on A = (a,b,c,d),
//   in 1-to-1 correspondence with the 35 two-dimensional subspaces
//   L = {p, q}^perp <= M_2(F_2)), a 6-AND circuit whose gates all have algebraic
//   degree <= 2 in (A, B) (in particular, any depth-1 / multiplicative-depth-1
//   circuit after H, with arbitrary column coupling across B) can compute AB
//   using H iff there exists lambda in F_2^4 such that the 4-dimensional
//   subspace Q(lambda) = span((AB)_i + lambda_i H : i=0..3) <= Lambda^2(F_2^8)
//   is contained in the span of at most 6 rank-1 alternating forms.
//   (Moreover, by Obuchi's Lemma F, every 6-AND circuit over F_2 for a quadratic
//   target of quadratic rank > 6 must either use a degree >= 3 gate or fail;
//   in particular this rules out all bilinear and all depth-1 / degree-<=2-gate
//   6-AND circuits.)
//
// Exact subspace-quotient test:
//   Let Q <= Lambda^2(F_2^8) have dim(Q) = 4, and partition all 10,795 rank-1
//   forms into cosets S_x = {R : R mod Q = x}. A 6-element rank-1 spanning set
//   R_1,...,R_6 with Q <= V = span(R_1,...,R_6) satisfies dim(V/Q) <= 2, so
//   {R_1,...,R_6} lies inside P = union_{z in Pi} S_z for some subspace
//   Pi <= (Lambda^2 / Q) of dimension d in {0, 1, 2}. Conversely, since every
//   element of P lies in Q + Pi (which has dim = 4 + d <= 6), Q <= span(P)
//   immediately yields <= 6 rank-1 forms spanning Q.
//   When d = 2 and |S_0| <= 2, any valid Pi = {0, x, y, x^y} has |P| >= 6,
//   forcing max(|S_x|, |S_y|, |S_{x^y}|) >= 2 (since 2 + 1 + 1 + 1 = 5 < 6).

namespace {

int pair_bit[8][8];

void init_pair_bit() {
    int idx = 0;
    for (int i = 0; i < 8; ++i)
        for (int j = i + 1; j < 8; ++j)
            pair_bit[i][j] = pair_bit[j][i] = idx++;
}

uint32_t wedge(int u, int v) {
    uint32_t m = 0;
    for (int i = 0; i < 8; ++i) {
        int ui = (u >> i) & 1, vi = (v >> i) & 1;
        if (!ui && !vi) continue;
        for (int j = i + 1; j < 8; ++j) {
            int uj = (u >> j) & 1, vj = (v >> j) & 1;
            if ((ui & vj) ^ (uj & vi)) m |= (1u << pair_bit[i][j]);
        }
    }
    return m;
}

struct Basis28 {
    uint32_t rows[28]{};
    int dim = 0;

    uint32_t reduce(uint32_t x) const {
        for (int i = 27; i >= 0; --i)
            if (x & (1u << i)) x ^= rows[i];
        return x;
    }

    bool add(uint32_t x) {
        x = reduce(x);
        if (!x) return false;
        int p = 31 - __builtin_clz(x);
        for (int i = 0; i < 28; ++i)
            if (rows[i] & (1u << p)) rows[i] ^= x;
        rows[p] = x;
        ++dim;
        return true;
    }
};

std::vector<uint32_t> rank1_forms;

void init_rank1() {
    std::vector<uint32_t> all;
    all.reserve(11000);
    for (int u = 1; u < 256; ++u) {
        for (int v = u + 1; v < 256; ++v) {
            uint32_t w = wedge(u, v);
            if (w) all.push_back(w);
        }
    }
    std::sort(all.begin(), all.end());
    all.erase(std::unique(all.begin(), all.end()), all.end());
    rank1_forms = std::move(all);
}

bool has_qrank_le_6(const std::array<uint32_t, 4>& Q_gens) {
    Basis28 Q;
    for (uint32_t g : Q_gens) Q.add(g);
    if (Q.dim != 4) return true;

    std::unordered_map<uint32_t, std::vector<uint32_t>> buckets;
    buckets.reserve(16384);
    for (uint32_t R : rank1_forms) {
        buckets[Q.reduce(R)].push_back(R);
    }

    auto check_subset = [&](const std::vector<uint32_t>& pool) -> bool {
        Basis28 sp;
        for (uint32_t R : pool) sp.add(R);
        for (uint32_t g : Q_gens)
            if (sp.reduce(g) != 0) return false;
        return sp.dim <= 6;
    };

    const std::vector<uint32_t> empty_vec;
    const auto& S0 = buckets.count(0) ? buckets[0] : empty_vec;
    if (S0.size() >= 4 && check_subset(S0)) return true;

    std::vector<uint32_t> all_keys;
    all_keys.reserve(buckets.size());
    for (auto& [k, vec] : buckets) {
        if (k != 0) all_keys.push_back(k);
    }

    // d = 1: Pi = {0, x}
    for (uint32_t x : all_keys) {
        if (S0.size() + buckets[x].size() >= 5) {
            std::vector<uint32_t> pool = S0;
            pool.insert(pool.end(), buckets[x].begin(), buckets[x].end());
            if (check_subset(pool)) return true;
        }
    }

    // d = 2: Pi = {0, x, y, x^y}
    if (S0.size() >= 3) {
        for (size_t i = 0; i < all_keys.size(); ++i) {
            uint32_t x = all_keys[i];
            for (size_t j = i + 1; j < all_keys.size(); ++j) {
                uint32_t y = all_keys[j];
                uint32_t z = x ^ y;
                auto itz = buckets.find(z);
                size_t sz = S0.size() + buckets[x].size() + buckets[y].size() +
                            (itz != buckets.end() ? itz->second.size() : 0);
                if (sz < 6) continue;
                std::vector<uint32_t> pool = S0;
                pool.insert(pool.end(), buckets[x].begin(), buckets[x].end());
                pool.insert(pool.end(), buckets[y].begin(), buckets[y].end());
                if (itz != buckets.end())
                    pool.insert(pool.end(), itz->second.begin(), itz->second.end());
                if (check_subset(pool)) return true;
            }
        }
        return false;
    }

    std::vector<uint32_t> col_keys;
    for (auto& [k, vec] : buckets)
        if (k != 0 && vec.size() >= 2) col_keys.push_back(k);

    for (uint32_t x : col_keys) {
        const auto& Sx = buckets[x];
        for (uint32_t y : all_keys) {
            if (y == x) continue;
            uint32_t z = x ^ y;
            auto itz = buckets.find(z);
            size_t sz = S0.size() + Sx.size() + buckets[y].size() +
                        (itz != buckets.end() ? itz->second.size() : 0);
            if (sz < 6) continue;
            std::vector<uint32_t> pool = S0;
            pool.insert(pool.end(), Sx.begin(), Sx.end());
            pool.insert(pool.end(), buckets[y].begin(), buckets[y].end());
            if (itz != buckets.end())
                pool.insert(pool.end(), itz->second.begin(), itz->second.end());
            if (check_subset(pool)) return true;
        }
    }
    return false;
}

int det2(int m) {
    int a = (m >> 0) & 1;
    int b = (m >> 1) & 1;
    int c = (m >> 2) & 1;
    int d = (m >> 3) & 1;
    return (a & d) ^ (b & c);
}

// Classify the 2D difference subspace L = {m in M_2(F_2) : <p,m>=<q,m>=0}
// into its exact GL_2 x GL_2 orbit:
//   O03 (3): 0 invertible, common row space (shared row)
//   O04 (3): 0 invertible, common column space (shared column)
//   O05 (9): 2 invertible matrices
//   O06 (18): 1 invertible matrix (off-diagonal conjugate)
//   O07 (2): 3 invertible matrices (F_4 plane)
std::string classify_plane(int p, int q) {
    std::vector<int> nz;
    for (int m = 1; m < 16; ++m) {
        if ((__builtin_popcount(m & p) & 1) == 0 && (__builtin_popcount(m & q) & 1) == 0) {
            nz.push_back(m);
        }
    }
    int inv = 0;
    for (int m : nz) inv += det2(m);
    if (inv == 1) return "O06_offdiag_1inv";
    if (inv == 2) return "O05_2inv";
    if (inv == 3) return "O07_F4_3inv";
    // inv == 0: distinguish shared-row (O03, all matrices in L have rank 1 with same column space -> row space varies)
    // vs shared-column (O04, all matrices in L have same row space -> column space varies).
    // Concrete check: for L = {Delta : c=d=0} (shared bottom row), nonzero matrices are
    // [1 0; 0 0], [0 1; 0 0], [1 1; 0 0], so for every m in L, row1 = 0 -> left-annihilator has dim 1!
    // Check whether all nonzero matrices in L share a nonzero left-null vector (u0, u1) != 0.
    bool has_common_left_null = false;
    for (int u = 1; u < 4; ++u) {
        int u0 = u & 1, u1 = (u >> 1) & 1;
        bool ok = true;
        for (int m : nz) {
            int a = (m >> 0) & 1, b = (m >> 1) & 1, c = (m >> 2) & 1, d = (m >> 3) & 1;
            if (((u0 & a) ^ (u1 & c)) || ((u0 & b) ^ (u1 & d))) {
                ok = false;
                break;
            }
        }
        if (ok) has_common_left_null = true;
    }
    return has_common_left_null ? "O03_shared_row_0inv" : "O04_shared_col_0inv";
}

std::string linform_str(int mask) {
    static const char* names[4] = {"a", "b", "c", "d"};
    std::string s;
    for (int i = 0; i < 4; ++i) {
        if (mask & (1 << i)) {
            if (!s.empty()) s += "+";
            s += names[i];
        }
    }
    return s;
}

}  // namespace

int main() {
    init_pair_bit();
    init_rank1();

    // Variables: 0=a, 1=b, 2=c, 3=d, 4=e, 5=f, 6=g, 7=h
    const std::array<uint32_t, 4> AB = {
        wedge(1 << 0, 1 << 4) ^ wedge(1 << 1, 1 << 6),  // ae + bg
        wedge(1 << 0, 1 << 5) ^ wedge(1 << 1, 1 << 7),  // af + bh
        wedge(1 << 2, 1 << 4) ^ wedge(1 << 3, 1 << 6),  // ce + dg
        wedge(1 << 2, 1 << 5) ^ wedge(1 << 3, 1 << 7),  // cf + dh
    };

    std::cout << "# Exhaustive depth-1 / degree-<=2-gate coupled-column pregate obstruction\n";
    std::cout << "rank1_forms_F2_8=" << rank1_forms.size() << "\n";
    std::cout << "control_H0_qrank_le_6=" << (has_qrank_le_6(AB) ? 1 : 0) << "\n";

    // Enumerate all 35 distinct rank-1 quadratic pregates H = p(A)q(A)
    struct Plane {
        uint32_t H;
        int p, q;
        std::string orbit;
    };
    std::vector<Plane> planes;
    for (int p = 1; p < 16; ++p) {
        for (int q = p + 1; q < 16; ++q) {
            uint32_t H = wedge(p, q);
            bool seen = false;
            for (const auto& pl : planes)
                if (pl.H == H) { seen = true; break; }
            if (!seen) {
                planes.push_back({H, p, q, classify_plane(p, q)});
            }
        }
    }
    std::cout << "total_matrix_only_pregates=" << planes.size() << "\n";

    std::unordered_map<std::string, int> orbit_total;
    std::unordered_map<std::string, int> orbit_feasible;
    int total_feasible = 0;
    int total_infeasible = 0;

    for (size_t idx = 0; idx < planes.size(); ++idx) {
        const auto& pl = planes[idx];
        int lam_hits = 0;
        std::string hit_list;
        for (int lam = 1; lam < 16; ++lam) {
            std::array<uint32_t, 4> Q = AB;
            for (int i = 0; i < 4; ++i)
                if (lam & (1 << i)) Q[i] ^= pl.H;
            if (has_qrank_le_6(Q)) {
                ++lam_hits;
                if (!hit_list.empty()) hit_list += ",";
                hit_list += std::to_string(lam);
            }
        }
        orbit_total[pl.orbit]++;
        if (lam_hits > 0) {
            orbit_feasible[pl.orbit]++;
            ++total_feasible;
        } else {
            ++total_infeasible;
        }
        std::cout << "pregate[" << idx << "] orbit=" << pl.orbit
                  << " H=(" << linform_str(pl.p) << ")*(" << linform_str(pl.q) << ")"
                  << " feasible_lambdas=" << lam_hits << "/15"
                  << " hits=[" << hit_list << "]\n";
    }

    std::vector<std::string> order = {
        "O03_shared_row_0inv",
        "O04_shared_col_0inv",
        "O05_2inv",
        "O06_offdiag_1inv",
        "O07_F4_3inv",
    };
    std::cout << "# Orbit summary\n";
    for (const auto& name : order) {
        std::cout << "orbit=" << name
                  << " count=" << orbit_total[name]
                  << " feasible=" << orbit_feasible[name] << "\n";
    }
    std::cout << "summary_feasible=" << total_feasible
              << " summary_infeasible=" << total_infeasible << "\n";
    return 0;
}
