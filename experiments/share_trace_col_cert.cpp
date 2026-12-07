#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

// Generator & independent self-verifier for the pure-kernel Lean 4 lower bound:
//   MC(A x, A' y | tr(A) = tr(A')) = 8   (shared-trace orbit O09).
//
// Coordinates (11 bits):
//   0: a,  1: b,  2: c,  3: d         (A = [[a, b], [c, d]])
//   4: al, 5: be, 6: ga               (Delta = A' ^ A = [[al, be], [ga, al]], tr(Delta) = 0)
//   7: x0, 8: x1                      (x = (x0, x1))
//   9: y0, 10: y1                     (y = (y0, y1))
//
// Outputs (4 bits):
//   0: (Ax)_0 = a x0 ^ b x1
//   1: (Ax)_1 = c x0 ^ d x1
//   2: (A'y)_0 = (a^al) y0 ^ (b^be) y1
//   3: (A'y)_1 = (c^ga) y0 ^ (d^al) y1
//
// 72-element symmetry group G = GL_2 x GL_2 x Z_2:
//   (A, x)  -> (P1 A P1^{-1}, P1 x)
//   (A', y) -> (P2 A' P2^{-1}, P2 y)
//   optional swap (A, x) <-> (A', y).

namespace {

// Fixed ordering of GL_2(F_2) matching Lean's `gl2Mat`:
// 0: I = [[1,0],[0,1]] (9)
// 1: S = [[0,1],[1,0]] (6)
// 2: U = [[1,1],[0,1]] (11)
// 3: L = [[1,0],[1,1]] (13)
// 4: C = [[0,1],[1,1]] (14)
// 5: C^2 = [[1,1],[1,0]] (7)
constexpr std::array<uint8_t, 6> kGL2 = {9, 6, 11, 13, 14, 7};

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

uint8_t inv2(uint8_t x) {
    for (uint8_t y = 0; y < 16; ++y) {
        if (mul2(x, y) == 9) return y;
    }
    assert(false);
    return 0;
}

uint8_t mul_vec(uint8_t M, uint8_t v) {
    int v0 = v & 1, v1 = (v >> 1) & 1;
    return static_cast<uint8_t>(
        ((((M >> 0) & 1) & v0) ^ (((M >> 1) & 1) & v1)) |
        (((((M >> 2) & 1) & v0) ^ (((M >> 3) & 1) & v1)) << 1));
}

uint8_t eval_outputs(uint16_t z) {
    int a = (z >> 0) & 1, b = (z >> 1) & 1, c = (z >> 2) & 1, d = (z >> 3) & 1;
    int al = (z >> 4) & 1, be = (z >> 5) & 1, ga = (z >> 6) & 1;
    int x0 = (z >> 7) & 1, x1 = (z >> 8) & 1;
    int y0 = (z >> 9) & 1, y1 = (z >> 10) & 1;
    int o0 = (a & x0) ^ (b & x1);
    int o1 = (c & x0) ^ (d & x1);
    int o2 = ((a ^ al) & y0) ^ ((b ^ be) & y1);
    int o3 = ((c ^ ga) & y0) ^ ((d ^ al) & y1);
    return static_cast<uint8_t>(o0 | (o1 << 1) | (o2 << 2) | (o3 << 3));
}

struct SymOp {
    int id;
    int i1, i2, sw;
    std::array<uint16_t, 11> col{}; // col[b] = M(e_b)
};

uint16_t apply_sym_pt(int i1, int i2, int sw, uint16_t z) {
    uint8_t P1 = kGL2[i1], P1i = inv2(P1);
    uint8_t P2 = kGL2[i2], P2i = inv2(P2);
    uint8_t A = static_cast<uint8_t>(z & 15);
    uint8_t al = static_cast<uint8_t>((z >> 4) & 1);
    uint8_t be = static_cast<uint8_t>((z >> 5) & 1);
    uint8_t ga = static_cast<uint8_t>((z >> 6) & 1);
    uint8_t Ap = static_cast<uint8_t>(A ^ (al | (be << 1) | (ga << 2) | (al << 3)));
    uint8_t x = static_cast<uint8_t>((z >> 7) & 3);
    uint8_t y = static_cast<uint8_t>((z >> 9) & 3);
    uint8_t A1 = mul2(mul2(P1, A), P1i), x1 = mul_vec(P1, x);
    uint8_t A2 = mul2(mul2(P2, Ap), P2i), y1 = mul_vec(P2, y);
    if (sw) {
        std::swap(A1, A2);
        std::swap(x1, y1);
    }
    uint8_t D = static_cast<uint8_t>(A1 ^ A2);
    assert(((D >> 0) & 1) == ((D >> 3) & 1));
    return static_cast<uint16_t>(A1 | ((D & 7) << 4) | (x1 << 7) | (y1 << 9));
}

uint16_t dual_apply(const SymOp& op, uint16_t w) {
    uint16_t out = 0;
    for (int b = 0; b < 11; ++b) {
        if (__builtin_parity(w & op.col[b])) out |= static_cast<uint16_t>(1u << b);
    }
    return out;
}

using Mat12 = std::array<uint16_t, 12>;

// Polar action P_m(v) on N bits
uint16_t act_pol(int N, const Mat12& P, uint16_t v) {
    uint16_t res = 0;
    for (int i = 0; i < N; ++i) {
        if (v & (1u << i)) res ^= P[i];
    }
    return res;
}

bool dot_bits(uint16_t a, uint16_t b) {
    return (__builtin_parity(a & b) & 1) != 0;
}

void restrict_pol(int N, const Mat12 pol[16], uint16_t w, Mat12 out[16]) {
    assert(w != 0);
    int p = __builtin_ctz(w);
    int idx[12], n = 0;
    for (int i = 0; i < N; ++i) {
        if (i != p) idx[n++] = i;
    }
    uint16_t emb[12]{};
    for (int a = 0; a < N - 1; ++a) {
        emb[a] = static_cast<uint16_t>((1u << idx[a]) | ((w & (1u << idx[a])) ? (1u << p) : 0));
    }
    for (int m = 0; m < 16; ++m) out[m].fill(0);
    for (int m = 1; m < 16; ++m) {
        for (int a = 0; a < N - 1; ++a) {
            uint16_t mv = act_pol(N, pol[m], emb[a]);
            uint16_t row = 0;
            for (int b = 0; b < N - 1; ++b) {
                if (dot_bits(mv, emb[b])) row |= static_cast<uint16_t>(1u << b);
            }
            out[m][a] = row;
        }
    }
}

struct Basis4 {
    std::array<uint8_t, 4> rows{};
    int dim() const {
        int c = 0;
        for (auto r : rows) if (r) ++c;
        return c;
    }
    int reduce(int x) const {
        for (int i = 3; i >= 0; --i) {
            if (x & (1 << i)) x ^= rows[i];
        }
        return x;
    }
    void add(int x) {
        x = reduce(x);
        if (!x) return;
        int piv = 31 - __builtin_clz(x);
        for (auto& r : rows) {
            if (r & (1 << piv)) r ^= static_cast<uint8_t>(x);
        }
        rows[piv] = static_cast<uint8_t>(x);
    }
    uint32_t key() const {
        uint32_t k = 0;
        for (auto r : rows) k = (k << 4) | r;
        return k;
    }
    std::vector<int> gens() const {
        std::vector<int> g;
        for (auto r : rows) if (r) g.push_back(r);
        return g;
    }
};

std::vector<int> hp_gens(const std::vector<int>& g, int norm) {
    int piv = __builtin_ctz(norm);
    std::vector<int> out;
    for (int i = 0; i < static_cast<int>(g.size()); ++i) {
        if (i == piv) continue;
        int r = g[i];
        if (norm & (1 << i)) r ^= g[piv];
        out.push_back(r);
    }
    return out;
}

// Constructive certificate tree for 4-output polar-form lower bounds
struct Cert4 {
    enum Kind { ZERO, ELIM, CUT } kind = ZERO;
    int bound = 0;
    // For ELIM:
    int extra_mask = 0;
    std::vector<int> child_masks;
    std::vector<uint16_t> vs;
    std::vector<uint16_t> us;
    std::vector<Cert4> children; // length 1 for ELIM, length (2^d - 1) for CUT
};

int count_nodes(const Cert4& c) {
    int s = 1;
    for (const auto& ch : c.children) s += count_nodes(ch);
    return s;
}

// Compute explicit isotropic subspace vs (size = drop - rk/2) in ker(P_H)
// and biorthogonal dual vectors us with (P_extra vs[i]) . us[j] = delta_{ij}.
void extract_elim_witness(
    int N,
    const Mat12 pol[16],
    const std::vector<int>& h_gens,
    int extra,
    std::vector<uint16_t>& vs_out,
    std::vector<uint16_t>& us_out) {
    // 1. Compute kernel K = ker(P_H)
    uint16_t rref[12]{};
    for (int h : h_gens) {
        for (int r = 0; r < N; ++r) {
            uint16_t x = pol[h][r];
            for (int i = N - 1; i >= 0; --i) {
                if (x & (1u << i)) {
                    if (rref[i]) x ^= rref[i];
                    else { rref[i] = x; break; }
                }
            }
        }
    }
    for (int i = 0; i < N; ++i) {
        if (!rref[i]) continue;
        for (int j = i + 1; j < N; ++j) {
            if (rref[j] & (1u << i)) rref[j] ^= rref[i];
        }
    }
    std::vector<uint16_t> ker;
    for (int f = 0; f < N; ++f) {
        if (rref[f]) continue;
        uint16_t v = static_cast<uint16_t>(1u << f);
        for (int p = 0; p < N; ++p) {
            if (rref[p] && (rref[p] & (1u << f))) v |= static_cast<uint16_t>(1u << p);
        }
        ker.push_back(v);
    }

    // 2. Pick a basis V1 of K modulo K \cap ker(P_extra):
    //    greedily select k in ker whose P_extra(k) is linearly independent of previous ones.
    std::vector<uint16_t> V1;
    uint16_t img_basis[12]{};
    for (uint16_t v : ker) {
        uint16_t mv = act_pol(N, pol[extra], v);
        uint16_t x = mv;
        bool indep = false;
        for (int i = N - 1; i >= 0; --i) {
            if (x & (1u << i)) {
                if (img_basis[i]) x ^= img_basis[i];
                else { img_basis[i] = x; indep = true; break; }
            }
        }
        if (indep) V1.push_back(v);
    }

    // 3. Symplectic Gram-Schmidt on V1 for alternating form B(x, y) = (P_extra x) . y:
    //    Partition V1 into radical vectors (put in W) and hyperbolic pairs (p, q) (put p in W).
    std::vector<uint16_t> pool = V1;
    std::vector<uint16_t> W;
    while (!pool.empty()) {
        uint16_t v = pool.back();
        pool.pop_back();
        uint16_t mv = act_pol(N, pol[extra], v);
        int partner = -1;
        for (int i = 0; i < static_cast<int>(pool.size()); ++i) {
            if (dot_bits(mv, pool[i])) {
                partner = i;
                break;
            }
        }
        if (partner == -1) {
            // Orthogonal to all remaining vectors in pool -> radical vector!
            W.push_back(v);
        } else {
            uint16_t q = pool[partner];
            pool.erase(pool.begin() + partner);
            uint16_t mq = act_pol(N, pol[extra], q);
            // Project remaining pool vectors orthogonally to span(v, q)
            for (uint16_t& w : pool) {
                bool bv = dot_bits(mv, w);
                bool bq = dot_bits(mq, w);
                if (bv) w ^= q;
                if (bq) w ^= v;
            }
            W.push_back(v);
        }
    }

    // 4. Construct biorthogonal dual vectors us[0..r-1] for rows {P_extra(W[i])}:
    //    Row-reduce the r x N matrix M[i] = P_extra(W[i]) to find pivot columns and solve M u_j = e_j.
    int r = static_cast<int>(W.size());
    std::vector<uint16_t> rows(r);
    for (int i = 0; i < r; ++i) rows[i] = act_pol(N, pol[extra], W[i]);

    // Check W is isotropic and rows are linearly independent
    for (int i = 0; i < r; ++i) {
        for (int j = 0; j < r; ++j) {
            assert(!dot_bits(rows[i], W[j]));
        }
    }

    // Track row operations via augmented r-bit RHS (initially I_r)
    std::vector<uint16_t> aug_m = rows;
    std::vector<uint16_t> aug_id(r);
    for (int i = 0; i < r; ++i) aug_id[i] = static_cast<uint16_t>(1u << i);
    std::vector<int> piv_col(r, -1);

    for (int i = 0; i < r; ++i) {
        int c = -1;
        for (int col = 0; col < N; ++col) {
            if (aug_m[i] & (1u << col)) { c = col; break; }
        }
        assert(c >= 0);
        piv_col[i] = c;
        for (int j = 0; j < r; ++j) {
            if (j != i && (aug_m[j] & (1u << c))) {
                aug_m[j] ^= aug_m[i];
                aug_id[j] ^= aug_id[i];
            }
        }
    }

    // Now row i has bit piv_col[i] = 1 and all other piv_col[k] = 0!
    // Setting u_j to have bit piv_col[i] = (aug_id[i] >> j) & 1 gives M * u_j = e_j!
    std::vector<uint16_t> us(r, 0);
    for (int j = 0; j < r; ++j) {
        uint16_t u = 0;
        for (int i = 0; i < r; ++i) {
            if ((aug_id[i] >> j) & 1) u |= static_cast<uint16_t>(1u << piv_col[i]);
        }
        us[j] = u;
    }

    // Self-check biorthogonality & annihilation
    for (int h : h_gens) {
        for (uint16_t v : W) assert(act_pol(N, pol[h], v) == 0);
    }
    for (int i = 0; i < r; ++i) {
        for (int j = 0; j < r; ++j) {
            assert(dot_bits(rows[i], us[j]) == (i == j));
        }
    }

    vs_out = std::move(W);
    us_out = std::move(us);
}

// Compute minimal-node optimal polar-DP certificate for a 4-output polar family on N bits.
struct DPInfo {
    int cost = 0;
    int choice = 0; // 0 = zero, -1 = cut, >0 = elim hyperplane norm
    int nodes = 1;
};

Cert4 build_cert4(int N, const Mat12 pol[16]) {
    std::unordered_map<uint32_t, DPInfo> memo;

    auto img_and_ker = [&](const Basis4& B, uint16_t ker[12]) -> std::pair<int, int> {
        uint16_t rref[12]{};
        int dim = 0;
        auto bg = B.gens();
        for (int h : bg) {
            for (int r = 0; r < N; ++r) {
                uint16_t x = pol[h][r];
                for (int i = N - 1; i >= 0; --i) {
                    if (x & (1u << i)) {
                        if (rref[i]) x ^= rref[i];
                        else { rref[i] = x; ++dim; break; }
                    }
                }
            }
        }
        for (int i = 0; i < N; ++i) {
            if (!rref[i]) continue;
            for (int j = i + 1; j < N; ++j) {
                if (rref[j] & (1u << i)) rref[j] ^= rref[i];
            }
        }
        int kk = 0;
        for (int f = 0; f < N; ++f) {
            if (rref[f]) continue;
            uint16_t v = static_cast<uint16_t>(1u << f);
            for (int p = 0; p < N; ++p) {
                if (rref[p] && (rref[p] & (1u << f))) v |= static_cast<uint16_t>(1u << p);
            }
            ker[kk++] = v;
        }
        return {dim, kk};
    };

    auto solve = [&](auto&& self, const Basis4& S) -> DPInfo {
        uint32_t k = S.key();
        auto it = memo.find(k);
        if (it != memo.end()) return it->second;
        int d = S.dim();
        if (d == 0) return memo[k] = {0, 0, 1};
        auto g = S.gens();
        uint16_t dummy[12];
        int imS = img_and_ker(S, dummy).first;
        DPInfo best{0, 0, 1};
        int min_ch = 100, cut_nodes = 1;
        for (int norm = 1; norm < (1 << d); ++norm) {
            auto hg = hp_gens(g, norm);
            Basis4 ch;
            for (int h : hg) ch.add(h);
            DPInfo cp = self(self, ch);
            uint16_t ker[12];
            auto [imH, kk] = img_and_ker(ch, ker);
            int drop = imS - imH;
            int extra = g[__builtin_ctz(norm)];
            int rk = 0;
            if (drop > 0) {
                uint16_t basis[12]{}, Bv[12]{};
                for (int a = 0; a < kk; ++a) Bv[a] = act_pol(N, pol[extra], ker[a]);
                for (int a = 0; a < kk; ++a) {
                    uint16_t row = 0;
                    for (int b = 0; b < kk; ++b) {
                        if (dot_bits(Bv[a], ker[b])) row |= static_cast<uint16_t>(1u << b);
                    }
                    for (int b = kk - 1; b >= 0; --b) {
                        if (row & (1u << b)) {
                            if (basis[b]) row ^= basis[b];
                            else { basis[b] = row; ++rk; break; }
                        }
                    }
                }
            }
            int cand = cp.cost + drop - rk / 2;
            int cn = cp.nodes + 1;
            if (cand > best.cost || (cand == best.cost && (best.choice == 0 || cn < best.nodes))) {
                best = {cand, norm, cn};
            }
            min_ch = std::min(min_ch, cp.cost);
            cut_nodes += cp.nodes;
        }
        // Check that at least one generator has nonzero polar form (actually no nonzero element of S is zero)
        bool has_zero_pol = false;
        for (int m = 1; m < 16; ++m) {
            if (S.reduce(m) == 0) {
                bool nz = false;
                for (int r = 0; r < N; ++r) if (pol[m][r]) nz = true;
                if (!nz) has_zero_pol = true;
            }
        }
        if (!has_zero_pol && (min_ch + 1 > best.cost || (min_ch + 1 == best.cost && cut_nodes < best.nodes))) {
            best = {min_ch + 1, -1, cut_nodes};
        }
        return memo[k] = best;
    };

    // Reconstruct tree explicitly from any ordered generator list `cur_gens`
    auto reconstruct = [&](auto&& self, const std::vector<int>& cur_gens) -> Cert4 {
        Basis4 S;
        for (int x : cur_gens) S.add(x);
        DPInfo info = solve(solve, S);
        Cert4 node;
        node.bound = info.cost;
        if (info.cost == 0 || info.choice == 0) {
            node.kind = Cert4::ZERO;
            node.bound = 0;
            return node;
        }
        if (info.choice == -1) {
            node.kind = Cert4::CUT;
            int d = static_cast<int>(cur_gens.size());
            assert(d > 0);
            for (int norm = 1; norm < (1 << d); ++norm) {
                auto hg = hp_gens(cur_gens, norm);
                node.children.push_back(self(self, hg));
            }
            return node;
        }
        // ELIM: map canonical S.gens() hyperplane back to cur_gens masks!
        node.kind = Cert4::ELIM;
        auto canon_g = S.gens();
        int norm = info.choice;
        int extra = canon_g[__builtin_ctz(norm)];
        auto hg = hp_gens(canon_g, norm);

        auto find_mask = [&](int target) -> int {
            int d = static_cast<int>(cur_gens.size());
            for (int mask = 0; mask < (1 << d); ++mask) {
                int acc = 0;
                for (int i = 0; i < d; ++i) if (mask & (1 << i)) acc ^= cur_gens[i];
                if (acc == target) return mask;
            }
            assert(false);
            return 0;
        };

        node.extra_mask = find_mask(extra);
        for (int h : hg) node.child_masks.push_back(find_mask(h));
        extract_elim_witness(N, pol, hg, extra, node.vs, node.us);
        Cert4 ch = self(self, hg);
        assert(node.bound <= ch.bound + static_cast<int>(node.vs.size()));
        node.children.push_back(std::move(ch));
        return node;
    };

    return reconstruct(reconstruct, {1, 2, 4, 8});
}

// Independent verifier mirroring Lean's `checkCert4`
bool verify_cert4(int N, const Mat12 pol[16], const std::vector<int>& gens, const Cert4& c) {
    auto xor_mask = [&](int mask) {
        int acc = 0;
        for (int i = 0; i < static_cast<int>(gens.size()); ++i) {
            if (mask & (1 << i)) acc ^= gens[i];
        }
        return acc;
    };
    if (c.kind == Cert4::ZERO) return c.bound == 0;
    if (c.kind == Cert4::ELIM) {
        if (c.children.size() != 1) return false;
        if (c.vs.size() != c.us.size()) return false;
        if (c.bound > c.children[0].bound + static_cast<int>(c.vs.size())) return false;
        int extra = xor_mask(c.extra_mask);
        std::vector<int> h_gens;
        for (int cm : c.child_masks) h_gens.push_back(xor_mask(cm));
        for (uint16_t v : c.vs) if (v >= (1u << N)) return false;
        for (uint16_t u : c.us) if (u >= (1u << N)) return false;
        for (int h : h_gens) {
            for (uint16_t v : c.vs) {
                if (act_pol(N, pol[h], v) != 0) return false;
            }
        }
        for (size_t i = 0; i < c.vs.size(); ++i) {
            uint16_t mv = act_pol(N, pol[extra], c.vs[i]);
            for (size_t j = 0; j < c.vs.size(); ++j) {
                if (dot_bits(mv, c.vs[j])) return false;
            }
            for (size_t j = 0; j < c.us.size(); ++j) {
                if (dot_bits(mv, c.us[j]) != (i == j)) return false;
            }
        }
        return verify_cert4(N, pol, h_gens, c.children[0]);
    }
    // CUT
    if (c.bound < 2 || gens.empty()) return false;
    int d = static_cast<int>(gens.size());
    if (static_cast<int>(c.children.size()) != (1 << d) - 1) return false;
    // Must have at least one generator with nonzero polar form (so k >= 1)
    bool any_nz = false;
    for (int g : gens) {
        for (int r = 0; r < N; ++r) if (pol[g][r]) any_nz = true;
    }
    if (!any_nz) return false;
    for (int norm = 1; norm < (1 << d); ++norm) {
        if (c.bound > c.children[norm - 1].bound + 1) return false;
        auto hg = hp_gens(gens, norm);
        if (!verify_cert4(N, pol, hg, c.children[norm - 1])) return false;
    }
    return true;
}

void emit_nat_list(std::ostream& os, const std::vector<int>& xs) {
    os << "[";
    for (size_t i = 0; i < xs.size(); ++i) {
        if (i) os << ",";
        os << xs[i];
    }
    os << "]";
}

void emit_u16_list(std::ostream& os, const std::vector<uint16_t>& xs) {
    os << "[";
    for (size_t i = 0; i < xs.size(); ++i) {
        if (i) os << ",";
        os << xs[i];
    }
    os << "]";
}

void emit_cert4(std::ostream& os, const Cert4& c) {
    if (c.kind == Cert4::ZERO) {
        os << ".zero";
    } else if (c.kind == Cert4::ELIM) {
        os << "(.elim " << c.bound << " " << c.extra_mask << " ";
        emit_nat_list(os, c.child_masks);
        os << " ";
        emit_u16_list(os, c.vs);
        os << " ";
        emit_u16_list(os, c.us);
        os << " ";
        emit_cert4(os, c.children[0]);
        os << ")";
    } else {
        os << "(.cut " << c.bound << " [";
        for (size_t i = 0; i < c.children.size(); ++i) {
            if (i) os << ",";
            emit_cert4(os, c.children[i]);
        }
        os << "])";
    }
}

void emit_balanced_tree(std::ostream& os, const std::string& prefix, int lo, int hi, int indent) {
    auto pad = [&]() { for (int k = 0; k < indent; ++k) os << ' '; };
    if (lo + 1 >= hi) {
        pad();
        os << prefix << lo << "\n";
        return;
    }
    int mid = (lo + hi) / 2;
    pad();
    os << "if i < " << mid << " then\n";
    emit_balanced_tree(os, prefix, lo, mid, indent + 2);
    pad();
    os << "else\n";
    emit_balanced_tree(os, prefix, mid, hi, indent + 2);
}

void emit_nat_tree(
    std::ostream& os,
    const std::vector<int>& table,
    int lo,
    int hi) {
    if (lo + 1 >= hi) {
        os << "(.leaf " << table[lo] << ")";
        return;
    }
    int mid = (lo + hi) / 2;
    os << "(.node ";
    emit_nat_tree(os, table, lo, mid);
    os << " ";
    emit_nat_tree(os, table, mid, hi);
    os << ")";
}

} // namespace

int main(int argc, char** argv) {
    std::string lean_path;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--lean" && i + 1 < argc) {
            lean_path = argv[++i];
        } else {
            std::cerr << "Usage: " << argv[0] << " [--lean <path>]\n";
            return 2;
        }
    }

    // 1. Verify GL_2 table and build all 72 symmetries
    for (uint8_t m : kGL2) assert(det2(m) == 1);
    std::vector<SymOp> ops;
    ops.reserve(72);
    for (int i1 = 0; i1 < 6; ++i1) {
        for (int i2 = 0; i2 < 6; ++i2) {
            for (int sw = 0; sw < 2; ++sw) {
                SymOp op;
                op.id = static_cast<int>(ops.size());
                op.i1 = i1;
                op.i2 = i2;
                op.sw = sw;
                for (int b = 0; b < 11; ++b) {
                    op.col[b] = apply_sym_pt(i1, i2, sw, static_cast<uint16_t>(1u << b));
                }
                // Exhaustive check on all 2048 inputs that apply_sym_pt is linear and transforms outputs by P1 / P2 / swap
                uint8_t P1 = kGL2[i1], P2 = kGL2[i2];
                for (uint16_t z = 0; z < 2048; ++z) {
                    uint16_t lin = 0;
                    for (int b = 0; b < 11; ++b) if (z & (1u << b)) lin ^= op.col[b];
                    uint16_t mapped = apply_sym_pt(i1, i2, sw, z);
                    assert(lin == mapped);
                    uint8_t oz = eval_outputs(z);
                    uint8_t om = eval_outputs(mapped);
                    uint8_t o0 = mul_vec(P1, oz & 3);
                    uint8_t o1 = mul_vec(P2, (oz >> 2) & 3);
                    uint8_t exp_out = sw ? static_cast<uint8_t>(o1 | (o0 << 2))
                                         : static_cast<uint8_t>(o0 | (o1 << 2));
                    assert(om == exp_out);
                }
                ops.push_back(op);
            }
        }
    }

    // 2. Build base 11-bit polar matrices for the 4 outputs of O09 (Ax, A'y)
    Mat12 r4[4]{};
    auto add_prod = [&](Mat12& M, uint16_t u, uint16_t v) {
        for (int i = 0; i < 11; ++i) {
            if (u & (1u << i)) {
                for (int j = 0; j < 11; ++j) {
                    if ((v & (1u << j)) && i != j) {
                        M[i] ^= static_cast<uint16_t>(1u << j);
                        M[j] ^= static_cast<uint16_t>(1u << i);
                    }
                }
            }
        }
    };
    uint16_t A[4] = {1u << 0, 1u << 1, 1u << 2, 1u << 3};
    uint16_t Ap[4] = {(1u << 0) | (1u << 4), (1u << 1) | (1u << 5),
                      (1u << 2) | (1u << 6), (1u << 3) | (1u << 4)};
    add_prod(r4[0], A[0], 1u << 7);  add_prod(r4[0], A[1], 1u << 8);
    add_prod(r4[1], A[2], 1u << 7);  add_prod(r4[1], A[3], 1u << 8);
    add_prod(r4[2], Ap[0], 1u << 9); add_prod(r4[2], Ap[1], 1u << 10);
    add_prod(r4[3], Ap[2], 1u << 9); add_prod(r4[3], Ap[3], 1u << 10);

    Mat12 pol[16]{};
    for (int m = 1; m < 16; ++m) {
        for (int b = 0; b < 4; ++b) {
            if (m & (1 << b)) {
                for (int r = 0; r < 11; ++r) pol[m][r] ^= r4[b][r];
            }
        }
    }

    // 3. Depth-1 orbits & certificates
    struct OrbCert {
        uint16_t rep;
        std::array<std::vector<uint16_t>, 4> pol4;
        Cert4 cert;
    };
    auto extract_pol4 = [](int N, const Mat12 p[16]) {
        std::array<std::vector<uint16_t>, 4> out;
        for (int b = 0; b < 4; ++b) {
            out[b].resize(N);
            for (int r = 0; r < N; ++r) out[b][r] = p[1 << b][r];
        }
        return out;
    };
    std::vector<OrbCert> d1_orbs;
    std::vector<std::pair<int, int>> d1_map(2048, {999, 0}); // (orbIdx, symIdx) with dual_apply(symIdx, w) == rep
    std::vector<uint8_t> seen(2048, 0);
    std::vector<uint16_t> s23;

    for (uint16_t w = 1; w < 2048; ++w) {
        if (seen[w]) continue;
        // Collect orbit of w under dual_apply
        std::vector<uint16_t> orb_elems;
        for (const auto& op : ops) {
            uint16_t nw = dual_apply(op, w);
            if (!seen[nw]) {
                seen[nw] = 1;
                orb_elems.push_back(nw);
            }
        }
        Mat12 p1[16];
        restrict_pol(11, pol, w, p1);
        Cert4 cert = build_cert4(10, p1);
        assert(verify_cert4(10, p1, {1, 2, 4, 8}, cert));
        if (cert.bound >= 7) {
            int oid = static_cast<int>(d1_orbs.size());
            d1_orbs.push_back({w, extract_pol4(10, p1), std::move(cert)});
            for (uint16_t u : orb_elems) {
                int found_sym = -1;
                for (const auto& op : ops) {
                    if (dual_apply(op, u) == w) { found_sym = op.id; break; }
                }
                assert(found_sym >= 0);
                d1_map[u] = {oid, found_sym};
            }
        } else {
            for (uint16_t u : orb_elems) s23.push_back(u);
        }
    }
    std::sort(s23.begin(), s23.end());
    assert(d1_orbs.size() == 71);
    assert(s23.size() == 23);

    // Check every u in s23: classify into 0x9 (tr), 0x80 (x/y), 0x7 (rk1), 0x87 (rk1+x)
    std::vector<std::pair<int, int>> s23_class(2048, {0, 0});
    // class 0 = not in s23
    // class 1 = 0x9 (trace)
    // class 2 = {0x80, 0x100, 0x180} (x-plane)
    // class 3 = {0x200, 0x400, 0x600} (y-plane)
    // class 4 = orbit of 0x7  -> second = symIdx with dual_apply(symIdx, u) == 0x7
    // class 5 = orbit of 0x87 -> second = symIdx with dual_apply(symIdx, u) == 0x87
    for (uint16_t u : s23) {
        if (u == 0x9) {
            s23_class[u] = {1, 0};
        } else if (u == 0x80 || u == 0x100 || u == 0x180) {
            s23_class[u] = {2, 0};
        } else if (u == 0x200 || u == 0x400 || u == 0x600) {
            s23_class[u] = {3, 0};
        } else {
            int s7 = -1, s87 = -1;
            for (const auto& op : ops) {
                if (dual_apply(op, u) == 0x7) { s7 = op.id; break; }
                if (dual_apply(op, u) == 0x87) { s87 = op.id; break; }
            }
            if (s7 >= 0) s23_class[u] = {4, s7};
            else {
                assert(s87 >= 0);
                s23_class[u] = {5, s87};
            }
        }
    }

    // Verify all 34 2-planes inside S23: every plane is either x-plane, y-plane, or hits class 4 or 5!
    int planes_in_s23 = 0;
    for (size_t i = 0; i < s23.size(); ++i) {
        for (size_t j = i + 1; j < s23.size(); ++j) {
            uint16_t u = s23[i], v = s23[j], uv = u ^ v;
            if (uv <= v) continue;
            if (!std::binary_search(s23.begin(), s23.end(), uv)) continue;
            ++planes_in_s23;
            bool is_x = (s23_class[u].first == 2 && s23_class[v].first == 2 && s23_class[uv].first == 2);
            bool is_y = (s23_class[u].first == 3 && s23_class[v].first == 3 && s23_class[uv].first == 3);
            bool hits_45 = (s23_class[u].first >= 4 || s23_class[v].first >= 4 || s23_class[uv].first >= 4);
            assert(is_x || is_y || hits_45);
        }
    }
    assert(planes_in_s23 == 34);

    // 4. Depth-2 orbits & certificates for w1 = 0x7 and w1 = 0x87
    // Note: both 0x7 and 0x87 have lowest set bit piv1 = 0, so the 10-bit quotient coordinates
    // correspond to original bits 1..10. Thus a 10-bit mask m in 1..1023 lifts to 11-bit mask (m << 1).
    // The surviving y-plane {y0, y1, y0^y1} = {0x200, 0x400, 0x600} in 11-bit is {0x100, 0x200, 0x300} in 10-bit!
    auto build_depth2 = [&](uint16_t w1,
                            std::vector<OrbCert>& orbs_out,
                            std::vector<std::pair<int, int>>& map_out) {
        assert((w1 & 1u) == 1u);
        std::vector<SymOp> stab;
        for (const auto& op : ops) {
            if (dual_apply(op, w1) == w1) stab.push_back(op);
        }
        Mat12 p1[16];
        restrict_pol(11, pol, w1, p1);

        map_out.assign(1024, {999, 0});
        std::vector<uint8_t> seen2(1024, 0);
        seen2[0] = 1;

        for (uint16_t m = 1; m < 1024; ++m) {
            if (seen2[m]) continue;
            // Collect orbit of coset {m<<1, (m<<1)^w1} under stab
            std::vector<uint16_t> orb_ms;
            for (const auto& op : stab) {
                uint16_t nw11 = dual_apply(op, static_cast<uint16_t>(m << 1));
                if (nw11 & 1u) nw11 ^= w1;
                uint16_t nm = static_cast<uint16_t>(nw11 >> 1);
                if (!seen2[nm]) {
                    seen2[nm] = 1;
                    orb_ms.push_back(nm);
                }
            }
            Mat12 p2[16];
            restrict_pol(10, p1, m, p2);
            Cert4 cert = build_cert4(9, p2);
            assert(verify_cert4(9, p2, {1, 2, 4, 8}, cert));
            if (cert.bound >= 6) {
                int oid = static_cast<int>(orbs_out.size());
                orbs_out.push_back({m, extract_pol4(9, p2), std::move(cert)});
                for (uint16_t u : orb_ms) {
                    int found_sym = -1;
                    for (const auto& op : stab) {
                        uint16_t nw11 = dual_apply(op, static_cast<uint16_t>(u << 1));
                        if (nw11 & 1u) nw11 ^= w1;
                        if (static_cast<uint16_t>(nw11 >> 1) == m) {
                            found_sym = op.id;
                            break;
                        }
                    }
                    assert(found_sym >= 0);
                    map_out[u] = {oid, found_sym};
                }
            } else {
                // Only surviving orbit must be {0x100, 0x200, 0x300} = y-plane!
                for (uint16_t u : orb_ms) {
                    assert(u == 0x100 || u == 0x200 || u == 0x300);
                }
            }
        }
        // Check every m in 1..1023 outside {0x100, 0x200, 0x300} is mapped
        for (uint16_t m = 1; m < 1024; ++m) {
            if (m == 0x100 || m == 0x200 || m == 0x300) {
                assert(map_out[m].first == 999);
            } else {
                assert(map_out[m].first < static_cast<int>(orbs_out.size()));
            }
        }
    };

    std::vector<OrbCert> d2_orbs_7, d2_orbs_87;
    std::vector<std::pair<int, int>> d2_map_7, d2_map_87;
    build_depth2(0x7, d2_orbs_7, d2_map_7);
    build_depth2(0x87, d2_orbs_87, d2_map_87);
    assert(d2_orbs_7.size() == 94);
    assert(d2_orbs_87.size() == 254);

    int n_d1 = 0, n_d2_7 = 0, n_d2_87 = 0;
    for (const auto& o : d1_orbs) n_d1 += count_nodes(o.cert);
    for (const auto& o : d2_orbs_7) n_d2_7 += count_nodes(o.cert);
    for (const auto& o : d2_orbs_87) n_d2_87 += count_nodes(o.cert);

    std::cout << "Shared-trace O09 (Ax, A'y) lower-bound certificate verified:\n";
    std::cout << "  Depth-1: " << d1_orbs.size() << " orbits (" << n_d1
              << " tree nodes), 23 surviving forms, 34 surviving 2-planes\n";
    std::cout << "  Depth-2 (w1=0x7):  " << d2_orbs_7.size() << " orbits (" << n_d2_7
              << " tree nodes), unique survivor {y0, y1, y0^y1}\n";
    std::cout << "  Depth-2 (w1=0x87): " << d2_orbs_87.size() << " orbits (" << n_d2_87
              << " tree nodes), unique survivor {y0, y1, y0^y1}\n";
    std::cout << "  Total: " << (d1_orbs.size() + d2_orbs_7.size() + d2_orbs_87.size())
              << " trees, " << (n_d1 + n_d2_7 + n_d2_87) << " nodes.\n";

    if (!lean_path.empty()) {
        std::ofstream os(lean_path);
        assert(os.good());
        os << "/-! Auto-generated 72-symmetry-compressed certificate for shared-trace O09\n";
        os << "    matrix-vector pair `(A x, A' y)` (`tr(A) = tr(A')`), proving exact\n";
        os << "    unrestricted multiplicative complexity 8.\n";
        os << "    419 polar proof trees (" << (n_d1 + n_d2_7 + n_d2_87)
           << " nodes total) + orbit lookup tables.\n";
        os << "    Generated by `experiments/share_trace_col_cert.cpp`. -/\n";
        os << "namespace BeyondStrassen.SharedTraceColCert\n\n";

        os << "inductive Cert4 where\n";
        os << "  | zero\n";
        os << "  | elim (bound extraMask : Nat) (childMasks vs us : List Nat) (child : Cert4)\n";
        os << "  | cut (bound : Nat) (branches : List Cert4)\n\n";

        os << "inductive NatTree where\n";
        os << "  | leaf (v : Nat)\n";
        os << "  | node (l r : NatTree)\n\n";

        os << "structure Pol4Data where\n";
        os << "  p0 : List Nat\n";
        os << "  p1 : List Nat\n";
        os << "  p2 : List Nat\n";
        os << "  p3 : List Nat\n\n";

        os << "structure OrbEntry where\n";
        os << "  rep : Nat\n";
        os << "  pol : Pol4Data\n";
        os << "  cert : Cert4\n\n";

        os << "def numD1Orbs : Nat := " << d1_orbs.size() << "\n";
        os << "def numD2Orbs7 : Nat := " << d2_orbs_7.size() << "\n";
        os << "def numD2Orbs87 : Nat := " << d2_orbs_87.size() << "\n\n";

        auto emit_pol4 = [&](const std::array<std::vector<uint16_t>, 4>& q) {
            os << "⟨";
            emit_u16_list(os, q[0]); os << ",";
            emit_u16_list(os, q[1]); os << ",";
            emit_u16_list(os, q[2]); os << ",";
            emit_u16_list(os, q[3]); os << "⟩";
        };

        Mat12 p7_mat[16], p87_mat[16];
        restrict_pol(11, pol, 0x7, p7_mat);
        restrict_pol(11, pol, 0x87, p87_mat);
        os << "def pol7Data : Pol4Data := ";
        emit_pol4(extract_pol4(10, p7_mat));
        os << "\ndef pol87Data : Pol4Data := ";
        emit_pol4(extract_pol4(10, p87_mat));
        os << "\n\n";

        for (size_t i = 0; i < ops.size(); ++i) {
            os << "def sc" << i << " : List Nat := [";
            for (int b = 0; b < 11; ++b) {
                if (b) os << ",";
                os << ops[i].col[b];
            }
            os << "]\n";
        }
        os << "\ndef getSymCols (i : Nat) : List Nat :=\n";
        emit_balanced_tree(os, "sc", 0, static_cast<int>(ops.size()), 2);
        os << "\n";

        // Transpose (row masks of M, i.e., columns of M^T) for fast O(11) dualApply!
        for (size_t i = 0; i < ops.size(); ++i) {
            os << "def sr" << i << " : List Nat := [";
            for (int r = 0; r < 11; ++r) {
                uint16_t row = 0;
                for (int c = 0; c < 11; ++c) {
                    if (ops[i].col[c] & (1u << r)) row |= static_cast<uint16_t>(1u << c);
                }
                if (r) os << ",";
                os << row;
            }
            os << "]\n";
        }
        os << "\ndef getSymRows (i : Nat) : List Nat :=\n";
        emit_balanced_tree(os, "sr", 0, static_cast<int>(ops.size()), 2);
        os << "\n";

        for (size_t i = 0; i < d1_orbs.size(); ++i) {
            os << "def d1o" << i << " : OrbEntry := ⟨" << d1_orbs[i].rep << ", ";
            emit_pol4(d1_orbs[i].pol4);
            os << ", ";
            emit_cert4(os, d1_orbs[i].cert);
            os << "⟩\n";
        }
        os << "\ndef getD1Orb (i : Nat) : OrbEntry :=\n";
        emit_balanced_tree(os, "d1o", 0, static_cast<int>(d1_orbs.size()), 2);
        os << "\n";

        for (size_t i = 0; i < d2_orbs_7.size(); ++i) {
            os << "def d2a" << i << " : OrbEntry := ⟨" << d2_orbs_7[i].rep << ", ";
            emit_pol4(d2_orbs_7[i].pol4);
            os << ", ";
            emit_cert4(os, d2_orbs_7[i].cert);
            os << "⟩\n";
        }
        os << "\ndef getD2Orb7 (i : Nat) : OrbEntry :=\n";
        emit_balanced_tree(os, "d2a", 0, static_cast<int>(d2_orbs_7.size()), 2);
        os << "\n";

        for (size_t i = 0; i < d2_orbs_87.size(); ++i) {
            os << "def d2b" << i << " : OrbEntry := ⟨" << d2_orbs_87[i].rep << ", ";
            emit_pol4(d2_orbs_87[i].pol4);
            os << ", ";
            emit_cert4(os, d2_orbs_87[i].cert);
            os << "⟩\n";
        }
        os << "\ndef getD2Orb87 (i : Nat) : OrbEntry :=\n";
        emit_balanced_tree(os, "d2b", 0, static_cast<int>(d2_orbs_87.size()), 2);
        os << "\n";

        // Balanced NatTrees for d1Map (2048), d2Map7 (1024), d2Map87 (1024), packed as `code * 100 + sym`.
        // For d1Map[w]:
        //   if killed: code = orbIdx (< 71), sym = symIdx (< 72)
        //   if in S23: code = 100 + cls (101=trace, 102=x-plane, 103=y-plane, 104=orbit 0x7, 105=orbit 0x87)
        //   if w = 0:  code = 999, sym = 0
        std::vector<int> d1_packed(2048, 99900);
        for (int w = 1; w < 2048; ++w) {
            if (d1_map[w].first < 71) d1_packed[w] = d1_map[w].first * 100 + d1_map[w].second;
            else d1_packed[w] = (100 + s23_class[w].first) * 100 + s23_class[w].second;
        }
        std::vector<int> d2_7_packed(1024, 99900), d2_87_packed(1024, 99900);
        for (int m = 0; m < 1024; ++m) {
            d2_7_packed[m] = d2_map_7[m].first * 100 + d2_map_7[m].second;
            d2_87_packed[m] = d2_map_87[m].first * 100 + d2_map_87[m].second;
        }

        // Split 2048 into 16 blocks of 128 and 1024 into 8 blocks of 128 for fast elaboration
        for (int b = 0; b < 16; ++b) {
            os << "private def d1MapBlk" << b << " : NatTree := ";
            emit_nat_tree(os, d1_packed, b * 128, (b + 1) * 128);
            os << "\n";
        }
        os << "def d1MapTree : NatTree :=\n";
        os << "  .node (.node (.node (.node d1MapBlk0 d1MapBlk1) (.node d1MapBlk2 d1MapBlk3))\n";
        os << "               (.node (.node d1MapBlk4 d1MapBlk5) (.node d1MapBlk6 d1MapBlk7)))\n";
        os << "        (.node (.node (.node d1MapBlk8 d1MapBlk9) (.node d1MapBlk10 d1MapBlk11))\n";
        os << "               (.node (.node d1MapBlk12 d1MapBlk13) (.node d1MapBlk14 d1MapBlk15)))\n\n";

        for (int b = 0; b < 8; ++b) {
            os << "private def d2Map7Blk" << b << " : NatTree := ";
            emit_nat_tree(os, d2_7_packed, b * 128, (b + 1) * 128);
            os << "\n";
        }
        os << "def d2Map7Tree : NatTree :=\n";
        os << "  .node (.node (.node d2Map7Blk0 d2Map7Blk1) (.node d2Map7Blk2 d2Map7Blk3))\n";
        os << "        (.node (.node d2Map7Blk4 d2Map7Blk5) (.node d2Map7Blk6 d2Map7Blk7))\n\n";

        for (int b = 0; b < 8; ++b) {
            os << "private def d2Map87Blk" << b << " : NatTree := ";
            emit_nat_tree(os, d2_87_packed, b * 128, (b + 1) * 128);
            os << "\n";
        }
        os << "def d2Map87Tree : NatTree :=\n";
        os << "  .node (.node (.node d2Map87Blk0 d2Map87Blk1) (.node d2Map87Blk2 d2Map87Blk3))\n";
        os << "        (.node (.node d2Map87Blk4 d2Map87Blk5) (.node d2Map87Blk6 d2Map87Blk7))\n\n";

        os << "end BeyondStrassen.SharedTraceColCert\n";
        os.close();
        std::cout << "Wrote Lean certificate to " << lean_path << "\n";
    }
    return 0;
}
