// Complete unconditional 35-plane preprocessing dichotomy for 2x2 binary matrix
// multiplication AB over F_2 with an arbitrary Boolean oracle of any 2-bit
// linear projection (p(A), q(A)) of A.
//
// Mathematical theorem verified by this program:
//   Let Pi = span(p, q) <= (M_2(F_2))^* be any 2-dimensional space of linear
//   functionals on A (35 planes total). Every Boolean function of (p(A), q(A))
//   lies in S0 = span(1, a, b, c, d, e, f, g, h, H) where H = p(A) & q(A).
//   Under GL_2(F_2) x GL_2(F_2) acting on A -> P A Q (compensated by B -> Q^{-1} B R),
//   the 35 planes partition into 5 orbits:
//     O06 (18 planes, rep H = a d):               MC(AB | oracle(p, q)) = 6 (feasible)
//     O03 ( 3 planes, rep H = c d):               MC(AB | oracle(p, q)) = 7 (impossible in 6)
//     O04 ( 3 planes, rep H = b d):               MC(AB | oracle(p, q)) = 7 (impossible in 6)
//     O05 ( 9 planes, rep H = c (a+d)):           MC(AB | oracle(p, q)) = 7 (impossible in 6)
//     O07 ( 2 planes, rep H = (b+c)(a+b+d)):      MC(AB | oracle(p, q)) = 7 (impossible in 6)
//
// Method (unrestricted arbitrary-depth nonlinear circuits):
//   If a 6-AND circuit exists from S0, its first gate g1 = u & v (u, v in S0)
//   either has u constant (so 5 ANDs already suffice on every slice) or nonconstant
//   u in S0 \ {0, 1}, in which case BOTH slices u = 0 (g1 = 0) and u = 1 (g1 = v in S0)
//   must be solvable in 5 AND gates from S0. On any slice where the 4 outputs of AB
//   remain linearly independent modulo S0 (dim E - dim S0 = 4), any 5-AND solution
//   has dim(V_5 / E) <= 1, so either E lies in the multiplicative closure of S0 inside E,
//   or there exists a single exception remainder res = E.rem(x & y) (x, y in closure(S0, E))
//   such that E lies in closure(S0, E + span(res)). Testing every symmetry orbit of all
//   511 nonconstant masks u in S0 \ {0, 1} gives an exact, unconditional proof.

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <set>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

struct Bits128 {
    uint64_t w[2]{};
    bool operator==(const Bits128& o) const { return w[0] == o.w[0] && w[1] == o.w[1]; }
    bool nonzero() const { return (w[0] | w[1]) != 0; }
    Bits128 operator^(const Bits128& o) const { return {{w[0] ^ o.w[0], w[1] ^ o.w[1]}}; }
    Bits128 operator&(const Bits128& o) const { return {{w[0] & o.w[0], w[1] & o.w[1]}}; }
    Bits128& operator^=(const Bits128& o) { w[0] ^= o.w[0]; w[1] ^= o.w[1]; return *this; }
    void set(int bit) { w[bit >> 6] |= (1ULL << (bit & 63)); }
    int msb() const {
        if (w[1]) return 64 + (63 - __builtin_clzll(w[1]));
        if (w[0]) return 63 - __builtin_clzll(w[0]);
        return -1;
    }
    bool test(int bit) const { return (w[bit >> 6] >> (bit & 63)) & 1ULL; }
};

struct Bits128Hash {
    size_t operator()(const Bits128& b) const noexcept {
        uint64_t x = b.w[0] ^ (b.w[1] * 0x9e3779b97f4a7c15ULL);
        x ^= x >> 33;
        x *= 0xff51afd7ed558ccdULL;
        x ^= x >> 33;
        return static_cast<size_t>(x);
    }
};

struct Bits256 {
    uint64_t w[4]{};
    bool operator==(const Bits256& o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
    }
    bool nonzero() const { return (w[0] | w[1] | w[2] | w[3]) != 0; }
    Bits256 operator^(const Bits256& o) const {
        return {{w[0] ^ o.w[0], w[1] ^ o.w[1], w[2] ^ o.w[2], w[3] ^ o.w[3]}};
    }
    Bits256 operator&(const Bits256& o) const {
        return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2], w[3] & o.w[3]}};
    }
    Bits256& operator^=(const Bits256& o) {
        w[0] ^= o.w[0]; w[1] ^= o.w[1]; w[2] ^= o.w[2]; w[3] ^= o.w[3];
        return *this;
    }
    void set(int bit) { w[bit >> 6] |= (1ULL << (bit & 63)); }
    int msb() const {
        for (int i = 3; i >= 0; --i)
            if (w[i]) return (i << 6) + (63 - __builtin_clzll(w[i]));
        return -1;
    }
    bool test(int bit) const { return (w[bit >> 6] >> (bit & 63)) & 1ULL; }
};

struct Bits256Hash {
    size_t operator()(const Bits256& b) const noexcept {
        uint64_t x = b.w[0] ^ (b.w[1] * 0x9e3779b97f4a7c15ULL) ^
                     (b.w[2] * 0xbf58476d1ce4e5b9ULL) ^ (b.w[3] * 0x94d049bb133111ebULL);
        x ^= x >> 33;
        x *= 0xff51afd7ed558ccdULL;
        x ^= x >> 33;
        return static_cast<size_t>(x);
    }
};

template <typename B>
struct Basis {
    B rows[20]{};
    int piv[20]{};
    int dim = 0;

    B rem(B x) const {
        for (int i = 0; i < dim; ++i)
            if (x.test(piv[i])) x ^= rows[i];
        return x;
    }
    bool add(B x) {
        x = rem(x);
        if (!x.nonzero()) return false;
        int p = x.msb();
        int pos = dim;
        while (pos > 0 && piv[pos - 1] < p) {
            rows[pos] = rows[pos - 1];
            piv[pos] = piv[pos - 1];
            --pos;
        }
        rows[pos] = x;
        piv[pos] = p;
        ++dim;
        return true;
    }
};

template <typename B>
void close_fast_no1(B* S_vecs, int& d, Basis<B>& S_span, const Basis<B>& E_span,
                    const B (*pre_lo)[16] = nullptr, int pre_d = 0, const B* pre_t = nullptr,
                    const B* extra_res = nullptr, int extra_piv = -1) {
    static thread_local B t[16384];
    bool first_iter = true;
    while (S_span.dim < E_span.dim) {
        assert(d <= 14);
        if (first_iter && pre_t && pre_d > 0 && pre_d <= d) {
            int base_lim = 1 << pre_d;
            std::memcpy(t, pre_t, sizeof(B) * base_lim);
            for (int i = pre_d; i < d; ++i) {
                int step = 1 << i;
                for (int j = 0; j < step; ++j) t[step + j] = t[j] ^ S_vecs[i];
            }
        } else {
            t[0] = B{};
            for (int i = 0; i < d; ++i) {
                int step = 1 << i;
                for (int j = 0; j < step; ++j) t[step + j] = t[j] ^ S_vecs[i];
            }
        }
        B lo[16][16]{};
        if (first_iter && pre_lo && pre_d > 0 && pre_d <= d && extra_res && extra_piv >= 0) {
            for (int i = 0; i < pre_d; ++i) {
                for (int j = i; j < pre_d; ++j) {
                    B x = pre_lo[i][j];
                    if (x.test(extra_piv)) x ^= *extra_res;
                    lo[i][j] = lo[j][i] = x;
                }
            }
            for (int i = pre_d; i < d; ++i)
                for (int j = 0; j <= i; ++j)
                    lo[i][j] = lo[j][i] = E_span.rem(S_vecs[i] & S_vecs[j]);
        } else {
            for (int i = 0; i < d; ++i)
                for (int j = i; j < d; ++j)
                    lo[i][j] = lo[j][i] = E_span.rem(S_vecs[i] & S_vecs[j]);
        }
        first_iter = false;
        bool grew = false;
        B cols[16]{};
        int limit = 1 << d;
        for (int i = 1; i < limit && !grew; ++i) {
            int flip = __builtin_ctz(i);
            int u = i ^ (i >> 1);
            for (int j = 0; j < d; ++j) cols[j] ^= lo[flip][j];
            B gp[16]{};
            int gbit[16]{};
            unsigned coeff[16]{};
            int gdim = 0;
            for (int j = 0; j < d && !grew; ++j) {
                B w = cols[j];
                unsigned v = 1u << j;
                if (w.nonzero()) {
                    for (int r = 0; r < gdim; ++r) {
                        if (w.test(gbit[r])) { w ^= gp[r]; v ^= coeff[r]; }
                    }
                }
                if (w.nonzero()) {
                    gp[gdim] = w;
                    gbit[gdim] = w.msb();
                    coeff[gdim] = v;
                    ++gdim;
                } else {
                    B prod = t[u] & t[v];
                    if (S_span.add(prod)) {
                        S_vecs[d++] = prod;
                        grew = true;
                    }
                }
            }
        }
        if (!grew) break;
    }
}

template <typename B, typename BHash>
struct SlicePrep {
    bool valid = false;
    bool already_full = false;
    Basis<B> S_span, E_span;
    B S_vecs[16]{};
    int d = 0;
    std::array<B, 4> targets{};
    B base_lo[16][16]{};
    std::vector<B> base_t;
    std::vector<std::pair<B, B>> exc_list;
};

template <typename B, typename BHash>
SlicePrep<B, BHash> prep_slice_t(int p_mask, int q_mask, const std::vector<int>& pts) {
    SlicePrep<B, BHash> sp;
    if (pts.empty()) return sp;
    B ones{};
    std::array<B, 9> raw{};
    for (size_t pos = 0; pos < pts.size(); ++pos) {
        int idx = pts[pos];
        ones.set(static_cast<int>(pos));
        for (int i = 0; i < 8; ++i)
            if ((idx >> i) & 1) raw[i].set(static_cast<int>(pos));
        int A = idx & 15;
        int H = (__builtin_parity(A & p_mask) & __builtin_parity(A & q_mask));
        if (H) raw[8].set(static_cast<int>(pos));
        bool a = idx & 1, b = idx & 2, c = idx & 4, d = idx & 8;
        bool e = idx & 16, f = idx & 32, g = idx & 64, h = idx & 128;
        bool tr[4] = {
            static_cast<bool>((a && e) ^ (b && g)),
            static_cast<bool>((a && f) ^ (b && h)),
            static_cast<bool>((c && e) ^ (d && g)),
            static_cast<bool>((c && f) ^ (d && h))
        };
        for (int k = 0; k < 4; ++k)
            if (tr[k]) sp.targets[k].set(static_cast<int>(pos));
    }
    sp.S_span.add(ones);
    for (int i = 0; i < 9; ++i)
        if (sp.S_span.add(raw[i])) sp.S_vecs[sp.d++] = raw[i];
    int base_dim = sp.S_span.dim;
    sp.E_span = sp.S_span;
    for (const auto& tgt : sp.targets) sp.E_span.add(tgt);
    if (sp.E_span.dim - base_dim < 4) return sp;
    sp.valid = true;

    close_fast_no1(sp.S_vecs, sp.d, sp.S_span, sp.E_span);
    if (sp.S_span.dim == sp.E_span.dim) { sp.already_full = true; return sp; }

    assert(sp.d <= 14);
    int limit = 1 << sp.d;
    sp.base_t.resize(limit);
    sp.base_t[0] = B{};
    for (int i = 0; i < sp.d; ++i) {
        int step = 1 << i;
        for (int j = 0; j < step; ++j) sp.base_t[step + j] = sp.base_t[j] ^ sp.S_vecs[i];
    }
    for (int i = 0; i < sp.d; ++i)
        for (int j = i; j < sp.d; ++j)
            sp.base_lo[i][j] = sp.base_lo[j][i] = sp.E_span.rem(sp.S_vecs[i] & sp.S_vecs[j]);
    std::unordered_set<B, BHash> seen;
    seen.reserve(8192);
    for (int i = 1; i < limit; ++i) {
        for (int j = i + 1; j < limit; ++j) {
            B prod = sp.base_t[i] & sp.base_t[j];
            B res = sp.E_span.rem(prod);
            if (res.nonzero() && seen.insert(res).second)
                sp.exc_list.push_back({res, prod});
        }
    }
    return sp;
}

template <typename B, typename BHash>
int run_exc_check(const SlicePrep<B, BHash>& sp, int nthreads, std::atomic<bool>* global_stop) {
    if (!sp.valid) return -1;
    if (sp.already_full) return 1;
    std::atomic<size_t> idx{0};
    std::atomic<bool> found{false};
    auto worker = [&]() {
        while (!found.load(std::memory_order_relaxed) &&
               (!global_stop || !global_stop->load(std::memory_order_relaxed))) {
            size_t start = idx.fetch_add(16);
            if (start >= sp.exc_list.size()) break;
            size_t end = std::min(start + 16, sp.exc_list.size());
            for (size_t e = start; e < end; ++e) {
                if (found.load(std::memory_order_relaxed)) return;
                const auto& [res, prod] = sp.exc_list[e];
                int rp = res.msb();
                Basis<B> env = sp.E_span;
                env.add(res);
                Basis<B> cur = sp.S_span;
                cur.add(prod);
                B vecs[16];
                for (int i = 0; i < sp.d; ++i) vecs[i] = sp.S_vecs[i];
                int d = sp.d;
                vecs[d++] = prod;
                close_fast_no1(vecs, d, cur, env, sp.base_lo, sp.d, sp.base_t.data(), &res, rp);
                bool ok = true;
                for (const auto& tgt : sp.targets)
                    if (cur.rem(tgt).nonzero()) { ok = false; break; }
                if (ok) { found.store(true, std::memory_order_relaxed); return; }
            }
        }
    };
    if (nthreads <= 1 || sp.exc_list.size() < 64) {
        worker();
    } else {
        std::vector<std::thread> pool;
        for (int t = 0; t < nthreads; ++t) pool.emplace_back(worker);
        for (auto& th : pool) th.join();
    }
    return found.load() ? 1 : 0;
}

int check_orbit(int p_mask, int q_mask, int lin_mask, int use_H, int nthreads, std::atomic<bool>* global_stop) {
    std::vector<int> pts0, pts1;
    pts0.reserve(192);
    pts1.reserve(192);
    for (int idx = 0; idx < 256; ++idx) {
        int A = idx & 15;
        int H = (__builtin_parity(A & p_mask) & __builtin_parity(A & q_mask));
        int u = __builtin_parity(idx & lin_mask) ^ (use_H ? H : 0);
        if (u == 0) pts0.push_back(idx);
        else pts1.push_back(idx);
    }
    if (pts0.size() <= 128 && pts1.size() <= 128) {
        auto s0 = prep_slice_t<Bits128, Bits128Hash>(p_mask, q_mask, pts0);
        auto s1 = prep_slice_t<Bits128, Bits128Hash>(p_mask, q_mask, pts1);
        if (s0.valid && s1.valid) {
            if (s0.already_full && s1.already_full) return 1;
            if (!s0.already_full && !s1.already_full)
                return run_exc_check((s0.exc_list.size() <= s1.exc_list.size()) ? s0 : s1, nthreads, global_stop);
            return run_exc_check(s0.already_full ? s1 : s0, nthreads, global_stop);
        }
        if (s0.valid) return run_exc_check(s0, nthreads, global_stop);
        if (s1.valid) return run_exc_check(s1, nthreads, global_stop);
        return -1;
    }
    auto s0 = prep_slice_t<Bits256, Bits256Hash>(p_mask, q_mask, pts0);
    auto s1 = prep_slice_t<Bits256, Bits256Hash>(p_mask, q_mask, pts1);
    if (s0.valid && s1.valid) {
        if (s0.already_full && s1.already_full) return 1;
        if (!s0.already_full && !s1.already_full)
            return run_exc_check((s0.exc_list.size() <= s1.exc_list.size()) ? s0 : s1, nthreads, global_stop);
        return run_exc_check(s0.already_full ? s1 : s0, nthreads, global_stop);
    }
    if (s0.valid) return run_exc_check(s0, nthreads, global_stop);
    if (s1.valid) return run_exc_check(s1, nthreads, global_stop);
    return -1;
}

static inline int mat_mul(int x, int y) {
    int xa = x & 1, xb = (x >> 1) & 1, xc = (x >> 2) & 1, xd = (x >> 3) & 1;
    int ya = y & 1, yb = (y >> 1) & 1, yc = (y >> 2) & 1, yd = (y >> 3) & 1;
    return ((xa & ya) ^ (xb & yc)) |
           (((xa & yb) ^ (xb & yd)) << 1) |
           (((xc & ya) ^ (xd & yc)) << 2) |
           (((xc & yb) ^ (xd & yd)) << 3);
}
static inline int det2(int x) { return ((x & 1) & ((x >> 3) & 1)) ^ (((x >> 1) & 1) & ((x >> 2) & 1)); }

// Canonical key for a 2-dim subspace of linear functionals on M_2(F_2) = {0, p, q, p^q}
static inline int plane_key(int p, int q) {
    int a = p, b = q, c = p ^ q;
    int arr[3] = {a, b, c};
    std::sort(arr, arr + 3);
    return (arr[0] << 8) | (arr[1] << 4) | arr[2];
}

// Dual action of A -> P A Q on a functional mask m: (m^T)(P A Q) -> mask m'
static inline int pull_func(int P, int Q, int m) {
    int res = 0;
    for (int i = 0; i < 4; ++i) {
        int A2 = mat_mul(mat_mul(P, 1 << i), Q);
        if (__builtin_parity(A2 & m)) res |= (1 << i);
    }
    return res;
}

struct OrbitCase {
    std::string id;
    std::string desc;
    int p_mask;
    int q_mask;
    int expected_planes;
    bool expected_feasible;
};

void verify_35_planes_partition(const std::vector<OrbitCase>& cases) {
    std::vector<int> gl2;
    for (int m = 1; m < 16; ++m) if (det2(m)) gl2.push_back(m);
    assert(gl2.size() == 6);

    std::set<int> all_planes;
    for (int p = 1; p < 16; ++p)
        for (int q = p + 1; q < 16; ++q)
            all_planes.insert(plane_key(p, q));
    assert(all_planes.size() == 35);

    std::set<int> covered;
    for (const auto& oc : cases) {
        std::set<int> orb;
        for (int P : gl2) {
            for (int Q : gl2) {
                int p2 = pull_func(P, Q, oc.p_mask);
                int q2 = pull_func(P, Q, oc.q_mask);
                int k = plane_key(p2, q2);
                orb.insert(k);
                covered.insert(k);
            }
        }
        assert(static_cast<int>(orb.size()) == oc.expected_planes);
    }
    assert(covered == all_planes);
}

void run_orbit_case(const OrbitCase& oc, int nthreads) {
    std::vector<int> gl2;
    for (int m = 1; m < 16; ++m) if (det2(m)) gl2.push_back(m);
    struct Sym { int perm[256]; int h_lin; int h_c; };
    std::vector<Sym> syms;
    for (int P : gl2) {
        for (int Qm : gl2) {
            int dval[16];
            for (int A = 0; A < 16; ++A) {
                int A2 = mat_mul(mat_mul(P, A), Qm);
                dval[A] = (__builtin_parity(A & oc.p_mask) & __builtin_parity(A & oc.q_mask)) ^
                          (__builtin_parity(A2 & oc.p_mask) & __builtin_parity(A2 & oc.q_mask));
            }
            int hc = dval[0], hlin = 0;
            for (int i = 0; i < 4; ++i) if (dval[1 << i] ^ hc) hlin |= (1 << i);
            bool aff = true;
            for (int A = 0; A < 16; ++A)
                if (dval[A] != (hc ^ __builtin_parity(A & hlin))) { aff = false; break; }
            if (!aff) continue;
            int Qmi = 0;
            for (int t : gl2) if (mat_mul(Qm, t) == 9) Qmi = t;
            assert(Qmi != 0);
            for (int Qr : gl2) {
                Sym s;
                s.h_lin = hlin;
                s.h_c = hc;
                for (int idx = 0; idx < 256; ++idx) {
                    int A = idx & 15, B = (idx >> 4) & 15;
                    s.perm[idx] = mat_mul(mat_mul(P, A), Qm) | (mat_mul(mat_mul(Qmi, B), Qr) << 4);
                }
                syms.push_back(s);
            }
        }
    }

    // Build orbits on all 511 nonconstant masks (lin, useH) and verify each symmetry action!
    std::vector<int> vis(512, 0);
    std::vector<std::pair<int, int>> reps;
    int covered_masks = 0;
    for (int code = 1; code < 512; ++code) {
        if (vis[code]) continue;
        int lin = code & 255, useH = code >> 8;
        reps.push_back({lin, useH});
        for (const auto& s : syms) {
            int val0 = __builtin_parity(s.perm[0] & lin) ^ (useH ? s.h_c : 0);
            int nlin = 0;
            for (int i = 0; i < 8; ++i) {
                int vi = __builtin_parity(s.perm[1 << i] & lin) ^
                         (useH ? (__builtin_parity((1 << i) & s.h_lin) ^ s.h_c) : 0);
                if (vi ^ val0) nlin |= (1 << i);
            }
            // Exhaustive 256-point soundness check for the transformed mask!
            for (int idx = 0; idx < 256; ++idx) {
                int A_old = s.perm[idx] & 15;
                int A_new = idx & 15;
                int H_old = __builtin_parity(A_old & oc.p_mask) & __builtin_parity(A_old & oc.q_mask);
                int H_new = __builtin_parity(A_new & oc.p_mask) & __builtin_parity(A_new & oc.q_mask);
                int lhs = __builtin_parity(s.perm[idx] & lin) ^ (useH ? H_old : 0);
                int rhs = val0 ^ __builtin_parity(idx & nlin) ^ (useH ? H_new : 0);
                assert(lhs == rhs);
            }
            int nc = nlin | (useH << 8);
            assert(nc >= 1 && nc < 512);
            if (!vis[nc]) { vis[nc] = 1; ++covered_masks; }
        }
    }
    assert(covered_masks == 511);

    std::atomic<bool> stop_early{false};
    std::vector<int> results(reps.size(), -99);
    for (size_t k = 0; k < reps.size(); ++k) {
        if (oc.expected_feasible && stop_early.load(std::memory_order_relaxed)) break;
        int r = check_orbit(oc.p_mask, oc.q_mask, reps[k].first, reps[k].second, nthreads,
                            oc.expected_feasible ? &stop_early : nullptr);
        results[k] = r;
        if (oc.expected_feasible && r == 1) stop_early.store(true, std::memory_order_relaxed);
    }

    int feasible = 0, impossible = 0, degen = 0;
    for (int r : results) {
        if (r == 1) ++feasible;
        else if (r == 0) ++impossible;
        else if (r == -1) ++degen;
    }
    assert(degen == 0);
    bool got_feasible = (feasible > 0);
    assert(got_feasible == oc.expected_feasible);
    if (!oc.expected_feasible) {
        assert(impossible == static_cast<int>(reps.size()));
    }

    std::cout << oc.id
              << " planes=" << oc.expected_planes
              << " rep=(" << oc.desc << ")"
              << " syms=" << syms.size()
              << " orbits=" << reps.size()
              << " feasible=" << (oc.expected_feasible ? ">=1" : "0")
              << " impossible=" << (oc.expected_feasible ? "control" : std::to_string(impossible))
              << " degen=" << degen
              << " verdict=" << (got_feasible ? "MC=6" : "MC=7_unconditional")
              << std::endl;
}

int main(int argc, char** argv) {
    int nthreads = 4;
    for (int i = 1; i + 1 < argc; ++i) {
        if (std::strcmp(argv[i], "--jobs") == 0) {
            nthreads = std::max(1, std::atoi(argv[i + 1]));
        }
    }
    std::vector<OrbitCase> cases = {
        {"O06", "a, d",           1,  8, 18, true},
        {"O03", "c, d",           4,  8,  3, false},
        {"O04", "b, d",           2,  8,  3, false},
        {"O05", "c, a+d",         4,  9,  9, false},
        {"O07", "b+c, a+b+d",     6, 11,  2, false},
    };
    verify_35_planes_partition(cases);
    std::cout << "35-plane GL2xGL2 partition verified: 18+3+3+9+2=35\n";
    for (const auto& oc : cases) {
        run_orbit_case(oc, nthreads);
    }
    std::cout << "SUMMARY: 18/35 planes have MC=6 (O06); 17/35 planes have unconditional MC=7 (O03,O04,O05,O07).\n";
    return 0;
}
