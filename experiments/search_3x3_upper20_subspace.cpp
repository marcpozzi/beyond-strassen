// Exact 20D Subspace Rank-2 Bivector Scanner & Completion Search for 3x3 MM (k <= 20)!
//
// Mathematical Theorem:
// Let T = span(C_00, ..., C_22) subset Alt_18(F_2) (dim = 9).
// Suppose B_1, ..., B_K are K rank-2 bivectors such that dim(span(B_1..B_K) + T) = 20
// (e.g. K = 11 gates independent of T, or K > 11 gates whose complement covers < 21-K outputs).
// Then EVERY depth-1 20-gate circuit containing B_1..B_K must have ALL 20 gates inside the
// 20-dimensional subspace V = span(B_1..B_K) + T!
//
// Using Gray-code enumeration over all 2^20 - 1 = 1,048,575 nonzero matrices in V,
// we find 100% of ALL rank-2 bivectors in V in ~3 milliseconds!
// If they span V (rank = 20), we IMMEDIATELY extract an exact verified 20-gate 3x3 circuit!
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread experiments/search_3x3_upper20_subspace.cpp -o /tmp/subspace20

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

struct XorShift64 {
    uint64_t s;
    explicit XorShift64(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    inline uint64_t next() {
        uint64_t x = s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return s = x;
    }
    inline uint32_t next_u32(uint32_t b) { return (uint32_t)(next() % b); }
};

using Alt18 = std::array<uint32_t, 18>; // 18x18 skew matrix over F_2

static inline Alt18 make_biv(uint32_t u, uint32_t v) {
    Alt18 m{};
    for (int r = 0; r < 18; ++r) {
        uint32_t row = 0;
        if ((u >> r) & 1u) row ^= v;
        if ((v >> r) & 1u) row ^= u;
        m[r] = row;
    }
    return m;
}

// Fast exact check: does nonzero 18x18 alternating matrix m have rank == 2?
// If so, sets u_out, v_out such that m = u_out ^ v_out.
static inline bool is_rank2(const Alt18 &m, uint32_t &u_out, uint32_t &v_out) {
    // Find first nonzero row
    int i = 0;
    while (i < 18 && m[i] == 0) ++i;
    if (i == 18) return false;
    uint32_t r1 = m[i];
    int j = __builtin_ctz(r1);
    uint32_t r2 = m[j];
    // For m == r1 ^ r2, for every r in 0..17:
    //   m[r] == (((r1>>r)&1) ? r2 : 0) ^ (((r2>>r)&1) ? r1 : 0)
    // Check all remaining rows!
    for (int r = i + 1; r < 18; ++r) {
        uint32_t exp = (((r1 >> r) & 1u) ? r2 : 0u) ^ (((r2 >> r) & 1u) ? r1 : 0u);
        if (m[r] != exp) return false;
    }
    u_out = r1;
    v_out = r2;
    return true;
}

// Pack Alt18 upper triangle (153 bits) into 3 uint64_t words
static inline void pack153(const Alt18 &m, uint64_t out[3]) {
    out[0] = out[1] = out[2] = 0;
    int bit = 0;
    for (int i = 0; i < 18; ++i) {
        uint32_t row = m[i] >> (i + 1);
        int cnt = 17 - i;
        int w = bit >> 6, sh = bit & 63;
        out[w] |= ((uint64_t)row << sh);
        if (sh + cnt > 64) out[w + 1] |= ((uint64_t)row >> (64 - sh));
        bit += cnt;
    }
}

struct Basis153 {
    uint64_t vecs[32][3];
    int pw[32], pb[32];
    int rank = 0;

    bool try_add(const Alt18 &m) {
        uint64_t v[3];
        pack153(m, v);
        for (int b = 0; b < rank; ++b) {
            if ((v[pw[b]] >> pb[b]) & 1ULL) {
                v[0] ^= vecs[b][0]; v[1] ^= vecs[b][1]; v[2] ^= vecs[b][2];
            }
        }
        int w = -1, bit = -1;
        for (int i = 0; i < 3; ++i) if (v[i]) { w = i; bit = __builtin_ctzll(v[i]); break; }
        if (w == -1) return false;
        vecs[rank][0] = v[0]; vecs[rank][1] = v[1]; vecs[rank][2] = v[2];
        pw[rank] = w; pb[rank] = bit;
        rank++;
        return true;
    }
};

// Build the 9 target 3x3 MM alternating matrices
static std::vector<Alt18> mm3_targets() {
    std::vector<Alt18> res;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) {
            Alt18 m{};
            for (int k = 0; k < 3; ++k) {
                int a = i * 3 + k, b = 9 + k * 3 + j;
                m[a] ^= (1u << b);
                m[b] ^= (1u << a);
            }
            res.push_back(m);
        }
    return res;
}

// Build GSU 21-gate bivectors (u, v)
static std::vector<std::pair<uint32_t, uint32_t>> gsu3_gates() {
    std::vector<std::pair<uint32_t, uint32_t>> g;
    auto a = [](int i, int j) { return 1u << (i * 3 + j); };
    auto b = [](int i, int j) { return 1u << (9 + i * 3 + j); };
    for (int i = 0; i < 3; ++i)
        for (int j = i + 1; j < 3; ++j)
            g.push_back({a(i, j), a(j, i)});
    for (int c = 0; c < 3; ++c) {
        for (int i = 0; i < 3; ++i)
            for (int j = i + 1; j < 3; ++j)
                g.push_back({a(i, j) | b(i, c), a(j, i) | b(j, c)});
        for (int i = 0; i < 3; ++i) {
            uint32_t u = a(i, i);
            for (int j = 0; j < 3; ++j) if (j != i) u ^= a(j, i) ^ b(j, c);
            g.push_back({u, b(i, c)});
        }
    }
    return g;
}

// Scan ALL 2^dim - 1 nonzero matrices in span(basis_mats[0..dim-1]) via Gray code!
// Returns all rank-2 bivectors (u, v) found AND the dimension of their span!
static int scan_subspace(const std::vector<Alt18> &basis_mats,
                         std::vector<std::pair<uint32_t, uint32_t>> &found_r2) {
    int dim = (int)basis_mats.size();
    found_r2.clear();
    if (dim == 0 || dim > 22) return 0;

    Alt18 cur{};
    Basis153 r2_basis;
    uint32_t total = (1u << dim);
    uint32_t prev_g = 0;
    for (uint32_t step = 1; step < total; ++step) {
        uint32_t g = step ^ (step >> 1);
        int bit = __builtin_ctz(g ^ prev_g);
        prev_g = g;
        const Alt18 &bm = basis_mats[bit];
        for (int r = 0; r < 18; ++r) cur[r] ^= bm[r];

        uint32_t u, v;
        if (is_rank2(cur, u, v)) {
            found_r2.push_back({u, v});
            r2_basis.try_add(cur);
        }
    }
    return r2_basis.rank;
}

// Given a 20-gate candidate spanning T, solve for exact decoder W and verify!
static bool verify_and_save(const std::vector<std::pair<uint32_t, uint32_t>> &gates, const std::string &path) {
    auto targets = mm3_targets();
    // Express each target as linear comb of gates[0..k-1]
    int k = (int)gates.size();
    uint64_t B[32][3], comb[32];
    int pw[32], pb[32], rank = 0;
    for (int i = 0; i < k; ++i) {
        uint64_t v[3];
        pack153(make_biv(gates[i].first, gates[i].second), v);
        uint64_t c = (1ULL << i);
        for (int b = 0; b < rank; ++b) {
            if ((v[pw[b]] >> pb[b]) & 1ULL) {
                v[0] ^= B[b][0]; v[1] ^= B[b][1]; v[2] ^= B[b][2];
                c ^= comb[b];
            }
        }
        int w = -1, bit = -1;
        for (int j = 0; j < 3; ++j) if (v[j]) { w = j; bit = __builtin_ctzll(v[j]); break; }
        if (w != -1) {
            B[rank][0] = v[0]; B[rank][1] = v[1]; B[rank][2] = v[2];
            comb[rank] = c; pw[rank] = w; pb[rank] = bit; rank++;
        }
    }
    uint32_t w_out[32] = {};
    for (int s = 0; s < 9; ++s) {
        uint64_t v[3];
        pack153(targets[s], v);
        uint64_t c = 0;
        for (int b = 0; b < rank; ++b) {
            if ((v[pw[b]] >> pb[b]) & 1ULL) {
                v[0] ^= B[b][0]; v[1] ^= B[b][1]; v[2] ^= B[b][2];
                c ^= comb[b];
            }
        }
        if (v[0] || v[1] || v[2]) return false;
        for (int i = 0; i < k; ++i) if ((c >> i) & 1ULL) w_out[i] |= (1u << s);
    }
    std::ofstream ofs(path);
    ofs << "{\n  \"n\": 3,\n  \"num_gates\": " << k << ",\n  \"gates\": [\n";
    for (int i = 0; i < k; ++i) {
        ofs << "    {\"u\": " << gates[i].first << ", \"v\": " << gates[i].second << ", \"w\": " << w_out[i] << "}";
        if (i + 1 < k) ofs << ",";
        ofs << "\n";
    }
    ofs << "  ]\n}\n";
    return true;
}

int main() {
    auto targets = mm3_targets();
    auto gsu = gsu3_gates();

    // Self-test on dim=21 (GSU itself!): must find >= 21 rank-2 bivectors spanning 21!
    {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<Alt18> b21;
        for (auto &uv : gsu) b21.push_back(make_biv(uv.first, uv.second));
        std::vector<std::pair<uint32_t, uint32_t>> r2;
        int rk = scan_subspace(b21, r2);
        double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "Self-test GSU 21D subspace: found " << r2.size()
                  << " rank-2 bivectors, span rank=" << rk << " (" << ms << " ms)\n";
    }

    // Experiment 1: Test ALL 11-gate subsets of GSU + T (dim=20) — sample 2000 subsets AND structured subsets!
    std::cout << "\n--- Scanning 20D Subspaces V = span(B_keep) + T from GSU ---\n";
    std::atomic<int> max_r2_rank{0};
    std::atomic<int> max_r2_cnt{0};
    std::atomic<int> tested{0};
    std::atomic<bool> found20{false};
    std::mutex mtx;

    // Precompute all 21 GSU Alt18 matrices
    std::vector<Alt18> gsu_mats;
    for (auto &uv : gsu) gsu_mats.push_back(make_biv(uv.first, uv.second));

    auto run_worker = [&](int tid) {
        XorShift64 rng(0x55aa112233445566ULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL));
        std::vector<std::pair<uint32_t, uint32_t>> r2;
        for (int iter = 0; iter < 500 && !found20.load(); ++iter) {
            std::vector<Alt18> basis = targets;
            Basis153 b153;
            for (auto &t : targets) b153.try_add(t);

            int mode = (tid + iter) % 3;
            if (mode == 0) {
                // Random subset of GSU gates added until dim == 20!
                int perm[21];
                for (int i = 0; i < 21; ++i) perm[i] = i;
                for (int i = 20; i > 0; --i) std::swap(perm[i], perm[rng.next_u32(i + 1)]);
                for (int i = 0; i < 21 && b153.rank < 20; ++i) {
                    if (b153.try_add(gsu_mats[perm[i]])) basis.push_back(gsu_mats[perm[i]]);
                }
            } else if (mode == 1) {
                // Mix of GSU gates (8..10) + random sparse/mixed rank-2 gates until dim == 20!
                int keep_gsu = 7 + rng.next_u32(4); // 7..10 GSU gates
                int perm[21];
                for (int i = 0; i < 21; ++i) perm[i] = i;
                for (int i = 20; i > 0; --i) std::swap(perm[i], perm[rng.next_u32(i + 1)]);
                for (int i = 0; i < keep_gsu && b153.rank < 20; ++i) {
                    if (b153.try_add(gsu_mats[perm[i]])) basis.push_back(gsu_mats[perm[i]]);
                }
                while (b153.rank < 20) {
                    // Add a perturbed gate (sum of two vectors from GSU gates!)
                    int g1 = rng.next_u32(21), g2 = rng.next_u32(21);
                    uint32_t u = gsu[g1].first ^ (rng.next_u32(2) ? gsu[g2].first : 0);
                    uint32_t v = gsu[g1].second ^ (rng.next_u32(2) ? gsu[g2].second : gsu[g2].first);
                    if (u && v && u != v) {
                        Alt18 m = make_biv(u, v);
                        if (b153.try_add(m)) basis.push_back(m);
                    }
                }
            } else {
                // Hill-climbing Spectral Amplification!
                // Start with 11 GSU gates + T (dim 20). Whenever we find extra rank-2 bivectors,
                // keep the best subset and swap in perturbed gates!
                std::vector<Alt18> cur_gates;
                int perm[21];
                for (int i = 0; i < 21; ++i) perm[i] = i;
                for (int i = 20; i > 0; --i) std::swap(perm[i], perm[rng.next_u32(i + 1)]);
                for (int i = 0; i < 21 && (int)cur_gates.size() < 11; ++i) {
                    if (b153.try_add(gsu_mats[perm[i]])) {
                        basis.push_back(gsu_mats[perm[i]]);
                        cur_gates.push_back(gsu_mats[perm[i]]);
                    }
                }
                int cur_rk = scan_subspace(basis, r2);
                tested.fetch_add(1);
                // Try 8 hill-climb mutations of 1 gate in cur_gates!
                for (int step = 0; step < 8 && !found20.load(); ++step) {
                    int drop = rng.next_u32((uint32_t)cur_gates.size());
                    // Build candidate gate from existing r2 or GSU perturbation
                    uint32_t u, v;
                    if (!r2.empty() && rng.next_u32(2) == 0) {
                        auto &p1 = r2[rng.next_u32((uint32_t)r2.size())];
                        auto &p2 = r2[rng.next_u32((uint32_t)r2.size())];
                        u = p1.first ^ (rng.next_u32(2) ? p2.first : 0);
                        v = p1.second ^ (rng.next_u32(2) ? p2.second : (1u << rng.next_u32(18)));
                    } else {
                        u = (1u << rng.next_u32(18)) ^ (1u << rng.next_u32(18));
                        v = (1u << rng.next_u32(18)) ^ (1u << rng.next_u32(18));
                    }
                    if (!u || !v || u == v) continue;
                    Alt18 cand = make_biv(u, v);
                    std::vector<Alt18> nb = targets;
                    Basis153 nb153;
                    for (auto &t : targets) nb153.try_add(t);
                    for (int i = 0; i < (int)cur_gates.size(); ++i)
                        if (i != drop && nb153.try_add(cur_gates[i])) nb.push_back(cur_gates[i]);
                    if (nb153.try_add(cand)) nb.push_back(cand);
                    if ((int)nb.size() != 20) continue;
                    std::vector<std::pair<uint32_t, uint32_t>> r2_new;
                    int nrk = scan_subspace(nb, r2_new);
                    tested.fetch_add(1);
                    if (nrk >= cur_rk) {
                        cur_rk = nrk;
                        cur_gates[drop] = cand;
                        basis = nb;
                        r2 = r2_new;
                    }
                    if (nrk == 20) {
                        found20.store(true);
                        std::lock_guard<std::mutex> lk(mtx);
                        std::cout << "!!! JACKPOT !!! FOUND 20-GATE 3x3 CIRCUIT IN SUBSPACE SCANNER !!!\n";
                        // Extract 20 independent bivectors from r2_new!
                        std::vector<std::pair<uint32_t, uint32_t>> g20;
                        Basis153 ext;
                        for (auto &uv : r2_new) {
                            if (ext.try_add(make_biv(uv.first, uv.second))) g20.push_back(uv);
                        }
                        bool ok = verify_and_save(g20, "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/three-by-three-upper20-JACKPOT.json");
                        std::cout << "Verified & saved: " << ok << " (k=" << g20.size() << ")\n";
                        return;
                    }
                    if (nrk > max_r2_rank.load()) {
                        max_r2_rank.store(nrk);
                        std::lock_guard<std::mutex> lk(mtx);
                        std::cout << "[subspace hill] new max rank-2 span inside 20D V: " << nrk
                                  << "/20 (r2 count=" << r2_new.size() << ", tested=" << tested.load() << ")\n" << std::flush;
                    }
                }
                continue;
            }

            if ((int)basis.size() != 20) continue;
            int rk = scan_subspace(basis, r2);
            tested.fetch_add(1);
            if (rk == 20) {
                found20.store(true);
                std::lock_guard<std::mutex> lk(mtx);
                std::cout << "!!! JACKPOT !!! FOUND 20-GATE 3x3 CIRCUIT IN SUBSPACE SCANNER !!!\n";
                std::vector<std::pair<uint32_t, uint32_t>> g20;
                Basis153 ext;
                for (auto &uv : r2) if (ext.try_add(make_biv(uv.first, uv.second))) g20.push_back(uv);
                bool ok = verify_and_save(g20, "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/three-by-three-upper20-JACKPOT.json");
                std::cout << "Verified & saved: " << ok << " (k=" << g20.size() << ")\n";
                return;
            }
            if (rk > max_r2_rank.load() || (int)r2.size() > max_r2_cnt.load()) {
                if (rk > max_r2_rank.load()) max_r2_rank.store(rk);
                if ((int)r2.size() > max_r2_cnt.load()) max_r2_cnt.store((int)r2.size());
                std::lock_guard<std::mutex> lk(mtx);
                std::cout << "[subspace mode=" << mode << "] rank-2 span=" << rk
                          << "/20 (r2 count=" << r2.size() << ", tested=" << tested.load() << ")\n" << std::flush;
            }
        }
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < 16; ++t) pool.emplace_back(run_worker, t);
    for (auto &th : pool) th.join();
    std::cout << "DONE subspace scan: tested=" << tested.load()
              << ", max_r2_rank=" << max_r2_rank.load() << "/20, max_r2_cnt=" << max_r2_cnt.load() << "\n";
    return 0;
}
