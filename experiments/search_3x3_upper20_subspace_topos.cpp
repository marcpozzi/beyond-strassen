// Exact 20D Subspace Rank-2 Scanner across ALL discovered 21-gate 3x3 topologies (GSU + topo-2..5)!
// Tests BOTH exact subsets of each topology AND random 1-2 gate cross-topology mixes!
// Compile: clang++ -O3 -march=native -std=c++20 -pthread experiments/search_3x3_upper20_subspace_topos.cpp -o /tmp/subspace20_topos

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

struct XorShift64 {
    uint64_t s;
    explicit XorShift64(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    inline uint64_t next() { uint64_t x = s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return s = x; }
    inline uint32_t next_u32(uint32_t b) { return (uint32_t)(next() % b); }
};

using Alt18 = std::array<uint32_t, 18>;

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

static inline bool is_rank2(const Alt18 &m, uint32_t &u_out, uint32_t &v_out) {
    int i = 0;
    while (i < 18 && m[i] == 0) ++i;
    if (i == 18) return false;
    uint32_t r1 = m[i];
    int j = __builtin_ctz(r1);
    uint32_t r2 = m[j];
    for (int r = i + 1; r < 18; ++r) {
        uint32_t exp = (((r1 >> r) & 1u) ? r2 : 0u) ^ (((r2 >> r) & 1u) ? r1 : 0u);
        if (m[r] != exp) return false;
    }
    u_out = r1; v_out = r2;
    return true;
}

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
        uint64_t v[3]; pack153(m, v);
        for (int b = 0; b < rank; ++b)
            if ((v[pw[b]] >> pb[b]) & 1ULL) { v[0] ^= vecs[b][0]; v[1] ^= vecs[b][1]; v[2] ^= vecs[b][2]; }
        int w = -1, bit = -1;
        for (int i = 0; i < 3; ++i) if (v[i]) { w = i; bit = __builtin_ctzll(v[i]); break; }
        if (w == -1) return false;
        vecs[rank][0] = v[0]; vecs[rank][1] = v[1]; vecs[rank][2] = v[2];
        pw[rank] = w; pb[rank] = bit; rank++;
        return true;
    }
};

static std::vector<Alt18> mm3_targets() {
    std::vector<Alt18> res;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) {
            Alt18 m{};
            for (int k = 0; k < 3; ++k) {
                int a = i * 3 + k, b = 9 + k * 3 + j;
                m[a] ^= (1u << b); m[b] ^= (1u << a);
            }
            res.push_back(m);
        }
    return res;
}

static std::vector<std::pair<uint32_t, uint32_t>> load_gates(const std::string &path) {
    std::vector<std::pair<uint32_t, uint32_t>> res;
    std::ifstream ifs(path);
    std::string line;
    while (std::getline(ifs, line)) {
        uint32_t u = 0, v = 0, w = 0;
        if (std::sscanf(line.c_str(), " {\"u\": %u, \"v\": %u, \"w\": %u}", &u, &v, &w) == 3)
            res.push_back({u, v});
    }
    return res;
}

static int scan_subspace(const std::vector<Alt18> &basis_mats, std::vector<std::pair<uint32_t, uint32_t>> &found_r2) {
    int dim = (int)basis_mats.size();
    found_r2.clear();
    Alt18 cur{};
    Basis153 r2_basis;
    uint32_t total = (1u << dim), prev_g = 0;
    for (uint32_t step = 1; step < total; ++step) {
        uint32_t g = step ^ (step >> 1);
        int bit = __builtin_ctz(g ^ prev_g);
        prev_g = g;
        const Alt18 &bm = basis_mats[bit];
        for (int r = 0; r < 18; ++r) cur[r] ^= bm[r];
        uint32_t u, v;
        if (is_rank2(cur, u, v)) { found_r2.push_back({u, v}); r2_basis.try_add(cur); }
    }
    return r2_basis.rank;
}

int main() {
    auto targets = mm3_targets();
    std::vector<std::string> files = {
        "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/three-by-three-upper20-v4-topo-2.json",
        "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/three-by-three-upper20-v4-topo-3.json",
        "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/three-by-three-upper20-v4-topo-4.json",
        "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/three-by-three-upper20-v4-topo-5.json",
    };
    std::vector<std::vector<Alt18>> topos;
    std::vector<Alt18> all_gates;
    for (auto &f : files) {
        auto gs = load_gates(f);
        if (gs.size() == 21) {
            std::vector<Alt18> ms;
            for (auto &uv : gs) { Alt18 m = make_biv(uv.first, uv.second); ms.push_back(m); all_gates.push_back(m); }
            topos.push_back(ms);
            std::vector<std::pair<uint32_t, uint32_t>> r2;
            int rk = scan_subspace(ms, r2);
            std::cout << f.substr(f.rfind('/') + 1) << " 21D scan: r2_count=" << r2.size() << " span=" << rk << "\n";
        }
    }

    // Scan 20D subspaces formed from each topology AND cross-topology mixes!
    std::atomic<int> max_rk{0}, tested{0};
    std::atomic<bool> found20{false};
    std::mutex mtx;

    auto worker = [&](int tid) {
        XorShift64 rng(0x987654321ULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL));
        std::vector<std::pair<uint32_t, uint32_t>> r2;
        for (int it = 0; it < 600 && !found20.load(); ++it) {
            std::vector<Alt18> basis = targets;
            Basis153 b153;
            for (auto &t : targets) b153.try_add(t);
            if (it % 2 == 0) {
                auto &tp = topos[rng.next_u32((uint32_t)topos.size())];
                int perm[21]; for (int i = 0; i < 21; ++i) perm[i] = i;
                for (int i = 20; i > 0; --i) std::swap(perm[i], perm[rng.next_u32(i + 1)]);
                for (int i = 0; i < 21 && b153.rank < 20; ++i)
                    if (b153.try_add(tp[perm[i]])) basis.push_back(tp[perm[i]]);
            } else {
                // Cross-topology mix!
                while (b153.rank < 20) {
                    const Alt18 &m = all_gates[rng.next_u32((uint32_t)all_gates.size())];
                    if (b153.try_add(m)) basis.push_back(m);
                }
            }
            if (basis.size() != 20) continue;
            int rk = scan_subspace(basis, r2);
            tested.fetch_add(1);
            if (rk == 20) {
                found20.store(true);
                std::lock_guard<std::mutex> lk(mtx);
                std::cout << "!!! JACKPOT 20-GATE 3x3 FOUND FROM TOPO SUBSPACE !!!\n";
                return;
            }
            if (rk > max_rk.load()) {
                max_rk.store(rk);
                std::lock_guard<std::mutex> lk(mtx);
                std::cout << "[topo-subspace] new max rank-2 span=" << rk << "/20 (r2=" << r2.size() << " tested=" << tested.load() << ")\n" << std::flush;
            }
        }
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < 4; ++t) pool.emplace_back(worker, t);
    for (auto &th : pool) th.join();
    std::cout << "DONE topo-subspace: tested=" << tested.load() << " max_rk=" << max_rk.load() << "/20\n";
    return 0;
}
