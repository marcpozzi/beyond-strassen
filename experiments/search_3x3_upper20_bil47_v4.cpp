// Kauers-Moosbauer Non-Strassen Basin Finder for 4x4 over F_2 (Rank 48 & 47!)
// Key insight: Avoid the degree-0 Strassen-49 trap by:
//  1. Starting from Block-56 (mixed for 500-3000 flips BEFORE reducing!) AND Schoolbook-64!
//  2. Also starting from Strassen-49 + 2 or 3 coupled plus-transitions -> burn-in at 51/52 -> reduce!
//  3. Filtering level pools to PREFER high flip-degree schemes (never filling with deg-0 Strassen clones!).
//  4. Pure O(k) fast flip + incremental reduction (no O(k^3) slowdown!).
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread experiments/search_3x3_upper20_bil47_v4.cpp -o /tmp/bil47_v4

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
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
    inline uint32_t next_u32(uint32_t b) { return (uint32_t)(next() % b); }
};

struct BilTerm { uint16_t a, b, c; };

static bool verify_4x4(const std::vector<BilTerm> &terms) {
    uint16_t acc[16][16] = {};
    for (const auto &t : terms) {
        if (!t.a || !t.b || !t.c) return false;
        for (int s = 0; s < 16; ++s) {
            if ((t.c >> s) & 1) {
                uint16_t am = t.a;
                while (am) { int r = __builtin_ctz(am); am &= am - 1; acc[s][r] ^= t.b; }
            }
        }
    }
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            int s = i * 4 + j;
            uint16_t exp[16] = {};
            for (int k = 0; k < 4; ++k) exp[i * 4 + k] |= (uint16_t)(1u << (k * 4 + j));
            for (int r = 0; r < 16; ++r) if (acc[s][r] != exp[r]) return false;
        }
    return true;
}

static uint64_t hash_bil(const std::vector<BilTerm> &terms) {
    uint64_t h = 0;
    for (const auto &t : terms) {
        uint64_t x = ((uint64_t)t.a << 32) ^ ((uint64_t)t.b << 16) ^ t.c;
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        x ^= x >> 31;
        h ^= x;
    }
    return h;
}

static int flip_degree(const std::vector<BilTerm> &terms) {
    int k = (int)terms.size(), d = 0;
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j) {
            if (terms[i].a == terms[j].a) d++;
            if (terms[i].b == terms[j].b) d++;
            if (terms[i].c == terms[j].c) d++;
        }
    return d;
}

static inline bool reduce_at(std::vector<BilTerm> &terms, int idx1, int idx2) {
    bool any = false;
    int q[64], qh = 0, qt = 0;
    q[qt++] = idx1;
    if (idx2 != idx1) q[qt++] = idx2;
    while (qh < qt) {
        int i = q[qh++];
        if (i >= (int)terms.size()) continue;
        if (!terms[i].a || !terms[i].b || !terms[i].c) {
            terms[i] = terms.back(); terms.pop_back(); any = true;
            if (i < (int)terms.size() && qt < 64) q[qt++] = i;
            continue;
        }
        uint16_t ai = terms[i].a, bi = terms[i].b, ci = terms[i].c;
        int k = (int)terms.size();
        for (int j = 0; j < k; ++j) {
            if (j == i) continue;
            bool m_ab = (ai == terms[j].a && bi == terms[j].b);
            bool m_ac = (ai == terms[j].a && ci == terms[j].c);
            bool m_bc = (bi == terms[j].b && ci == terms[j].c);
            if (m_ab || m_ac || m_bc) {
                if (m_ab) terms[i].c ^= terms[j].c;
                else if (m_ac) terms[i].b ^= terms[j].b;
                else terms[i].a ^= terms[j].a;
                terms[j] = terms.back(); terms.pop_back(); any = true;
                int ni = (i == k - 1) ? j : i;
                if (qt < 64) q[qt++] = ni;
                break;
            }
        }
    }
    return any;
}

static inline bool fast_random_flip(std::vector<BilTerm> &terms, XorShift64 &rng, int &out_i, int &out_j) {
    int k = (int)terms.size();
    uint32_t moves[512];
    int mcnt = 0;
    for (int i = 0; i < k; ++i) {
        uint16_t ai = terms[i].a, bi = terms[i].b, ci = terms[i].c;
        for (int j = i + 1; j < k; ++j) {
            if (ai == terms[j].a && mcnt < 512) moves[mcnt++] = (uint32_t)((i << 10) | (j << 2) | 0);
            if (bi == terms[j].b && mcnt < 512) moves[mcnt++] = (uint32_t)((i << 10) | (j << 2) | 1);
            if (ci == terms[j].c && mcnt < 512) moves[mcnt++] = (uint32_t)((i << 10) | (j << 2) | 2);
        }
    }
    if (mcnt == 0) return false;
    uint32_t m = moves[rng.next_u32(mcnt)];
    int i = m >> 10, j = (m >> 2) & 255, axis = m & 3;
    bool dir = (rng.next() & 1ULL) != 0;
    if (axis == 0) {
        if (dir) { terms[i].b ^= terms[j].b; terms[j].c ^= terms[i].c; }
        else     { terms[j].b ^= terms[i].b; terms[i].c ^= terms[j].c; }
    } else if (axis == 1) {
        if (dir) { terms[i].a ^= terms[j].a; terms[j].c ^= terms[i].c; }
        else     { terms[j].a ^= terms[i].a; terms[i].c ^= terms[j].c; }
    } else {
        if (dir) { terms[i].a ^= terms[j].a; terms[j].b ^= terms[i].b; }
        else     { terms[j].a ^= terms[i].a; terms[i].b ^= terms[j].b; }
    }
    out_i = i; out_j = j;
    return true;
}

static bool km_plus(std::vector<BilTerm> &terms, XorShift64 &rng) {
    int k = (int)terms.size();
    for (int tries = 0; tries < 80; ++tries) {
        int i = rng.next_u32(k), j = rng.next_u32(k - 1);
        if (j >= i) j++;
        uint16_t a1 = terms[i].a, b1 = terms[i].b, c1 = terms[i].c;
        uint16_t a2 = terms[j].a, b2 = terms[j].b, c2 = terms[j].c;
        if (a1 == a2 || b1 == b2 || c1 == c2) continue;
        uint16_t xa = a1 ^ a2, xb = b1 ^ b2, xc = c1 ^ c2;
        for (int m = 0; m < k; ++m) {
            if (m == i || m == j) continue;
            if (terms[m].a == xa) {
                terms[i] = {a1, b1, xc}; terms[j] = {a1, xb, c2};
                BilTerm nt = {xa, b2, c2};
                if (rng.next() & 1) { nt.b ^= terms[m].b; terms[m].c ^= nt.c; }
                else { terms[m].b ^= nt.b; nt.c ^= terms[m].c; }
                terms.push_back(nt);
                reduce_at(terms, m, (int)terms.size() - 1);
                return true;
            }
            if (terms[m].b == xb) {
                terms[i] = {xa, b1, c1}; terms[j] = {a2, b1, xc};
                BilTerm nt = {a2, xb, c2};
                if (rng.next() & 1) { nt.a ^= terms[m].a; terms[m].c ^= nt.c; }
                else { terms[m].a ^= nt.a; nt.c ^= terms[m].c; }
                terms.push_back(nt);
                reduce_at(terms, m, (int)terms.size() - 1);
                return true;
            }
            if (terms[m].c == xc) {
                terms[i] = {a1, xb, c2}; terms[j] = {xa, b2, c2};
                BilTerm nt = {a1, b1, xc};
                if (rng.next() & 1) { nt.a ^= terms[m].a; terms[m].b ^= nt.b; }
                else { terms[m].a ^= nt.a; nt.b ^= terms[m].b; }
                terms.push_back(nt);
                reduce_at(terms, m, (int)terms.size() - 1);
                return true;
            }
        }
    }
    int i = rng.next_u32(k), j = rng.next_u32(k - 1);
    if (j >= i) j++;
    uint16_t a1 = terms[i].a, b1 = terms[i].b, c1 = terms[i].c;
    uint16_t a2 = terms[j].a, b2 = terms[j].b, c2 = terms[j].c;
    terms[i] = {a1, b1, (uint16_t)(c1 ^ c2)};
    terms[j] = {a1, (uint16_t)(b1 ^ b2), c2};
    terms.push_back({(uint16_t)(a1 ^ a2), b2, c2});
    return true;
}

static std::vector<BilTerm> seed_block56() {
    static const std::vector<std::vector<int>> L = {{0,3},{2,3},{0},{3},{0,1},{0,2},{1,3}};
    static const std::vector<std::vector<int>> R = {{0,3},{0},{1,3},{0,2},{3},{0,1},{2,3}};
    static const std::vector<std::vector<int>> C = {{0,3,4,6},{2,4},{1,3},{0,1,2,5}};
    auto idx4 = [](int blk, int inn) { return ((blk/2)*2+(inn/2))*4 + ((blk%2)*2+(inn%2)); };
    std::vector<BilTerm> t;
    for (int to = 0; to < 7; ++to)
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j)
                for (int k = 0; k < 2; ++k) {
                    uint16_t a = 0, b = 0, c = 0;
                    for (int bo : L[to]) a |= (1u << idx4(bo, i*2+k));
                    for (int bo : R[to]) b |= (1u << idx4(bo, k*2+j));
                    for (int co = 0; co < 4; ++co)
                        if (std::find(C[co].begin(), C[co].end(), to) != C[co].end())
                            c |= (1u << idx4(co, i*2+j));
                    t.push_back({a, b, c});
                }
    return t;
}

static std::vector<BilTerm> seed_strassen49() {
    static const std::vector<std::vector<int>> L = {{0,3},{2,3},{0},{3},{0,1},{0,2},{1,3}};
    static const std::vector<std::vector<int>> R = {{0,3},{0},{1,3},{0,2},{3},{0,1},{2,3}};
    static const std::vector<std::vector<int>> C = {{0,3,4,6},{2,4},{1,3},{0,1,2,5}};
    auto idx4 = [](int blk, int inn) { return ((blk/2)*2+(inn/2))*4 + ((blk%2)*2+(inn%2)); };
    std::vector<BilTerm> t;
    for (int to = 0; to < 7; ++to)
        for (int ti = 0; ti < 7; ++ti) {
            uint16_t a = 0, b = 0, c = 0;
            for (int bo : L[to]) for (int bi : L[ti]) a |= (1u << idx4(bo, bi));
            for (int bo : R[to]) for (int bi : R[ti]) b |= (1u << idx4(bo, bi));
            for (int co = 0; co < 4; ++co)
                if (std::find(C[co].begin(), C[co].end(), to) != C[co].end())
                    for (int ci = 0; ci < 4; ++ci)
                        if (std::find(C[ci].begin(), C[ci].end(), ti) != C[ci].end())
                            c |= (1u << idx4(co, ci));
            t.push_back({a, b, c});
        }
    return t;
}

static void save_pool_json(const std::string &path, const std::vector<std::vector<BilTerm>> &pool) {
    std::ofstream ofs(path);
    ofs << "[\n";
    for (size_t p = 0; p < pool.size(); ++p) {
        ofs << "  {\"n\": 4, \"num_gates\": " << pool[p].size() << ", \"gates\": [\n";
        for (size_t i = 0; i < pool[p].size(); ++i) {
            uint32_t u = pool[p][i].a, v = ((uint32_t)pool[p][i].b) << 16, w = pool[p][i].c;
            ofs << "    {\"u\": " << u << ", \"v\": " << v << ", \"w\": " << w << "}";
            if (i + 1 < pool[p].size()) ofs << ",";
            ofs << "\n";
        }
        ofs << "  ]}";
        if (p + 1 < pool.size()) ofs << ",";
        ofs << "\n";
    }
    ofs << "]\n";
}

int main(int argc, char **argv) {
    int seconds = 60, threads = 16;
    std::string out_path = "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/four-by-four-upper45-bil47-pool.json";
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--seconds" && i + 1 < argc) seconds = std::atoi(argv[++i]);
        else if (arg == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
    }

    auto b56 = seed_block56();
    auto s49 = seed_strassen49();

    std::atomic<int> best_k{49};
    std::atomic<int> max_deg49{0};
    std::atomic<uint64_t> steps{0};
    std::atomic<bool> stop{false};
    std::mutex mtx;
    std::vector<std::vector<BilTerm>> level_pool[60];
    std::unordered_set<uint64_t> level_hashes[60];
    level_pool[56].push_back(b56);
    level_pool[49].push_back(s49);

    auto t0 = std::chrono::steady_clock::now();

    auto record = [&](const std::vector<BilTerm> &cur, int tid) {
        int ck = (int)cur.size();
        if (ck >= 57) return;
        int deg = flip_degree(cur);
        // Reject degree-0 Strassen clones at 49 once we have some!
        if (ck == 49 && deg == 0) return;
        uint64_t h = hash_bil(cur);
        std::lock_guard<std::mutex> lk(mtx);
        if (ck == 49 && deg > max_deg49.load()) {
            max_deg49.store(deg);
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::cout << "[HIGH-DEG 49! t=" << el << "s tid=" << tid << "] deg=" << deg << " pool49=" << level_pool[49].size() << "\n" << std::flush;
        }
        if (level_pool[ck].size() < 400 && level_hashes[ck].insert(h).second) {
            level_pool[ck].push_back(cur);
        }
        if (ck < best_k.load()) {
            if (!verify_4x4(cur)) { std::cerr << "VERIFY FAIL!\n"; std::exit(2); }
            best_k.store(ck);
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::cout << "!!! [NEW BIL 4x4 BEST! t=" << el << "s tid=" << tid << "] k=" << ck << " deg=" << deg << " VERIFIED! !!!\n" << std::flush;
            save_pool_json(out_path, level_pool[ck]);
        } else if (ck == best_k.load() && ck <= 48 && level_pool[ck].size() <= 40) {
            save_pool_json(out_path, level_pool[ck]);
        }
    };

    auto worker = [&](int tid) {
        XorShift64 rng(0x5a5a5a5a12345678ULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL) ^
                       (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
        while (!stop.load(std::memory_order_relaxed)) {
            std::vector<BilTerm> cur;
            int strat = (tid + (int)rng.next_u32(4)) % 4;
            if (strat == 0) {
                // Start from Block-56, MIX WITHOUT REDUCING for 400..2500 flips, then walk & reduce!
                cur = b56;
                int mix = 400 + rng.next_u32(2100);
                for (int m = 0; m < mix; ++m) {
                    int i, j;
                    if (!fast_random_flip(cur, rng, i, j)) break;
                }
            } else if (strat == 1 || strat == 2) {
                // Start from lowest non-empty pool (preferring high-deg 49/48/50/51!)
                {
                    std::lock_guard<std::mutex> lk(mtx);
                    int bk = best_k.load();
                    int lvl = bk + (int)rng.next_u32(3); // bk, bk+1, bk+2
                    while (lvl <= 56 && level_pool[lvl].empty()) lvl++;
                    if (lvl <= 56) cur = level_pool[lvl][rng.next_u32((uint32_t)level_pool[lvl].size())];
                    else cur = b56;
                }
                int climbs = (flip_degree(cur) == 0) ? (2 + (int)rng.next_u32(2)) : (1 + (int)rng.next_u32(2));
                for (int c = 0; c < climbs; ++c) km_plus(cur, rng);
                // Mix WITHOUT reducing for 200..800 flips so we escape Strassen basin!
                int mix = 200 + rng.next_u32(600);
                for (int m = 0; m < mix; ++m) {
                    int i, j;
                    if (!fast_random_flip(cur, rng, i, j)) break;
                }
            } else {
                // Start from Strassen-49 + 3 coupled plus-transitions -> long walk at 51/52!
                cur = s49;
                for (int c = 0; c < 3; ++c) km_plus(cur, rng);
                int mix = 300 + rng.next_u32(1200);
                for (int m = 0; m < mix; ++m) {
                    int i, j;
                    if (!fast_random_flip(cur, rng, i, j)) break;
                }
            }

            // Now pure Kauers-Moosbauer random walk + O(k) reductions!
            int no_imp = 0;
            for (int s = 0; s < 300000 && !stop.load(std::memory_order_relaxed); ++s) {
                steps.fetch_add(1, std::memory_order_relaxed);
                int i, j;
                bool ok = fast_random_flip(cur, rng, i, j);
                if (!ok) {
                    if ((int)cur.size() <= best_k.load(std::memory_order_relaxed) + 2) {
                        km_plus(cur, rng);
                        no_imp = 0;
                        continue;
                    } else break;
                }
                if (reduce_at(cur, i, j)) {
                    no_imp = 0;
                    record(cur, tid);
                } else {
                    no_imp++;
                    if (no_imp > 12000) {
                        if ((int)cur.size() <= best_k.load(std::memory_order_relaxed) + 1) {
                            km_plus(cur, rng);
                            no_imp = 0;
                        } else break;
                    }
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
        if (((int)el) % 10 == 0 && (int)el > 0) {
            std::lock_guard<std::mutex> lk(mtx);
            std::cout << "[t=" << (int)el << "s] best=" << best_k.load()
                      << " max_deg49=" << max_deg49.load()
                      << " pools(47/48/49/50/51)=" << level_pool[47].size() << "/" << level_pool[48].size()
                      << "/" << level_pool[49].size() << "/" << level_pool[50].size() << "/" << level_pool[51].size()
                      << " steps=" << steps.load() << "\n" << std::flush;
        }
    }
    for (auto &th : pool) th.join();
    int bk = best_k.load();
    std::cout << "DONE. best_bil_4x4=" << bk << " pool=" << level_pool[bk].size() << "\n";
    if (!level_pool[bk].empty()) save_pool_json(out_path, level_pool[bk]);
    return 0;
}
