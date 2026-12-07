// Kauers-Moosbauer Level-by-Level High-Degree Beam Search for 4x4 over F_2 (Rank 48 & 47!)
// Combines:
//  1. Pure level-by-level beam descent from Schoolbook-64 (NEVER trapped in Strassen-49!)
//  2. High-degree-priority pool eviction at EVERY rank (climbs flip-degree at 49/50/51!)
//  3. Coupled plus-transitions + burn-in mixing from highest-degree 49/48/50 schemes!
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread experiments/search_3x3_upper20_bil47_v5.cpp -o /tmp/bil47_v5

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
                terms.push_back(nt); reduce_at(terms, m, (int)terms.size() - 1);
                return true;
            }
            if (terms[m].b == xb) {
                terms[i] = {xa, b1, c1}; terms[j] = {a2, b1, xc};
                BilTerm nt = {a2, xb, c2};
                if (rng.next() & 1) { nt.a ^= terms[m].a; terms[m].c ^= nt.c; }
                else { terms[m].a ^= nt.a; nt.c ^= terms[m].c; }
                terms.push_back(nt); reduce_at(terms, m, (int)terms.size() - 1);
                return true;
            }
            if (terms[m].c == xc) {
                terms[i] = {a1, xb, c2}; terms[j] = {xa, b2, c2};
                BilTerm nt = {a1, b1, xc};
                if (rng.next() & 1) { nt.a ^= terms[m].a; terms[m].b ^= nt.b; }
                else { terms[m].a ^= nt.a; nt.b ^= terms[m].b; }
                terms.push_back(nt); reduce_at(terms, m, (int)terms.size() - 1);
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

static std::vector<BilTerm> seed_schoolbook() {
    std::vector<BilTerm> t;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            for (int k = 0; k < 4; ++k)
                t.push_back({(uint16_t)(1u << (i*4+k)), (uint16_t)(1u << (k*4+j)), (uint16_t)(1u << (i*4+j))});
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

struct PoolEntry {
    int deg;
    uint64_t h;
    std::vector<BilTerm> terms;
};

static void save_pool_json(const std::string &path, const std::vector<PoolEntry> &pool) {
    std::ofstream ofs(path);
    ofs << "[\n";
    for (size_t p = 0; p < pool.size(); ++p) {
        ofs << "  {\"n\": 4, \"num_gates\": " << pool[p].terms.size() << ", \"deg\": " << pool[p].deg << ", \"gates\": [\n";
        for (size_t i = 0; i < pool[p].terms.size(); ++i) {
            uint32_t u = pool[p].terms[i].a, v = ((uint32_t)pool[p].terms[i].b) << 16, w = pool[p].terms[i].c;
            ofs << "    {\"u\": " << u << ", \"v\": " << v << ", \"w\": " << w << "}";
            if (i + 1 < pool[p].terms.size()) ofs << ",";
            ofs << "\n";
        }
        ofs << "  ]}";
        if (p + 1 < pool.size()) ofs << ",";
        ofs << "\n";
    }
    ofs << "]\n";
}

int main(int argc, char **argv) {
    int seconds = 75, threads = 14;
    std::string out_path = "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/four-by-four-upper45-bil47-pool.json";
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--seconds" && i + 1 < argc) seconds = std::atoi(argv[++i]);
        else if (arg == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
    }

    auto sb = seed_schoolbook();
    auto s49 = seed_strassen49();

    std::atomic<int> best_k{49};
    std::atomic<int> best_sb_k{64};
    std::atomic<int> max_deg49{0};
    std::atomic<uint64_t> steps{0};
    std::atomic<bool> stop{false};
    std::mutex mtx;

    // Separate pools:
    //  - sb_pool[k]: pure descent from Schoolbook-64 (NO Strassen contamination!)
    //  - hi_pool[k]: highest-degree schemes at k <= 52 (with degree-eviction!)
    std::vector<PoolEntry> sb_pool[65];
    std::unordered_set<uint64_t> sb_hashes[65];
    sb_pool[64].push_back({flip_degree(sb), hash_bil(sb), sb});

    std::vector<PoolEntry> hi_pool[56];
    std::unordered_set<uint64_t> hi_hashes[56];
    hi_pool[49].push_back({0, hash_bil(s49), s49});

    auto t0 = std::chrono::steady_clock::now();

    auto insert_hi = [&](const std::vector<BilTerm> &cur, int tid, const char *tag) {
        int ck = (int)cur.size();
        if (ck >= 56) return;
        int deg = flip_degree(cur);
        if (ck == 49 && deg == 0) return;
        uint64_t h = hash_bil(cur);
        std::lock_guard<std::mutex> lk(mtx);
        if (hi_hashes[ck].count(h)) return;
        if (ck == 49 && deg > max_deg49.load()) {
            max_deg49.store(deg);
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::cout << "[HIGH-DEG 49! t=" << el << "s tid=" << tid << " " << tag << "] deg=" << deg << "\n" << std::flush;
        }
        if (hi_pool[ck].size() < 250) {
            hi_pool[ck].push_back({deg, h, cur});
            hi_hashes[ck].insert(h);
        } else {
            // Evict lowest degree entry if this one has strictly higher degree!
            int min_idx = 0;
            for (int i = 1; i < (int)hi_pool[ck].size(); ++i)
                if (hi_pool[ck][i].deg < hi_pool[ck][min_idx].deg) min_idx = i;
            if (deg > hi_pool[ck][min_idx].deg) {
                hi_hashes[ck].erase(hi_pool[ck][min_idx].h);
                hi_pool[ck][min_idx] = {deg, h, cur};
                hi_hashes[ck].insert(h);
            }
        }
        if (ck < best_k.load()) {
            if (!verify_4x4(cur)) { std::cerr << "VERIFY FAIL!\n"; std::exit(2); }
            best_k.store(ck);
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::cout << "****** [NEW BIL 4x4 BEST! t=" << el << "s tid=" << tid << " " << tag
                      << "] k=" << ck << " deg=" << deg << " VERIFIED! ******\n" << std::flush;
            save_pool_json(out_path, hi_pool[ck]);
        } else if (ck == best_k.load() && ck <= 48 && hi_pool[ck].size() <= 30) {
            save_pool_json(out_path, hi_pool[ck]);
        }
    };

    auto worker = [&](int tid) {
        XorShift64 rng(0x7766554433221100ULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL) ^
                       (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
        while (!stop.load(std::memory_order_relaxed)) {
            if (tid % 2 == 0) {
                // HALF THE CORES: Pure Schoolbook-64 Level-by-Level Beam Descent!
                std::vector<BilTerm> cur;
                {
                    std::lock_guard<std::mutex> lk(mtx);
                    int bsk = best_sb_k.load();
                    // Pick from bsk (70%) or bsk+1 (30%)
                    int lvl = (rng.next_u32(10) < 7) ? bsk : std::min(64, bsk + 1);
                    while (lvl <= 64 && sb_pool[lvl].empty()) lvl++;
                    // Prefer top-half by degree!
                    auto &vec = sb_pool[lvl];
                    cur = vec[rng.next_u32((uint32_t)vec.size())].terms;
                }
                int start_k = (int)cur.size();
                // Pure random walk with ZERO plus-transitions (first 40,000 steps!)
                int no_imp = 0;
                for (int s = 0; s < 120000 && !stop.load(std::memory_order_relaxed); ++s) {
                    steps.fetch_add(1, std::memory_order_relaxed);
                    int i, j;
                    if (!fast_random_flip(cur, rng, i, j)) break;
                    if (reduce_at(cur, i, j)) {
                        no_imp = 0;
                        int ck = (int)cur.size();
                        if (ck < start_k) {
                            uint64_t h = hash_bil(cur);
                            int deg = flip_degree(cur);
                            {
                                std::lock_guard<std::mutex> lk(mtx);
                                if (sb_pool[ck].size() < 300 && sb_hashes[ck].insert(h).second)
                                    sb_pool[ck].push_back({deg, h, cur});
                                else if (!sb_hashes[ck].count(h)) {
                                    int min_idx = 0;
                                    for (int q = 1; q < (int)sb_pool[ck].size(); ++q)
                                        if (sb_pool[ck][q].deg < sb_pool[ck][min_idx].deg) min_idx = q;
                                    if (deg > sb_pool[ck][min_idx].deg) {
                                        sb_hashes[ck].erase(sb_pool[ck][min_idx].h);
                                        sb_pool[ck][min_idx] = {deg, h, cur};
                                        sb_hashes[ck].insert(h);
                                    }
                                }
                                if (ck < best_sb_k.load()) {
                                    best_sb_k.store(ck);
                                    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                    std::cout << "[SB-BEAM t=" << el << "s tid=" << tid << "] k=" << ck << " deg=" << deg << "\n" << std::flush;
                                }
                            }
                            if (ck <= 52) insert_hi(cur, tid, "sb-beam");
                            start_k = ck;
                        }
                    } else {
                        no_imp++;
                        if (no_imp > 25000) break;
                    }
                }
            } else {
                // OTHER HALF: High-Degree Climbing & Plus-Walk on hi_pool[47..52]!
                std::vector<BilTerm> cur;
                {
                    std::lock_guard<std::mutex> lk(mtx);
                    int bk = best_k.load();
                    int lvl = bk + (int)rng.next_u32(3);
                    while (lvl < 56 && hi_pool[lvl].empty()) lvl++;
                    if (lvl < 56) {
                        // Tournament selection of size 4 to pick HIGH-DEGREE parent!
                        auto &vec = hi_pool[lvl];
                        int best_i = rng.next_u32((uint32_t)vec.size());
                        for (int q = 0; q < 3; ++q) {
                            int cand = rng.next_u32((uint32_t)vec.size());
                            if (vec[cand].deg > vec[best_i].deg) best_i = cand;
                        }
                        cur = vec[best_i].terms;
                    } else cur = s49;
                }
                int climbs = (flip_degree(cur) == 0) ? 2 : (1 + (int)rng.next_u32(2));
                for (int c = 0; c < climbs; ++c) km_plus(cur, rng);
                // Burn-in mix without reducing so we jump to a new neighborhood!
                int mix = 150 + rng.next_u32(800);
                for (int m = 0; m < mix; ++m) {
                    int i, j; if (!fast_random_flip(cur, rng, i, j)) break;
                }
                int no_imp = 0;
                for (int s = 0; s < 150000 && !stop.load(std::memory_order_relaxed); ++s) {
                    steps.fetch_add(1, std::memory_order_relaxed);
                    int i, j;
                    if (!fast_random_flip(cur, rng, i, j)) {
                        if ((int)cur.size() <= best_k.load(std::memory_order_relaxed) + 1) { km_plus(cur, rng); no_imp = 0; continue; }
                        else break;
                    }
                    if (reduce_at(cur, i, j)) {
                        no_imp = 0;
                        insert_hi(cur, tid, "hi-climb");
                    } else {
                        no_imp++;
                        if (no_imp > 15000) break;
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
                      << " sb_beam=" << best_sb_k.load()
                      << " max_deg49=" << max_deg49.load()
                      << " hi(47/48/49/50)=" << hi_pool[47].size() << "/" << hi_pool[48].size()
                      << "/" << hi_pool[49].size() << "/" << hi_pool[50].size()
                      << " steps=" << steps.load() << "\n" << std::flush;
        }
    }
    for (auto &th : pool) th.join();
    int bk = best_k.load();
    std::cout << "DONE. best_bil_4x4=" << bk << " sb_beam=" << best_sb_k.load()
              << " max_deg49=" << max_deg49.load() << "\n";
    if (!hi_pool[bk].empty()) save_pool_json(out_path, hi_pool[bk]);
    return 0;
}
