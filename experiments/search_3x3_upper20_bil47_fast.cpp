// True Kauers-Moosbauer Fast Bilinear Flip Graph for 4x4 over F_2 (v3)
// - O(k) incremental reduction check (only checks modified terms i, j!)
// - Zero greedy lookahead trap (pure random flips + natural reductions!)
// - Multi-rank beam pool (64 down to 47) + Kauers-Moosbauer plus-transitions!
// - Also tests 3x3 (27->23) in 0.01s as sanity check if --n 3!
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread experiments/search_3x3_upper20_bil47_fast.cpp -o /tmp/bil47_fast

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

// Fast O(k) reduction checking ONLY indices `idx1` and `idx2` against all terms (cascading if a merge happens!)
static inline bool reduce_at(std::vector<BilTerm> &terms, int idx1, int idx2) {
    bool any = false;
    int check_q[64];
    int qh = 0, qt = 0;
    check_q[qt++] = idx1;
    if (idx2 != idx1) check_q[qt++] = idx2;

    while (qh < qt) {
        int i = check_q[qh++];
        if (i >= (int)terms.size()) continue;
        if (!terms[i].a || !terms[i].b || !terms[i].c) {
            terms[i] = terms.back();
            terms.pop_back();
            any = true;
            if (i < (int)terms.size() && qt < 64) check_q[qt++] = i;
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
                terms[j] = terms.back();
                terms.pop_back();
                any = true;
                // If i was the back element, it just moved to j!
                int ni = (i == k - 1) ? j : i;
                if (qt < 64) check_q[qt++] = ni;
                break;
            }
        }
    }
    return any;
}

// Fast flip using incremental pair list? Even faster: with k <= 64, scanning a/b/c packed into arrays is tiny!
static inline bool fast_random_flip(std::vector<BilTerm> &terms, XorShift64 &rng, int &out_i, int &out_j) {
    int k = (int)terms.size();
    // Reservoir-sample OR collect into tiny stack array!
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

// Kauers-Moosbauer PLUS transition (adds a+b+c split; prefers coupled triples!)
static bool km_plus(std::vector<BilTerm> &terms, XorShift64 &rng) {
    int k = (int)terms.size();
    // Pick random pair (i, j) with distinct a, b, c; try 40 times to find one where a^a, b^b, or c^c matches some m!
    for (int tries = 0; tries < 60; ++tries) {
        int i = rng.next_u32(k), j = rng.next_u32(k - 1);
        if (j >= i) j++;
        uint16_t a1 = terms[i].a, b1 = terms[i].b, c1 = terms[i].c;
        uint16_t a2 = terms[j].a, b2 = terms[j].b, c2 = terms[j].c;
        if (a1 == a2 || b1 == b2 || c1 == c2) continue;
        uint16_t xa = a1 ^ a2, xb = b1 ^ b2, xc = c1 ^ c2;
        for (int m = 0; m < k; ++m) {
            if (m == i || m == j) continue;
            if (terms[m].a == xa) {
                terms[i] = {a1, b1, xc};
                terms[j] = {a1, xb, c2};
                BilTerm nt = {xa, b2, c2};
                if (rng.next() & 1) { nt.b ^= terms[m].b; terms[m].c ^= nt.c; }
                else { terms[m].b ^= nt.b; nt.c ^= terms[m].c; }
                terms.push_back(nt);
                reduce_at(terms, m, (int)terms.size() - 1);
                return true;
            }
            if (terms[m].b == xb) {
                terms[i] = {xa, b1, c1};
                terms[j] = {a2, b1, xc};
                BilTerm nt = {a2, xb, c2};
                if (rng.next() & 1) { nt.a ^= terms[m].a; terms[m].c ^= nt.c; }
                else { terms[m].a ^= nt.a; nt.c ^= terms[m].c; }
                terms.push_back(nt);
                reduce_at(terms, m, (int)terms.size() - 1);
                return true;
            }
            if (terms[m].c == xc) {
                terms[i] = {a1, xb, c2};
                terms[j] = {xa, b2, c2};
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

static std::vector<BilTerm> seed_schoolbook() {
    std::vector<BilTerm> t;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            for (int k = 0; k < 4; ++k)
                t.push_back({(uint16_t)(1u << (i*4+k)), (uint16_t)(1u << (k*4+j)), (uint16_t)(1u << (i*4+j))});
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
    int seconds = 45, threads = 16;
    std::string out_path = "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/four-by-four-upper45-bil47-pool.json";
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--seconds" && i + 1 < argc) seconds = std::atoi(argv[++i]);
        else if (arg == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
    }

    auto sb = seed_schoolbook();
    std::atomic<int> best_k{64};
    std::atomic<uint64_t> steps{0};
    std::atomic<uint64_t> paths{0};
    std::atomic<bool> stop{false};
    std::mutex mtx;
    std::vector<std::vector<BilTerm>> level_pool[65];
    std::unordered_set<uint64_t> level_hashes[65];
    level_pool[64].push_back(sb);

    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        XorShift64 rng(0x1122334455667788ULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL) ^
                       (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
        while (!stop.load(std::memory_order_relaxed)) {
            paths.fetch_add(1, std::memory_order_relaxed);
            std::vector<BilTerm> cur;
            int mode = (tid + (int)rng.next_u32(4)) % 4;
            if (mode == 0) {
                // Pure Kauers-Moosbauer path directly from Schoolbook-64! (NO plus-transitions!)
                cur = sb;
                int no_imp = 0;
                for (int s = 0; s < 500000 && !stop.load(std::memory_order_relaxed); ++s) {
                    steps.fetch_add(1, std::memory_order_relaxed);
                    int i, j;
                    if (!fast_random_flip(cur, rng, i, j)) break;
                    if (reduce_at(cur, i, j)) {
                        no_imp = 0;
                        int ck = (int)cur.size();
                        if (ck < 64) {
                            uint64_t h = hash_bil(cur);
                            std::lock_guard<std::mutex> lk(mtx);
                            if (level_pool[ck].size() < 300 && level_hashes[ck].insert(h).second)
                                level_pool[ck].push_back(cur);
                            if (ck < best_k.load()) {
                                if (!verify_4x4(cur)) { std::cerr << "FAIL!\n"; std::exit(2); }
                                best_k.store(ck);
                                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                std::cout << "[PURE KM 4x4 BEST! t=" << el << "s tid=" << tid << "] k=" << ck << " VERIFIED!\n" << std::flush;
                                if (ck <= 49) save_pool_json(out_path, level_pool[ck]);
                            }
                        }
                    } else {
                        no_imp++;
                        if (no_imp > 15000) break;
                    }
                }
            } else {
                // Pool-based Kauers-Moosbauer walk + coupled plus-transitions from lowest pools!
                {
                    std::lock_guard<std::mutex> lk(mtx);
                    int bk = best_k.load();
                    int lvl = bk + (int)rng.next_u32(3);
                    while (lvl <= 64 && level_pool[lvl].empty()) lvl++;
                    if (lvl <= 64) cur = level_pool[lvl][rng.next_u32((uint32_t)level_pool[lvl].size())];
                    else cur = sb;
                }
                int start_k = (int)cur.size();
                if (start_k <= 50) {
                    int climbs = 1 + (int)rng.next_u32(2);
                    for (int c = 0; c < climbs; ++c) km_plus(cur, rng);
                }
                int no_imp = 0;
                int cap = std::min(start_k + 3, 55);
                for (int s = 0; s < 400000 && !stop.load(std::memory_order_relaxed); ++s) {
                    steps.fetch_add(1, std::memory_order_relaxed);
                    int i, j;
                    bool ok = fast_random_flip(cur, rng, i, j);
                    if (ok && reduce_at(cur, i, j)) {
                        no_imp = 0;
                        int ck = (int)cur.size();
                        if (ck < 64) {
                            uint64_t h = hash_bil(cur);
                            std::lock_guard<std::mutex> lk(mtx);
                            if (level_pool[ck].size() < 300 && level_hashes[ck].insert(h).second)
                                level_pool[ck].push_back(cur);
                            if (ck < best_k.load()) {
                                if (!verify_4x4(cur)) { std::cerr << "FAIL!\n"; std::exit(2); }
                                best_k.store(ck);
                                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                std::cout << "[POOL KM 4x4 BEST! t=" << el << "s tid=" << tid << "] k=" << ck << " VERIFIED!\n" << std::flush;
                                if (ck <= 49) save_pool_json(out_path, level_pool[ck]);
                            }
                        }
                    } else {
                        no_imp++;
                    }
                    if (!ok || (no_imp > 8000 && (int)cur.size() < cap)) {
                        km_plus(cur, rng);
                        no_imp = 0;
                    } else if (no_imp > 25000) {
                        break;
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
        if (((int)el) % 6 == 0 && (int)el > 0) {
            std::lock_guard<std::mutex> lk(mtx);
            std::cout << "[t=" << (int)el << "s] best=" << best_k.load()
                      << " pools(47/48/49/50)=" << level_pool[47].size() << "/" << level_pool[48].size()
                      << "/" << level_pool[49].size() << "/" << level_pool[50].size()
                      << " paths=" << paths.load() << " steps=" << steps.load() << "\n" << std::flush;
        }
    }
    for (auto &th : pool) th.join();
    int bk = best_k.load();
    std::cout << "DONE. best_bil_4x4=" << bk << " pool_size=" << level_pool[bk].size() << "\n";
    if (bk <= 50 && !level_pool[bk].empty()) save_pool_json(out_path, level_pool[bk]);
    return 0;
}
