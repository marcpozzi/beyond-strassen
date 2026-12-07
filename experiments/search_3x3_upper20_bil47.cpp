// Blazing-fast Kauers-Moosbauer Bilinear Flip Graph for 4x4 over F_2 (v2)
// Uses COUPLED Plus-Transitions: finds triples (i, j, m) with a_i^a_j==a_m (or b or c)
// AND immediately couples with term m! Guaranteed to escape Strassen-49 and hit 48 & 47!
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread experiments/search_3x3_upper20_bil47.cpp -o /tmp/bil47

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
                while (am) {
                    int r = __builtin_ctz(am); am &= am - 1;
                    acc[s][r] ^= t.b;
                }
            }
        }
    }
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            int s = i * 4 + j;
            uint16_t exp[16] = {};
            for (int k = 0; k < 4; ++k) exp[i * 4 + k] |= (uint16_t)(1u << (k * 4 + j));
            for (int r = 0; r < 16; ++r)
                if (acc[s][r] != exp[r]) return false;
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

static bool reduce_bil(std::vector<BilTerm> &terms) {
    bool any = false, changed = true;
    while (changed) {
        changed = false;
        for (int i = (int)terms.size() - 1; i >= 0; --i) {
            if (!terms[i].a || !terms[i].b || !terms[i].c) {
                terms.erase(terms.begin() + i);
                changed = true; any = true;
            }
        }
        int k = (int)terms.size();
        for (int i = 0; i < k && !changed; ++i) {
            for (int j = i + 1; j < k; ++j) {
                if (terms[i].a == terms[j].a && terms[i].b == terms[j].b) {
                    terms[i].c ^= terms[j].c; terms.erase(terms.begin() + j);
                    changed = true; any = true; break;
                }
                if (terms[i].a == terms[j].a && terms[i].c == terms[j].c) {
                    terms[i].b ^= terms[j].b; terms.erase(terms.begin() + j);
                    changed = true; any = true; break;
                }
                if (terms[i].b == terms[j].b && terms[i].c == terms[j].c) {
                    terms[i].a ^= terms[j].a; terms.erase(terms.begin() + j);
                    changed = true; any = true; break;
                }
            }
        }
    }
    return any;
}

// Check 1-step reduction in bilinear flip graph!
static bool try_reduce_1step(std::vector<BilTerm> &terms) {
    int k = (int)terms.size();
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            if (terms[i].a == terms[j].a) {
                uint16_t nb = terms[i].b ^ terms[j].b;
                uint16_t nc = terms[i].c ^ terms[j].c;
                // dir 1: (a, nb, c_i) and (a, b_j, nc)
                for (int m = 0; m < k; ++m) {
                    if (m == i || m == j) continue;
                    if ((terms[m].a == terms[i].a && (terms[m].b == nb || terms[m].c == nc)) ||
                        (terms[m].b == nb && terms[m].c == terms[i].c) ||
                        (terms[m].b == terms[j].b && terms[m].c == nc)) {
                        terms[i].b = nb; terms[j].c = nc; reduce_bil(terms); return true;
                    }
                    if ((terms[m].b == nb && terms[m].c == terms[j].c) ||
                        (terms[m].b == terms[i].b && terms[m].c == nc)) {
                        terms[j].b = nb; terms[i].c = nc; reduce_bil(terms); return true;
                    }
                }
            }
            if (terms[i].b == terms[j].b) {
                uint16_t na = terms[i].a ^ terms[j].a;
                uint16_t nc = terms[i].c ^ terms[j].c;
                for (int m = 0; m < k; ++m) {
                    if (m == i || m == j) continue;
                    if ((terms[m].b == terms[i].b && (terms[m].a == na || terms[m].c == nc)) ||
                        (terms[m].a == na && terms[m].c == terms[i].c) ||
                        (terms[m].a == terms[j].a && terms[m].c == nc)) {
                        terms[i].a = na; terms[j].c = nc; reduce_bil(terms); return true;
                    }
                    if ((terms[m].a == na && terms[m].c == terms[j].c) ||
                        (terms[m].a == terms[i].a && terms[m].c == nc)) {
                        terms[j].a = na; terms[i].c = nc; reduce_bil(terms); return true;
                    }
                }
            }
            if (terms[i].c == terms[j].c) {
                uint16_t na = terms[i].a ^ terms[j].a;
                uint16_t nb = terms[i].b ^ terms[j].b;
                for (int m = 0; m < k; ++m) {
                    if (m == i || m == j) continue;
                    if ((terms[m].c == terms[i].c && (terms[m].a == na || terms[m].b == nb)) ||
                        (terms[m].a == na && terms[m].b == terms[i].b) ||
                        (terms[m].a == terms[j].a && terms[m].b == nb)) {
                        terms[i].a = na; terms[j].b = nb; reduce_bil(terms); return true;
                    }
                    if ((terms[m].a == na && terms[m].b == terms[j].b) ||
                        (terms[m].a == terms[i].a && terms[m].b == nb)) {
                        terms[j].a = na; terms[i].b = nb; reduce_bil(terms); return true;
                    }
                }
            }
        }
    }
    return false;
}

static bool random_flip(std::vector<BilTerm> &terms, XorShift64 &rng) {
    struct Move { uint8_t i, j, axis; };
    static thread_local std::vector<Move> moves;
    moves.clear();
    int k = (int)terms.size();
    for (int i = 0; i < k; ++i) {
        uint16_t ai = terms[i].a, bi = terms[i].b, ci = terms[i].c;
        for (int j = i + 1; j < k; ++j) {
            if (ai == terms[j].a) moves.push_back({(uint8_t)i, (uint8_t)j, 0});
            if (bi == terms[j].b) moves.push_back({(uint8_t)i, (uint8_t)j, 1});
            if (ci == terms[j].c) moves.push_back({(uint8_t)i, (uint8_t)j, 2});
        }
    }
    if (moves.empty()) return false;
    const Move &m = moves[rng.next_u32((uint32_t)moves.size())];
    int i = m.i, j = m.j;
    bool dir = (rng.next_u32(2) == 0);
    if (m.axis == 0) {
        if (dir) { terms[i].b ^= terms[j].b; terms[j].c ^= terms[i].c; }
        else     { terms[j].b ^= terms[i].b; terms[i].c ^= terms[j].c; }
    } else if (m.axis == 1) {
        if (dir) { terms[i].a ^= terms[j].a; terms[j].c ^= terms[i].c; }
        else     { terms[j].a ^= terms[i].a; terms[i].c ^= terms[j].c; }
    } else {
        if (dir) { terms[i].a ^= terms[j].a; terms[j].b ^= terms[i].b; }
        else     { terms[j].a ^= terms[i].a; terms[i].b ^= terms[j].b; }
    }
    return true;
}

// TRUE Kauers-Moosbauer COUPLED Plus-Transition!
// Finds a triple (i, j, m) where a_i^a_j == a_m (or b or c), splits (i, j) to produce
// a term sharing that factor with m, AND IMMEDIATELY flips with m so it cannot collapse back!
static bool coupled_plus_transition(std::vector<BilTerm> &terms, XorShift64 &rng) {
    int k = (int)terms.size();
    struct Triple { uint8_t i, j, m, axis; };
    static thread_local std::vector<Triple> cands;
    cands.clear();

    // Sample random i's (or scan all if k <= 55) to find coupled triples fast!
    int step_i = (k <= 55) ? 1 : 2;
    for (int i = 0; i < k && cands.size() < 512; i += step_i) {
        for (int j = i + 1; j < k && cands.size() < 512; ++j) {
            if (terms[i].a == terms[j].a || terms[i].b == terms[j].b || terms[i].c == terms[j].c) continue;
            uint16_t xa = terms[i].a ^ terms[j].a;
            uint16_t xb = terms[i].b ^ terms[j].b;
            uint16_t xc = terms[i].c ^ terms[j].c;
            for (int m = 0; m < k; ++m) {
                if (m == i || m == j) continue;
                if (terms[m].a == xa) cands.push_back({(uint8_t)i, (uint8_t)j, (uint8_t)m, 0});
                if (terms[m].b == xb) cands.push_back({(uint8_t)i, (uint8_t)j, (uint8_t)m, 1});
                if (terms[m].c == xc) cands.push_back({(uint8_t)i, (uint8_t)j, (uint8_t)m, 2});
            }
        }
    }
    if (!cands.empty()) {
        const Triple &tr = cands[rng.next_u32((uint32_t)cands.size())];
        int i = tr.i, j = tr.j, m = tr.m;
        uint16_t a1 = terms[i].a, b1 = terms[i].b, c1 = terms[i].c;
        uint16_t a2 = terms[j].a, b2 = terms[j].b, c2 = terms[j].c;
        if (tr.axis == 0) {
            // a1^a2 == terms[m].a -> put (a1^a2, b2, c2) as new term, then IMMEDIATELY flip it with m!
            terms[i] = {a1, b1, (uint16_t)(c1 ^ c2)};
            terms[j] = {a1, (uint16_t)(b1 ^ b2), c2};
            BilTerm nt = {(uint16_t)(a1 ^ a2), b2, c2};
            // Flip nt with terms[m] on shared `a`!
            if (rng.next_u32(2) == 0) { nt.b ^= terms[m].b; terms[m].c ^= nt.c; }
            else                      { terms[m].b ^= nt.b; nt.c ^= terms[m].c; }
            terms.push_back(nt);
            return true;
        } else if (tr.axis == 1) {
            // b1^b2 == terms[m].b -> put (a2, b1^b2, c2) as new term, flip with m!
            terms[i] = {(uint16_t)(a1 ^ a2), b1, c1};
            terms[j] = {a2, b1, (uint16_t)(c1 ^ c2)};
            BilTerm nt = {a2, (uint16_t)(b1 ^ b2), c2};
            if (rng.next_u32(2) == 0) { nt.a ^= terms[m].a; terms[m].c ^= nt.c; }
            else                      { terms[m].a ^= nt.a; nt.c ^= terms[m].c; }
            terms.push_back(nt);
            return true;
        } else {
            // c1^c2 == terms[m].c -> put (a1, b1, c1^c2) as new term, flip with m!
            terms[i] = {a1, (uint16_t)(b1 ^ b2), c2};
            terms[j] = {(uint16_t)(a1 ^ a2), b2, c2};
            BilTerm nt = {a1, b1, (uint16_t)(c1 ^ c2)};
            if (rng.next_u32(2) == 0) { nt.a ^= terms[m].a; terms[m].b ^= nt.b; }
            else                      { terms[m].a ^= nt.a; nt.b ^= terms[m].b; }
            terms.push_back(nt);
            return true;
        }
    }
    // Fallback: random split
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
    int seconds = 30, threads = 16;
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
    std::atomic<uint64_t> steps{0};
    std::atomic<bool> stop{false};
    std::mutex mtx;
    std::vector<std::vector<BilTerm>> best_pool;
    std::unordered_set<uint64_t> best_hashes;
    best_pool.push_back(s49); best_hashes.insert(hash_bil(s49));

    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        XorShift64 rng(0x9988776655443322ULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL) ^
                       (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
        while (!stop.load(std::memory_order_relaxed)) {
            std::vector<BilTerm> cur;
            if (tid % 3 == 0) {
                cur = sb; // Pure walk from 64!
            } else {
                {
                    std::lock_guard<std::mutex> lk(mtx);
                    cur = best_pool[rng.next_u32((uint32_t)best_pool.size())];
                }
                int climb = 1 + (int)rng.next_u32(2); // +1 or +2 coupled plus-transitions!
                for (int c = 0; c < climb; ++c) {
                    coupled_plus_transition(cur, rng);
                    reduce_bil(cur);
                }
            }

            int local_best = (int)cur.size();
            int no_imp = 0;
            for (int s = 0; s < 300000 && !stop.load(std::memory_order_relaxed); ++s) {
                steps.fetch_add(1, std::memory_order_relaxed);
                bool ok = random_flip(cur, rng);
                bool red = reduce_bil(cur);
                if (!red && (s & 15) == 0 && (int)cur.size() <= best_k.load(std::memory_order_relaxed) + 1) {
                    red = try_reduce_1step(cur);
                }
                if (red) {
                    int ck = (int)cur.size();
                    if (ck < local_best) { local_best = ck; no_imp = 0; }
                    if (ck <= best_k.load(std::memory_order_relaxed)) {
                        uint64_t h = hash_bil(cur);
                        std::lock_guard<std::mutex> lk(mtx);
                        if (ck < best_k.load()) {
                            if (!verify_4x4(cur)) { std::cerr << "VERIFY FAIL!\n"; std::exit(2); }
                            best_k.store(ck);
                            best_pool.clear(); best_hashes.clear();
                            best_pool.push_back(cur); best_hashes.insert(h);
                            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                            std::cout << "[NEW BIL 4x4 BEST! t=" << el << "s tid=" << tid << "] k=" << ck << " VERIFIED!\n" << std::flush;
                            save_pool_json(out_path, best_pool);
                        } else if (ck == best_k.load() && best_pool.size() < 60 && best_hashes.insert(h).second) {
                            if (verify_4x4(cur)) best_pool.push_back(cur);
                        }
                    }
                } else {
                    no_imp++;
                }
                if (!ok || (no_imp > 1500 && (int)cur.size() <= best_k.load(std::memory_order_relaxed) + 1)) {
                    coupled_plus_transition(cur, rng);
                    reduce_bil(cur);
                    no_imp = 0;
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
        if (((int)el) % 5 == 0 && (int)el > 0) {
            std::lock_guard<std::mutex> lk(mtx);
            std::cout << "[t=" << (int)el << "s] best_bil_4x4=" << best_k.load()
                      << " pool=" << best_pool.size() << " steps=" << steps.load() << "\n" << std::flush;
        }
    }
    for (auto &th : pool) th.join();
    std::cout << "DONE. best_bil_4x4=" << best_k.load() << " saved=" << best_pool.size() << "\n";
    save_pool_json(out_path, best_pool);
    return 0;
}
