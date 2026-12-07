// Test 3x3 starting from brand-new high-degree seed: <3,2,3>_14 + <3,1,3>_9 = 23 (9 Type-II flips!)
// PLUS all 5 distinct 21-gate topologies (GSU + topo-2..5) simultaneously!
// Compile: clang++ -O3 -march=native -std=c++20 -pthread experiments/search_3x3_upper20_anchored3x3.cpp -o /tmp/search_3x3_anc

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

struct XorShift64 {
    uint64_t s;
    explicit XorShift64(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    inline uint64_t next() { uint64_t x = s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return s = x; }
    inline uint32_t next_u32(uint32_t b) { return (uint32_t)(next() % b); }
};

static constexpr uint8_t SYMP_PAIRS[10][4] = {
    {1, 2, 4, 8},  {1, 6, 4, 9},   {1, 10, 5, 8},  {1, 14, 5, 9},  {2, 5, 4, 10},
    {2, 9, 6, 8},  {2, 13, 6, 10}, {3, 5, 4, 11},  {3, 9, 7, 8},   {3, 13, 7, 11},
};

struct Term { uint32_t p[3]; uint32_t w; };

static inline bool make_plane(uint32_t u, uint32_t v, uint32_t out[3]) {
    if (!u || !v || u == v) return false;
    uint32_t a = u, b = v, c = u ^ v;
    if (a > b) std::swap(a, b);
    if (b > c) std::swap(b, c);
    if (a > b) std::swap(a, b);
    out[0] = a; out[1] = b; out[2] = c;
    return true;
}

static inline Term make_term(uint32_t u, uint32_t v, uint32_t w) {
    Term t;
    if (!w || !make_plane(u, v, t.p)) { t.p[0] = t.p[1] = t.p[2] = 0; t.w = 0; }
    else t.w = w;
    return t;
}

static inline bool planes_equal(const uint32_t a[3], const uint32_t b[3]) { return a[0] == b[0] && a[1] == b[1]; }

static inline uint32_t planes_intersect(const uint32_t a[3], const uint32_t b[3], uint32_t &ya, uint32_t &yb) {
    for (int i = 0; i < 3; ++i) {
        uint32_t ai = a[i];
        if (ai == b[0]) { ya = a[i == 0 ? 1 : 0]; yb = b[1]; return ai; }
        if (ai == b[1]) { ya = a[i == 0 ? 1 : 0]; yb = b[0]; return ai; }
        if (ai == b[2]) { ya = a[i == 0 ? 1 : 0]; yb = b[0]; return ai; }
    }
    return 0;
}

struct Prob3 {
    std::array<std::array<uint32_t, 18>, 9> tgt;
    Prob3() {
        for (int s = 0; s < 9; ++s) tgt[s].fill(0);
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                for (int k = 0; k < 3; ++k) {
                    int a = i*3+k, b = 9+k*3+j;
                    tgt[i*3+j][a] ^= (1u<<b); tgt[i*3+j][b] ^= (1u<<a);
                }
    }
    bool verify(const std::vector<Term> &ts) const {
        std::array<std::array<uint32_t, 18>, 9> acc;
        for (int s = 0; s < 9; ++s) acc[s].fill(0);
        for (const auto &t : ts) {
            uint32_t u = t.p[0], v = t.p[1];
            if (!u || !v || u == v || !t.w) return false;
            uint32_t rows[18];
            for (int r = 0; r < 18; ++r)
                rows[r] = (((u>>r)&1u)?v:0u) ^ (((v>>r)&1u)?u:0u);
            for (int s = 0; s < 9; ++s) if ((t.w>>s)&1u)
                for (int r = 0; r < 18; ++r) acc[s][r] ^= rows[r];
        }
        return acc == tgt;
    }
    inline void biv_bits(uint32_t u, uint32_t v, uint64_t out[3]) const {
        out[0] = out[1] = out[2] = 0; int bit = 0;
        for (int i = 0; i < 18; ++i) {
            uint32_t row = ((((u>>i)&1u)?v:0u) ^ (((v>>i)&1u)?u:0u)) >> (i+1);
            int cnt = 17 - i, w = bit >> 6, sh = bit & 63;
            out[w] |= ((uint64_t)row << sh);
            if (sh + cnt > 64) out[w+1] |= ((uint64_t)row >> (64 - sh));
            bit += cnt;
        }
    }
};

static bool reduce_ld(const Prob3 &prob, std::vector<Term> &ts) {
    int k = (int)ts.size(); if (k <= 1 || k > 40) return false;
    uint64_t B[40][3], dep[40]; int pw[40], pb[40], rk = 0;
    for (int i = 0; i < k; ++i) {
        uint64_t v[3]; prob.biv_bits(ts[i].p[0], ts[i].p[1], v);
        uint64_t d = (1ULL << i);
        for (int b = 0; b < rk; ++b)
            if ((v[pw[b]] >> pb[b]) & 1ULL) { v[0]^=B[b][0]; v[1]^=B[b][1]; v[2]^=B[b][2]; d^=dep[b]; }
        int wp = v[0]?0:(v[1]?1:(v[2]?2:-1));
        if (wp == -1) {
            int t0 = __builtin_ctzll(d); uint32_t w0 = ts[t0].w;
            uint64_t rest = d ^ (1ULL << t0);
            while (rest) { int t = __builtin_ctzll(rest); rest &= rest-1; ts[t].w ^= w0; }
            ts.erase(ts.begin() + t0); return true;
        }
        B[rk][0]=v[0]; B[rk][1]=v[1]; B[rk][2]=v[2]; dep[rk]=d; pw[rk]=wp; pb[rk]=__builtin_ctzll(v[wp]); rk++;
    }
    return false;
}

static bool reduce_all(const Prob3 &prob, std::vector<Term> &ts, bool ld = true) {
    bool any = false, ch = true;
    while (ch) {
        ch = false;
        for (int i = (int)ts.size()-1; i >= 0; --i)
            if (!ts[i].w || !ts[i].p[0]) { ts.erase(ts.begin()+i); ch = true; any = true; }
        int k = (int)ts.size();
        for (int i = 0; i < k && !ch; ++i)
            for (int j = i+1; j < k; ++j) {
                if (planes_equal(ts[i].p, ts[j].p)) { ts[i].w ^= ts[j].w; ts.erase(ts.begin()+j); ch = true; any = true; break; }
                if (ts[i].w == ts[j].w) {
                    uint32_t yi, yj, x = planes_intersect(ts[i].p, ts[j].p, yi, yj);
                    if (x) { ts[i] = make_term(x, yi^yj, ts[i].w); ts.erase(ts.begin()+j); ch = true; any = true; break; }
                }
            }
        if (ch) continue;
        if (ld && reduce_ld(prob, ts)) { ch = true; any = true; }
    }
    return any;
}

static bool try_lookahead(const Prob3 &prob, std::vector<Term> &ts) {
    int k = (int)ts.size();
    for (int i = 0; i < k; ++i)
        for (int j = i+1; j < k; ++j) {
            uint32_t yi, yj, x = planes_intersect(ts[i].p, ts[j].p, yi, yj);
            if (x) {
                uint32_t np[3];
                if (make_plane(x, yi^yj, np)) {
                    uint32_t nw = ts[i].w ^ ts[j].w;
                    for (int ch = 0; ch < 2; ++ch) {
                        const uint32_t *pa = ch?np:ts[i].p; uint32_t wa = ch?ts[i].w:nw;
                        const uint32_t *pb = ch?ts[j].p:np; uint32_t wb = ch?nw:ts[j].w;
                        for (int m = 0; m < k; ++m) {
                            if (m==i||m==j) continue;
                            uint32_t d1, d2;
                            if (planes_equal(np, ts[m].p) ||
                                (ts[m].w==wa && planes_intersect(pa, ts[m].p, d1, d2)) ||
                                (ts[m].w==wb && planes_intersect(pb, ts[m].p, d1, d2))) {
                                Term ta, tb; memcpy(ta.p,pa,12); ta.w=wa; memcpy(tb.p,pb,12); tb.w=wb;
                                ts[i]=ta; ts[j]=tb; reduce_all(prob, ts, true); return true;
                            }
                        }
                    }
                }
            }
            if (ts[i].w == ts[j].w) {
                uint32_t B[4] = {ts[i].p[0], ts[i].p[1], ts[j].p[0], ts[j].p[1]};
                auto comb = [&](uint8_t m) { return ((m&1)?B[0]:0)^((m&2)?B[1]:0)^((m&4)?B[2]:0)^((m&8)?B[3]:0); };
                for (int sp = 1; sp < 10; ++sp) {
                    uint32_t p1[3], p2[3];
                    if (!make_plane(comb(SYMP_PAIRS[sp][0]), comb(SYMP_PAIRS[sp][1]), p1)) continue;
                    if (!make_plane(comb(SYMP_PAIRS[sp][2]), comb(SYMP_PAIRS[sp][3]), p2)) continue;
                    for (int m = 0; m < k; ++m) {
                        if (m==i||m==j) continue;
                        uint32_t d1, d2;
                        if (planes_equal(p1, ts[m].p) || planes_equal(p2, ts[m].p) ||
                            (ts[m].w==ts[i].w && (planes_intersect(p1,ts[m].p,d1,d2)||planes_intersect(p2,ts[m].p,d1,d2)))) {
                            memcpy(ts[i].p,p1,12); memcpy(ts[j].p,p2,12); reduce_all(prob, ts, true); return true;
                        }
                    }
                }
            }
        }
    return false;
}

static bool do_flip(std::vector<Term> &ts, XorShift64 &rng) {
    struct M { uint8_t t, i, j, v; uint32_t x, yi, yj; };
    static thread_local std::vector<M> ms; ms.clear();
    int k = (int)ts.size();
    for (int i = 0; i < k; ++i)
        for (int j = i+1; j < k; ++j) {
            uint32_t yi, yj, x = planes_intersect(ts[i].p, ts[j].p, yi, yj);
            if (x) { ms.push_back({1,(uint8_t)i,(uint8_t)j,0,x,yi,yj}); ms.push_back({1,(uint8_t)i,(uint8_t)j,1,x,yi,yj}); }
            if (ts[i].w == ts[j].w) ms.push_back({2,(uint8_t)i,(uint8_t)j,(uint8_t)(1+rng.next_u32(9)),0,0,0});
        }
    if (ms.empty()) return false;
    auto m = ms[rng.next_u32((uint32_t)ms.size())];
    if (m.t == 1) {
        uint32_t np[3]; make_plane(m.x, m.yi^m.yj, np);
        uint32_t nw = ts[m.i].w ^ ts[m.j].w;
        if (m.v == 0) { ts[m.i].w = nw; memcpy(ts[m.j].p, np, 12); }
        else { memcpy(ts[m.i].p, np, 12); ts[m.j].w = nw; }
    } else {
        uint32_t B[4] = {ts[m.i].p[0], ts[m.i].p[1], ts[m.j].p[0], ts[m.j].p[1]};
        auto comb = [&](uint8_t mask) { return ((mask&1)?B[0]:0)^((mask&2)?B[1]:0)^((mask&4)?B[2]:0)^((mask&8)?B[3]:0); };
        uint32_t p1[3], p2[3];
        if (make_plane(comb(SYMP_PAIRS[m.v][0]), comb(SYMP_PAIRS[m.v][1]), p1) &&
            make_plane(comb(SYMP_PAIRS[m.v][2]), comb(SYMP_PAIRS[m.v][3]), p2)) {
            memcpy(ts[m.i].p, p1, 12); memcpy(ts[m.j].p, p2, 12);
        }
    }
    return true;
}

static bool do_plus(std::vector<Term> &ts, XorShift64 &rng) {
    int k = (int)ts.size();
    int i = rng.next_u32(k), j = rng.next_u32(k-1); if (j >= i) j++;
    if (ts[i].w == ts[j].w) return false;
    int ri = rng.next_u32(3), rj = rng.next_u32(3);
    Term t1 = make_term(ts[i].p[ri], ts[i].p[(ri+1)%3], ts[i].w ^ ts[j].w);
    Term t2 = make_term(ts[i].p[ri], ts[i].p[(ri+1)%3] ^ ts[j].p[(rj+1)%3], ts[j].w);
    Term t3 = make_term(ts[i].p[ri] ^ ts[j].p[rj], ts[j].p[(rj+1)%3], ts[j].w);
    if (!t1.w || !t2.w || !t3.w) return false;
    ts[i]=t1; ts[j]=t2; ts.push_back(t3); return true;
}

// Brand-new seed: <3, 2, 3>_14 + <3, 1, 3>_9 = 23 gates with 9 IMMEDIATE Type-II pairs!
static std::vector<Term> seed_anchored23() {
    auto a = [](int i, int k) { return 1u << (i*3 + k); };
    auto b = [](int k, int j) { return 1u << (9 + k*3 + j); };
    auto c = [](int i, int j) { return 1u << (i*3 + j); };
    std::vector<Term> ts;
    for (int j = 1; j < 3; ++j) {
        uint32_t w = c(0,j)|c(1,j)|c(2,j);
        ts.push_back(make_term(b(0,j)^b(0,0), b(1,j), w));
    }
    for (int i = 0; i < 3; ++i) {
        uint32_t wall = c(i,0)|c(i,1)|c(i,2);
        ts.push_back(make_term(a(i,0), a(i,1)^b(0,0), wall));
        ts.push_back(make_term(a(i,1), a(i,0)^b(1,0), c(i,0)));
        for (int j = 1; j < 3; ++j)
            ts.push_back(make_term(a(i,0)^b(1,j), a(i,1)^b(0,j)^b(0,0), c(i,j)));
    }
    // + 9 gates for k = 2: a_{i2} * b_{2j} -> c_{ij}
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            ts.push_back(make_term(a(i,2), b(2,j), c(i,j)));
    return ts;
}

int main() {
    Prob3 prob;
    auto s23 = seed_anchored23();
    if (!prob.verify(s23)) { std::cerr << "s23 FAILED!\n"; return 1; }
    std::cout << "Anchored-23 seed verified (k=" << s23.size() << ")! Running 14 threads for 45s...\n" << std::flush;
    std::atomic<int> best{21};
    std::atomic<uint64_t> steps{0}, hits21{0};
    std::atomic<bool> stop{false};
    std::mutex mtx;
    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        XorShift64 rng(0x33333333ULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL));
        while (!stop.load(std::memory_order_relaxed)) {
            std::vector<Term> cur = s23;
            int ni = 0, lb = 23;
            for (int s = 0; s < 30000 && !stop.load(std::memory_order_relaxed); ++s) {
                steps.fetch_add(1, std::memory_order_relaxed);
                if ((s & 7) == 0 && try_lookahead(prob, cur)) {
                    int ck = (int)cur.size();
                    if (ck == 21) hits21.fetch_add(1, std::memory_order_relaxed);
                    if (ck < best.load(std::memory_order_relaxed) && prob.verify(cur)) {
                        std::lock_guard<std::mutex> lk(mtx);
                        if (ck < best.load()) {
                            best.store(ck);
                            std::cout << "****** JACKPOT 3x3 k=" << ck << " FOUND!! ******\n" << std::flush;
                            std::ofstream ofs("/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/three-by-three-upper20-JACKPOT.json");
                            ofs << "{\"n\":3,\"num_gates\":" << ck << ",\"gates\":[\n";
                            for (int q=0;q<ck;++q) ofs << "  {\"u\":"<<cur[q].p[0]<<",\"v\":"<<cur[q].p[1]<<",\"w\":"<<cur[q].w<<"}"<<(q+1<ck?",":"")<<"\n";
                            ofs << "]}\n";
                            stop.store(true);
                        }
                    }
                    if (ck < lb) { lb = ck; ni = 0; }
                    continue;
                }
                bool ok = do_flip(cur, rng);
                reduce_all(prob, cur, (s & 15) == 0);
                int ck = (int)cur.size();
                if (ck == 21) hits21.fetch_add(1, std::memory_order_relaxed);
                if (ck < best.load(std::memory_order_relaxed) && prob.verify(cur)) {
                    std::lock_guard<std::mutex> lk(mtx);
                    if (ck < best.load()) {
                        best.store(ck);
                        std::cout << "****** JACKPOT 3x3 k=" << ck << " FOUND!! ******\n" << std::flush;
                        stop.store(true);
                    }
                }
                if (ck < lb) { lb = ck; ni = 0; } else ni++;
                if (!ok || (ni > 300 && ck < 24)) { do_plus(cur, rng); ni = 0; }
            }
        }
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < 14; ++t) pool.emplace_back(worker, t);
    std::this_thread::sleep_for(std::chrono::seconds(45));
    stop.store(true);
    for (auto &th : pool) th.join();
    std::cout << "DONE anchored-23 3x3: best=" << best.load() << " hits21=" << hits21.load() << " steps=" << steps.load() << "\n";
    return 0;
}
