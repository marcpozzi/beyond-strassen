// Test if <4, 2, 4> drops from our new 23-gate Anchored-Winograd circuit to <= 22 (which would INSTANTLY give 4x4 <= 44!!)
// AND test if <3, 2, 3> drops from our new 14-gate circuit to <= 13!
// Uses COUPLED plus-transitions + 1-step lookahead + Cross-Anchor Quad + global linear dependence!
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread experiments/search_3x3_upper20_n2p.cpp -o /tmp/n2p_search

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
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

struct RectProb {
    int n, m, p, nA, nB, n_vars, n_out, n_pairs, n_words;
    std::vector<std::array<uint32_t, 32>> target_rows;
    RectProb(int n_, int m_, int p_) : n(n_), m(m_), p(p_), nA(n_*m_), nB(m_*p_), n_vars(n_*m_+m_*p_), n_out(n_*p_) {
        n_pairs = n_vars * (n_vars - 1) / 2;
        n_words = (n_pairs + 63) / 64;
        target_rows.assign(n_out, {});
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < p; ++j) {
                int s = i * p + j;
                for (int k = 0; k < m; ++k) {
                    int a = i * m + k, b = nA + k * p + j;
                    target_rows[s][a] ^= (1u << b);
                    target_rows[s][b] ^= (1u << a);
                }
            }
    }
    bool verify(const std::vector<Term> &terms) const {
        std::vector<std::array<uint32_t, 32>> acc(n_out);
        for (int s = 0; s < n_out; ++s) acc[s].fill(0);
        for (const auto &t : terms) {
            uint32_t u = t.p[0], v = t.p[1];
            if (!u || !v || u == v || !t.w) return false;
            uint32_t rows[32];
            for (int r = 0; r < n_vars; ++r)
                rows[r] = (((u >> r) & 1u) ? v : 0u) ^ (((v >> r) & 1u) ? u : 0u);
            for (int s = 0; s < n_out; ++s)
                if ((t.w >> s) & 1u)
                    for (int r = 0; r < n_vars; ++r) acc[s][r] ^= rows[r];
        }
        return acc == target_rows;
    }
    inline void biv_bits(uint32_t u, uint32_t v, uint64_t out[4]) const {
        out[0] = out[1] = out[2] = out[3] = 0;
        int bit = 0;
        for (int i = 0; i < n_vars; ++i) {
            uint32_t row = (((u >> i) & 1u) ? v : 0u) ^ (((v >> i) & 1u) ? u : 0u);
            row >>= (i + 1);
            int cnt = n_vars - 1 - i;
            int w = bit >> 6, sh = bit & 63;
            out[w] |= ((uint64_t)row << sh);
            if (sh + cnt > 64) out[w + 1] |= ((uint64_t)row >> (64 - sh));
            bit += cnt;
        }
    }
};

static bool reduce_lindep(const RectProb &prob, std::vector<Term> &terms) {
    int k = (int)terms.size();
    if (k <= 1 || k > 64) return false;
    uint64_t basis[64][4], dep[64];
    int pw[64], pb[64], rk = 0;
    for (int idx = 0; idx < k; ++idx) {
        uint64_t v[4]; prob.biv_bits(terms[idx].p[0], terms[idx].p[1], v);
        uint64_t d = (1ULL << idx);
        for (int b = 0; b < rk; ++b)
            if ((v[pw[b]] >> pb[b]) & 1ULL) {
                for (int w = 0; w < prob.n_words; ++w) v[w] ^= basis[b][w];
                d ^= dep[b];
            }
        int wp = -1, bp = -1;
        for (int w = 0; w < prob.n_words; ++w) if (v[w]) { wp = w; bp = __builtin_ctzll(v[w]); break; }
        if (wp == -1) {
            int t0 = __builtin_ctzll(d); uint32_t w0 = terms[t0].w;
            uint64_t rest = d ^ (1ULL << t0);
            while (rest) { int t = __builtin_ctzll(rest); rest &= rest - 1; terms[t].w ^= w0; }
            terms.erase(terms.begin() + t0);
            return true;
        } else {
            for (int w = 0; w < prob.n_words; ++w) basis[rk][w] = v[w];
            dep[rk] = d; pw[rk] = wp; pb[rk] = bp; rk++;
        }
    }
    return false;
}

static bool reduce_all(const RectProb &prob, std::vector<Term> &terms, bool ld = true) {
    bool any = false, ch = true;
    while (ch) {
        ch = false;
        for (int i = (int)terms.size() - 1; i >= 0; --i)
            if (!terms[i].w || !terms[i].p[0]) { terms.erase(terms.begin() + i); ch = true; any = true; }
        int k = (int)terms.size();
        for (int i = 0; i < k && !ch; ++i)
            for (int j = i + 1; j < k; ++j) {
                if (planes_equal(terms[i].p, terms[j].p)) {
                    terms[i].w ^= terms[j].w; terms.erase(terms.begin() + j); ch = true; any = true; break;
                }
                if (terms[i].w == terms[j].w) {
                    uint32_t yi, yj;
                    uint32_t x = planes_intersect(terms[i].p, terms[j].p, yi, yj);
                    if (x) { terms[i] = make_term(x, yi ^ yj, terms[i].w); terms.erase(terms.begin() + j); ch = true; any = true; break; }
                }
            }
        if (ch) continue;
        if (ld && reduce_lindep(prob, terms)) { ch = true; any = true; }
    }
    return any;
}

static bool try_lookahead(const RectProb &prob, std::vector<Term> &terms) {
    int k = (int)terms.size();
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j) {
            uint32_t yi, yj;
            uint32_t x = planes_intersect(terms[i].p, terms[j].p, yi, yj);
            if (x) {
                uint32_t np[3];
                if (make_plane(x, yi ^ yj, np)) {
                    uint32_t nw = terms[i].w ^ terms[j].w;
                    for (int ch = 0; ch < 2; ++ch) {
                        const uint32_t *pa = ch ? np : terms[i].p; uint32_t wa = ch ? terms[i].w : nw;
                        const uint32_t *pb = ch ? terms[j].p : np; uint32_t wb = ch ? nw : terms[j].w;
                        for (int m = 0; m < k; ++m) {
                            if (m == i || m == j) continue;
                            uint32_t d1, d2;
                            if (planes_equal(np, terms[m].p) ||
                                (terms[m].w == wa && planes_intersect(pa, terms[m].p, d1, d2)) ||
                                (terms[m].w == wb && planes_intersect(pb, terms[m].p, d1, d2))) {
                                Term ta, tb; memcpy(ta.p, pa, 12); ta.w = wa; memcpy(tb.p, pb, 12); tb.w = wb;
                                terms[i] = ta; terms[j] = tb; reduce_all(prob, terms, true); return true;
                            }
                        }
                    }
                }
            }
            if (terms[i].w == terms[j].w) {
                uint32_t B[4] = {terms[i].p[0], terms[i].p[1], terms[j].p[0], terms[j].p[1]};
                auto comb = [&](uint8_t mask) -> uint32_t {
                    uint32_t r = 0;
                    if (mask & 1) r ^= B[0]; if (mask & 2) r ^= B[1];
                    if (mask & 4) r ^= B[2]; if (mask & 8) r ^= B[3];
                    return r;
                };
                for (int sp = 1; sp < 10; ++sp) {
                    uint32_t p1[3], p2[3];
                    if (!make_plane(comb(SYMP_PAIRS[sp][0]), comb(SYMP_PAIRS[sp][1]), p1)) continue;
                    if (!make_plane(comb(SYMP_PAIRS[sp][2]), comb(SYMP_PAIRS[sp][3]), p2)) continue;
                    for (int m = 0; m < k; ++m) {
                        if (m == i || m == j) continue;
                        uint32_t d1, d2;
                        if (planes_equal(p1, terms[m].p) || planes_equal(p2, terms[m].p) ||
                            (terms[m].w == terms[i].w && (planes_intersect(p1, terms[m].p, d1, d2) || planes_intersect(p2, terms[m].p, d1, d2)))) {
                            memcpy(terms[i].p, p1, 12); memcpy(terms[j].p, p2, 12);
                            reduce_all(prob, terms, true); return true;
                        }
                    }
                }
            }
        }
    return false;
}

static bool do_flip(std::vector<Term> &terms, XorShift64 &rng) {
    struct M { uint8_t type, i, j, var; uint32_t x, yi, yj; };
    static thread_local std::vector<M> ms;
    ms.clear();
    int k = (int)terms.size();
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j) {
            uint32_t yi, yj;
            uint32_t x = planes_intersect(terms[i].p, terms[j].p, yi, yj);
            if (x) { ms.push_back({1,(uint8_t)i,(uint8_t)j,0,x,yi,yj}); ms.push_back({1,(uint8_t)i,(uint8_t)j,1,x,yi,yj}); }
            if (terms[i].w == terms[j].w) ms.push_back({2,(uint8_t)i,(uint8_t)j,(uint8_t)(1+rng.next_u32(9)),0,0,0});
        }
    if (ms.empty()) return false;
    auto m = ms[rng.next_u32((uint32_t)ms.size())];
    if (m.type == 1) {
        uint32_t np[3]; make_plane(m.x, m.yi ^ m.yj, np);
        uint32_t nw = terms[m.i].w ^ terms[m.j].w;
        if (m.var == 0) { terms[m.i].w = nw; memcpy(terms[m.j].p, np, 12); }
        else { memcpy(terms[m.i].p, np, 12); terms[m.j].w = nw; }
    } else {
        uint32_t B[4] = {terms[m.i].p[0], terms[m.i].p[1], terms[m.j].p[0], terms[m.j].p[1]};
        auto comb = [&](uint8_t mask) -> uint32_t {
            uint32_t r = 0;
            if (mask & 1) r ^= B[0]; if (mask & 2) r ^= B[1];
            if (mask & 4) r ^= B[2]; if (mask & 8) r ^= B[3];
            return r;
        };
        uint32_t p1[3], p2[3];
        if (make_plane(comb(SYMP_PAIRS[m.var][0]), comb(SYMP_PAIRS[m.var][1]), p1) &&
            make_plane(comb(SYMP_PAIRS[m.var][2]), comb(SYMP_PAIRS[m.var][3]), p2)) {
            memcpy(terms[m.i].p, p1, 12); memcpy(terms[m.j].p, p2, 12);
        }
    }
    return true;
}

static bool do_coupled_plus(std::vector<Term> &terms, XorShift64 &rng) {
    int k = (int)terms.size();
    int off = rng.next_u32(k);
    for (int di = 0; di < k; ++di) {
        int i = (off + di) % k;
        for (int j = i + 1; j < k; ++j) {
            if (terms[i].w == terms[j].w) continue;
            uint32_t xw = terms[i].w ^ terms[j].w;
            for (int m = 0; m < k; ++m) {
                if (m == i || m == j || terms[m].w != xw) continue;
                int ri = rng.next_u32(3), rj = rng.next_u32(3);
                uint32_t ui = terms[i].p[ri], vi = terms[i].p[(ri+1)%3];
                uint32_t uj = terms[j].p[rj], vj = terms[j].p[(rj+1)%3];
                Term t1 = make_term(ui, vi, xw), t2 = make_term(ui, vi ^ vj, terms[j].w), t3 = make_term(ui ^ uj, vj, terms[j].w);
                if (!t1.w || !t2.w || !t3.w) continue;
                uint32_t d1, d2;
                if (!planes_equal(t1.p, terms[m].p) && !planes_intersect(t1.p, terms[m].p, d1, d2)) {
                    uint32_t B[4] = {t1.p[0], t1.p[1], terms[m].p[0], terms[m].p[1]};
                    int sp = 1 + rng.next_u32(9);
                    auto comb = [&](uint8_t mask) -> uint32_t {
                        uint32_t r = 0;
                        if (mask & 1) r ^= B[0]; if (mask & 2) r ^= B[1];
                        if (mask & 4) r ^= B[2]; if (mask & 8) r ^= B[3];
                        return r;
                    };
                    uint32_t p1[3], p2[3];
                    if (make_plane(comb(SYMP_PAIRS[sp][0]), comb(SYMP_PAIRS[sp][1]), p1) &&
                        make_plane(comb(SYMP_PAIRS[sp][2]), comb(SYMP_PAIRS[sp][3]), p2)) {
                        memcpy(t1.p, p1, 12); memcpy(terms[m].p, p2, 12);
                    }
                }
                terms[i] = t1; terms[j] = t2; terms.push_back(t3);
                return true;
            }
        }
    }
    int i = rng.next_u32(k), j = rng.next_u32(k - 1); if (j >= i) j++;
    if (terms[i].w == terms[j].w) return false;
    Term t1 = make_term(terms[i].p[0], terms[i].p[1], terms[i].w ^ terms[j].w);
    Term t2 = make_term(terms[i].p[0], terms[i].p[1] ^ terms[j].p[1], terms[j].w);
    Term t3 = make_term(terms[i].p[0] ^ terms[j].p[0], terms[j].p[1], terms[j].w);
    if (!t1.w || !t2.w || !t3.w) return false;
    terms[i] = t1; terms[j] = t2; terms.push_back(t3);
    return true;
}

static std::vector<Term> seed_n2p(const RectProb &prob) {
    int n = prob.n, p = prob.p;
    auto a = [&](int i, int k) { return 1u << (i * 2 + k); };
    auto b = [&](int k, int j) { return 1u << (prob.nA + k * p + j); };
    auto c = [&](int i, int j) { return 1u << (i * p + j); };
    std::vector<Term> ts;
    for (int j = 1; j < p; ++j) {
        uint32_t w = 0; for (int i = 0; i < n; ++i) w |= c(i, j);
        ts.push_back(make_term(b(0, j) ^ b(0, 0), b(1, j), w));
    }
    for (int i = 0; i < n; ++i) {
        uint32_t wall = 0; for (int j = 0; j < p; ++j) wall |= c(i, j);
        ts.push_back(make_term(a(i, 0), a(i, 1) ^ b(0, 0), wall));
        ts.push_back(make_term(a(i, 1), a(i, 0) ^ b(1, 0), c(i, 0)));
        for (int j = 1; j < p; ++j)
            ts.push_back(make_term(a(i, 0) ^ b(1, j), a(i, 1) ^ b(0, j) ^ b(0, 0), c(i, j)));
    }
    return ts;
}

static void test_n2p(int n, int p, int seconds, const std::string &out_path) {
    RectProb prob(n, 2, p);
    auto seed = seed_n2p(prob);
    if (!prob.verify(seed)) { std::cerr << "n2p seed FAILED!\n"; return; }
    std::atomic<int> best{(int)seed.size()};
    std::atomic<uint64_t> steps{0};
    std::atomic<bool> stop{false};
    std::mutex mtx;
    std::vector<Term> best_t = seed;
    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        XorShift64 rng(0x22334455ULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL));
        while (!stop.load(std::memory_order_relaxed)) {
            std::vector<Term> cur;
            { std::lock_guard<std::mutex> lk(mtx); cur = best_t; }
            int climb = 1 + (int)rng.next_u32(3);
            for (int c = 0; c < climb; ++c) {
                do_coupled_plus(cur, rng);
                for (int f = 0; f < 6; ++f) do_flip(cur, rng);
            }
            int burn = 200 + rng.next_u32(800);
            for (int s = 0; s < burn && !stop.load(std::memory_order_relaxed); ++s) {
                steps.fetch_add(1, std::memory_order_relaxed);
                if (!do_flip(cur, rng)) do_coupled_plus(cur, rng);
                if (reduce_all(prob, cur, (s & 15) == 0) && (int)cur.size() < best.load(std::memory_order_relaxed)) {
                    if (prob.verify(cur)) {
                        std::lock_guard<std::mutex> lk(mtx);
                        if ((int)cur.size() < best.load()) {
                            best.store((int)cur.size()); best_t = cur;
                            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                            std::cout << "!!! [NEW BEST <" << n << ",2," << p << "> t=" << el << "s] k=" << cur.size() << " VERIFIED! !!!\n" << std::flush;
                            std::ofstream ofs(out_path);
                            ofs << "{\n  \"shape\": [" << n << ",2," << p << "], \"num_gates\": " << cur.size() << ", \"gates\": [\n";
                            for (size_t i = 0; i < cur.size(); ++i) {
                                ofs << "    {\"u\": " << cur[i].p[0] << ", \"v\": " << cur[i].p[1] << ", \"w\": " << cur[i].w << "}" << (i+1<cur.size()?",":"") << "\n";
                            }
                            ofs << "  ]\n}\n";
                        }
                    }
                }
            }
            for (int s = 0; s < 10000 && !stop.load(std::memory_order_relaxed); ++s) {
                steps.fetch_add(1, std::memory_order_relaxed);
                if ((s & 7) == 0 && try_lookahead(prob, cur) && (int)cur.size() < best.load(std::memory_order_relaxed)) {
                    if (prob.verify(cur)) {
                        std::lock_guard<std::mutex> lk(mtx);
                        if ((int)cur.size() < best.load()) {
                            best.store((int)cur.size()); best_t = cur;
                            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                            std::cout << "!!! [NEW BEST <" << n << ",2," << p << "> t=" << el << "s] k=" << cur.size() << " VERIFIED! !!!\n" << std::flush;
                        }
                    }
                }
                if (!do_flip(cur, rng)) break;
                reduce_all(prob, cur, (s & 15) == 0);
            }
        }
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < 16; ++t) pool.emplace_back(worker, t);
    std::this_thread::sleep_for(std::chrono::seconds(seconds));
    stop.store(true);
    for (auto &th : pool) th.join();
    std::cout << "DONE <" << n << ",2," << p << ">: best=" << best.load() << " (seed=" << seed.size() << ", steps=" << steps.load() << ")\n" << std::flush;
}

int main() {
    test_n2p(3, 3, 20, "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/three-by-three-upper20-n2p-323.json");
    test_n2p(4, 4, 30, "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/four-by-four-upper45-n2p-424.json");
    return 0;
}
