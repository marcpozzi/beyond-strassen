// Rectangular <n, m, p> Alternating-Bivector Flip Graph Engine over F_2!
// Tests if ANY small rectangular MM tensor beats GSU/Winograd/bilinear bounds:
//   - <4, 2, 4>: Winograd = 24 -> if <= 22, INSTANTLY gives 4x4 <= 44!!
//   - <3, 2, 3>: Winograd = 15 -> if <= 14, new non-GSU trick!
//   - <3, 3, 2>: GSU = 15      -> if <= 14, beats GSU!
//   - <2, 3, 2>: Bilinear = 11 -> if <= 10, new trick!
//   - <2, 4, 2>: 2xStrassen=14 -> if <= 13, new trick!
//   - <3, 3, 4>: GSU = 27      -> if <= 26, beats GSU!
//
// Compile: clang++ -O3 -march=native -std=c++20 -pthread experiments/search_3x3_upper20_rect.cpp -o /tmp/rect_flip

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
    int n, m, p; // A: n x m, B: m x p, C: n x p
    int nA, nB, n_vars, n_out, n_pairs, n_words;
    std::vector<std::array<uint32_t, 32>> target_rows;

    RectProb(int n_, int m_, int p_) : n(n_), m(m_), p(p_), nA(n_*m_), nB(m_*p_), n_vars(n_*m_+m_*p_), n_out(n_*p_) {
        n_pairs = n_vars * (n_vars - 1) / 2;
        n_words = (n_pairs + 63) / 64;
        target_rows.assign(n_out, {});
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < p; ++j) {
                int s = i * p + j;
                for (int k = 0; k < m; ++k) {
                    int a_idx = i * m + k, b_idx = nA + k * p + j;
                    target_rows[s][a_idx] ^= (1u << b_idx);
                    target_rows[s][b_idx] ^= (1u << a_idx);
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
            for (int r = 0; r < n_vars; ++r) {
                uint32_t row = 0;
                if ((u >> r) & 1u) row ^= v;
                if ((v >> r) & 1u) row ^= u;
                rows[r] = row;
            }
            for (int s = 0; s < n_out; ++s)
                if ((t.w >> s) & 1u)
                    for (int r = 0; r < n_vars; ++r) acc[s][r] ^= rows[r];
        }
        for (int s = 0; s < n_out; ++s)
            for (int r = 0; r < n_vars; ++r)
                if (acc[s][r] != target_rows[s][r]) return false;
        return true;
    }

    inline void bivector_bits(uint32_t u, uint32_t v, uint64_t out[8]) const {
        for (int w = 0; w < n_words; ++w) out[w] = 0;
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
    uint64_t basis[64][8], dep[64];
    int pw[64], pb[64], rk = 0;
    for (int idx = 0; idx < k; ++idx) {
        uint64_t v[8]; prob.bivector_bits(terms[idx].p[0], terms[idx].p[1], v);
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

static bool reduce_all(const RectProb &prob, std::vector<Term> &terms, bool lindep = true) {
    bool any = false, changed = true;
    while (changed) {
        changed = false;
        for (int i = (int)terms.size() - 1; i >= 0; --i)
            if (!terms[i].w || !terms[i].p[0]) { terms.erase(terms.begin() + i); changed = true; any = true; }
        int k = (int)terms.size();
        for (int i = 0; i < k && !changed; ++i)
            for (int j = i + 1; j < k; ++j) {
                if (planes_equal(terms[i].p, terms[j].p)) {
                    terms[i].w ^= terms[j].w; terms.erase(terms.begin() + j); changed = true; any = true; break;
                }
                if (terms[i].w == terms[j].w) {
                    uint32_t yi, yj;
                    uint32_t x = planes_intersect(terms[i].p, terms[j].p, yi, yj);
                    if (x) {
                        terms[i] = make_term(x, yi ^ yj, terms[i].w);
                        terms.erase(terms.begin() + j); changed = true; any = true; break;
                    }
                }
            }
        if (changed) continue;
        if (lindep && reduce_lindep(prob, terms)) { changed = true; any = true; }
    }
    return any;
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
            if (terms[i].w == terms[j].w) {
                uint8_t sp = (uint8_t)(1 + rng.next_u32(9));
                ms.push_back({2,(uint8_t)i,(uint8_t)j,sp,0,0,0});
            }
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

static bool do_plus(std::vector<Term> &terms, XorShift64 &rng) {
    int k = (int)terms.size();
    if (k < 2) return false;
    int i = rng.next_u32(k), j = rng.next_u32(k - 1);
    if (j >= i) j++;
    if (terms[i].w == terms[j].w) return false;
    int ri = rng.next_u32(3), rj = rng.next_u32(3);
    uint32_t ui = terms[i].p[ri], vi = terms[i].p[(ri+1)%3];
    uint32_t uj = terms[j].p[rj], vj = terms[j].p[(rj+1)%3];
    uint32_t wi = terms[i].w, wj = terms[j].w;
    Term t1 = make_term(ui, vi, wi ^ wj);
    Term t2 = make_term(ui, vi ^ vj, wj);
    Term t3 = make_term(ui ^ uj, vj, wj);
    if (!t1.w || !t2.w || !t3.w) return false;
    terms[i] = t1; terms[j] = t2; terms.push_back(t3);
    return true;
}

static std::vector<Term> seed_rect_schoolbook(const RectProb &prob) {
    std::vector<Term> ts;
    for (int i = 0; i < prob.n; ++i)
        for (int j = 0; j < prob.p; ++j)
            for (int k = 0; k < prob.m; ++k)
                ts.push_back(make_term(1u << (i*prob.m + k), 1u << (prob.nA + k*prob.p + j), 1u << (i*prob.p + j)));
    return ts;
}

static std::vector<Term> seed_rect_winograd(const RectProb &prob) {
    std::vector<Term> ts;
    int pairs = prob.m / 2;
    for (int i = 0; i < prob.n; ++i) {
        uint32_t w = 0; for (int j = 0; j < prob.p; ++j) w |= (1u << (i*prob.p + j));
        for (int q = 0; q < pairs; ++q) ts.push_back(make_term(1u<<(i*prob.m+2*q), 1u<<(i*prob.m+2*q+1), w));
    }
    for (int j = 0; j < prob.p; ++j) {
        uint32_t w = 0; for (int i = 0; i < prob.n; ++i) w |= (1u << (i*prob.p + j));
        for (int q = 0; q < pairs; ++q) ts.push_back(make_term(1u<<(prob.nA+(2*q)*prob.p+j), 1u<<(prob.nA+(2*q+1)*prob.p+j), w));
    }
    for (int i = 0; i < prob.n; ++i)
        for (int j = 0; j < prob.p; ++j) {
            for (int q = 0; q < pairs; ++q)
                ts.push_back(make_term((1u<<(i*prob.m+2*q))|(1u<<(prob.nA+(2*q+1)*prob.p+j)),
                                       (1u<<(i*prob.m+2*q+1))|(1u<<(prob.nA+(2*q)*prob.p+j)),
                                       1u << (i*prob.p + j)));
            if (prob.m % 2 == 1)
                ts.push_back(make_term(1u<<(i*prob.m+prob.m-1), 1u<<(prob.nA+(prob.m-1)*prob.p+j), 1u<<(i*prob.p+j)));
        }
    return ts;
}

static void save_json(const std::string &path, int n, int m, int p, const std::vector<Term> &ts) {
    std::ofstream ofs(path);
    ofs << "{\n  \"shape\": [" << n << "," << m << "," << p << "],\n  \"num_gates\": " << ts.size() << ",\n  \"gates\": [\n";
    for (size_t i = 0; i < ts.size(); ++i) {
        ofs << "    {\"u\": " << ts[i].p[0] << ", \"v\": " << ts[i].p[1] << ", \"w\": " << ts[i].w << "}";
        if (i + 1 < ts.size()) ofs << ",";
        ofs << "\n";
    }
    ofs << "  ]\n}\n";
}

static void run_shape(int n, int m, int p, int seconds, int threads, const std::string &out_path) {
    RectProb prob(n, m, p);
    auto sb = seed_rect_schoolbook(prob);
    auto wino = seed_rect_winograd(prob);
    if (!prob.verify(sb) || !prob.verify(wino)) { std::cerr << "Rect seed failed!\n"; return; }
    std::atomic<int> best{(int)std::min(sb.size(), wino.size())};
    std::atomic<bool> stop{false};
    std::mutex mtx;
    std::vector<Term> best_t = (wino.size() <= sb.size()) ? wino : sb;
    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        XorShift64 rng(0x11223344ULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL) ^
                       (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
        while (!stop.load(std::memory_order_relaxed)) {
            std::vector<Term> cur;
            int pick = rng.next_u32(3);
            if (pick == 0) cur = sb;
            else if (pick == 1) cur = wino;
            else { std::lock_guard<std::mutex> lk(mtx); cur = best_t; do_plus(cur, rng); do_plus(cur, rng); }
            int lb = (int)cur.size(), ni = 0;
            for (int s = 0; s < 30000 && !stop.load(std::memory_order_relaxed); ++s) {
                bool ok = do_flip(cur, rng);
                reduce_all(prob, cur, (s & 15) == 0);
                int ck = (int)cur.size();
                if (ck < lb) {
                    lb = ck; ni = 0;
                    if (ck < best.load(std::memory_order_relaxed)) {
                        if (prob.verify(cur)) {
                            std::lock_guard<std::mutex> lk(mtx);
                            if (ck < best.load()) {
                                best.store(ck); best_t = cur;
                                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                std::cout << "  [NEW BEST <" << n << "," << m << "," << p << "> t=" << el << "s] k=" << ck << " VERIFIED!\n" << std::flush;
                                if (!out_path.empty()) save_json(out_path, n, m, p, cur);
                            }
                        }
                    }
                } else ni++;
                if (!ok || (ni > 300 && ck < lb + 2)) { do_plus(cur, rng); ni = 0; }
            }
        }
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
    std::this_thread::sleep_for(std::chrono::seconds(seconds));
    stop.store(true);
    for (auto &th : pool) th.join();
    std::cout << "RESULT <" << n << "," << m << "," << p << ">: best k=" << best.load()
              << " (schoolbook=" << sb.size() << ", winograd=" << wino.size() << ")\n" << std::flush;
}

int main() {
    run_shape(2, 3, 2, 10, 12, "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/three-by-three-upper20-rect-232.json");
    run_shape(3, 2, 3, 15, 12, "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/three-by-three-upper20-rect-323.json");
    run_shape(3, 3, 2, 15, 12, "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/three-by-three-upper20-rect-332.json");
    run_shape(4, 2, 4, 25, 14, "/Users/marcospozzi/Documents/ChatGPT/rh/repos/beyond-strassen/certificates/four-by-four-upper45-rect-424.json");
    return 0;
}
