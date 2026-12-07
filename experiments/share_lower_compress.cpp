// Generate the 288-symmetry-compressed lower-bound certificate for single-entry sharing
// (A_22 = A'_22 = d, even with an arbitrary Boolean oracle of d) with explicit biorthogonal
// private/public elimination witnesses for pure-kernel Lean 4 verification.
//
// Build: c++ -std=c++17 -O3 experiments/share_lower_compress.cpp -o /tmp/bs-share-compress
// Usage: /tmp/bs-share-compress [--lean lean/ShareLowerCert.lean] [--json certificates/share-lower-compressed.json]
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

struct Basis {
    std::array<uint8_t, 8> rows{};
    int dimension() const { int c = 0; for (int r : rows) if (r) ++c; return c; }
    int reduce(int x) const { for (int i = 7; i >= 0; --i) if (x & (1 << i)) x ^= rows[i]; return x; }
    void add(int x) {
        x = reduce(x);
        if (!x) return;
        int p = 31 - __builtin_clz(x);
        for (auto& r : rows) if (r & (1 << p)) r ^= x;
        rows[p] = x;
    }
    uint64_t key() const { uint64_t k = 0; for (int r : rows) k = (k << 8) | r; return k; }
    std::vector<uint8_t> gens() const {
        std::vector<uint8_t> b;
        for (int r : rows) if (r) b.push_back(static_cast<uint8_t>(r));
        return b;
    }
};

static int mat_mul(int X, int Y) {
    int xa = X & 1, xb = (X >> 1) & 1, xc = (X >> 2) & 1, xd = (X >> 3) & 1;
    int ya = Y & 1, yb = (Y >> 1) & 1, yc = (Y >> 2) & 1, yd = (Y >> 3) & 1;
    return ((xa & ya) ^ (xb & yc)) | (((xa & yb) ^ (xb & yd)) << 1) |
           (((xc & ya) ^ (xd & yc)) << 2) | (((xc & yb) ^ (xd & yd)) << 3);
}
static int det(int X) { return ((X & 1) & ((X >> 3) & 1)) ^ (((X >> 1) & 1) & ((X >> 2) & 1)); }
static int transp(int X) { return (X & 1) | (((X >> 2) & 1) << 1) | (((X >> 1) & 1) << 2) | (X & 8); }

// 288 symmetries indexed 0..287:
//   idx = ((((p1*2 + p2)*6 + q1)*6 + q2)*2 + sw)
//   p1, p2 in {0 -> I (9), 1 -> [[1,1],[0,1]] (11)}
//   q1, q2 in GL2 = {9, 6, 11, 13, 7, 14} (ordered explicitly!)
static const int P_LIST[2] = {9, 11};
static const int Q_LIST[6] = {9, 6, 11, 13, 7, 14};

static std::array<std::array<uint8_t, 8>, 288> sym_img;

static void init_syms() {
    for (int i = 0; i < 6; ++i) assert(det(Q_LIST[i]) == 1);
    int idx = 0;
    for (int p1 = 0; p1 < 2; ++p1)
    for (int p2 = 0; p2 < 2; ++p2)
    for (int q1 = 0; q1 < 6; ++q1)
    for (int q2 = 0; q2 < 6; ++q2)
    for (int sw = 0; sw < 2; ++sw) {
        std::array<uint8_t, 8> img{};
        for (int b = 0; b < 4; ++b) {
            int m1 = mat_mul(mat_mul(transp(P_LIST[p1]), 1 << b), transp(Q_LIST[q1]));
            int m2 = mat_mul(mat_mul(transp(P_LIST[p2]), 1 << b), transp(Q_LIST[q2]));
            if (sw == 0) { img[b] = m1; img[b + 4] = m2 << 4; }
            else { img[b] = m2 << 4; img[b + 4] = m1; }
        }
        sym_img[idx++] = img;
    }
    assert(idx == 288);
}

static uint8_t apply_sym(int sidx, uint8_t x) {
    uint8_t r = 0;
    for (int i = 0; i < 8; ++i) if (x & (1 << i)) r ^= sym_img[sidx][i];
    return r;
}

// Left variables indexed 0..6:
//   0=a1, 1=b1, 2=c1, 3=a2, 4=b2, 5=c2 (all 6 private left), 6=d (shared!)
// Right variables indexed 0..7:
//   0=B.a(e1), 1=B.b(f1), 2=B.c(g1), 3=B.d(h1), 4=C.a(e2), 5=C.b(f2), 6=C.c(g2), 7=C.d(h2)
// actLeft(mask, vL) -> 8-bit right mask (for vL in 0..127, bit 6 = d)
static uint8_t act_left_bit[256][7];
static uint8_t act_right_bit[256][8];

static void init_actions() {
    // Block 0 (outputs 0..3): A = (a1, b1; c1, d) -> left vars (0, 1; 2, 6), right vars (0, 1; 2, 3)
    // Block 1 (outputs 4..7): A' = (a2, b2; c2, d) -> left vars (3, 4; 5, 6), right vars (4, 5; 6, 7)
    int a_var[2][4] = {{0, 1, 2, 6}, {3, 4, 5, 6}};
    for (int m = 0; m < 256; ++m) {
        for (int l = 0; l < 7; ++l) act_left_bit[m][l] = 0;
        for (int r = 0; r < 8; ++r) act_right_bit[m][r] = 0;
        for (int idx = 0; idx < 8; ++idx) {
            if (!(m & (1 << idx))) continue;
            int blk = idx / 4, row = (idx % 4) / 2, col = idx % 2;
            for (int k = 0; k < 2; ++k) {
                int lv = a_var[blk][2 * row + k];
                int rv = 4 * blk + 2 * k + col;
                act_left_bit[m][lv] ^= (1 << rv);
                act_right_bit[m][rv] ^= (1 << lv);
            }
        }
    }
}

static uint8_t actLeft(uint8_t m, uint8_t vL) {
    uint8_t r = 0;
    for (int i = 0; i < 7; ++i) if (vL & (1 << i)) r ^= act_left_bit[m][i];
    return r;
}

static uint8_t actRight(uint8_t m, uint8_t vR) {
    uint8_t r = 0;
    for (int i = 0; i < 8; ++i) if (vR & (1 << i)) r ^= act_right_bit[m][i];
    return r;
}

static std::pair<Basis, int> canon_with_sym(const Basis& s) {
    auto g = s.gens();
    uint64_t bestk = s.key();
    Basis best = s;
    int best_s = 0;
    for (int si = 0; si < 288; ++si) {
        Basis t;
        for (uint8_t x : g) t.add(apply_sym(si, x));
        uint64_t tk = t.key();
        if (tk < bestk) { bestk = tk; best = t; best_s = si; }
    }
    // Note: apply_sym(best_s, s) == best; we also want inverse symmetry from best -> s!
    return {best, best_s};
}

static int invert_sym(int si) {
    // Find sj such that apply_sym(sj, apply_sym(si, x)) == x for all basis bits
    for (int sj = 0; sj < 288; ++sj) {
        bool ok = true;
        for (int b = 0; b < 8; ++b) {
            if (apply_sym(sj, apply_sym(si, 1 << b)) != (1 << b)) { ok = false; break; }
        }
        if (ok) return sj;
    }
    assert(false);
    return 0;
}

static std::vector<uint8_t> hp_gens(const std::vector<uint8_t>& basis, int norm) {
    int piv = __builtin_ctz(norm);
    std::vector<uint8_t> out;
    for (int i = 0; i < (int)basis.size(); ++i) {
        if (i == piv) continue;
        uint8_t row = basis[i];
        if (norm & (1 << i)) row ^= basis[piv];
        out.push_back(row);
    }
    return out;
}

static Basis basis_of(const std::vector<uint8_t>& v) {
    Basis b;
    for (uint8_t x : v) b.add(x);
    return b;
}

struct Bound {
    Basis r_img, l_img, l_ker; // l_img locks bit 6 (d)!
    int cost = 0, choice = 0;
    uint64_t tree = 1;
};

static std::unordered_map<uint64_t, Bound> cache;

static void jimg(const Basis& s, Bound& bd) {
    bd.l_img.add(1 << 6); // lock shared variable d!
    for (int m : s.rows) {
        if (!m) continue;
        for (int l = 0; l < 7; ++l) bd.r_img.add(act_left_bit[m][l]);
        for (int r = 0; r < 8; ++r) bd.l_img.add(act_right_bit[m][r]);
    }
    for (int x = 1; x < 64; ++x) { // private left vars 0..5 only!
        bool ok = true;
        for (int row : bd.l_img.rows) if (row && __builtin_parity(x & row)) { ok = false; break; }
        if (ok) bd.l_ker.add(x);
    }
}

static const Bound& solve(const Basis& s_raw) {
    Basis s = canon_with_sym(s_raw).first;
    auto it = cache.find(s.key());
    if (it != cache.end()) return it->second;
    Bound res;
    jimg(s, res);
    auto b = s.gens();
    int d = b.size();
    int cheapest = 100;
    std::unordered_set<uint64_t> uniq_kids;
    uint64_t cut_tree = 1;
    for (int n = 1; n < (1 << d); ++n) {
        Basis ch_raw = basis_of(hp_gens(b, n));
        Basis ch_can = canon_with_sym(ch_raw).first;
        const Bound& c = solve(ch_can);
        Bound ch_info;
        jimg(ch_raw, ch_info);
        int ld = res.l_img.dimension() - ch_info.l_img.dimension();
        int rd = res.r_img.dimension() - ch_info.r_img.dimension();
        Basis rest;
        uint8_t ex = b[__builtin_ctz(n)];
        if (ld && rd) {
            for (int x : ch_info.l_ker.rows) if (x) rest.add(ch_info.r_img.reduce(actLeft(ex, x)));
        }
        int cost = c.cost + ld + rd - rest.dimension();
        if (cost > res.cost || (cost == res.cost && (res.choice == 0 || c.tree + 1 < res.tree))) {
            res.cost = cost; res.choice = n; res.tree = c.tree + 1;
        }
        cheapest = std::min(cheapest, c.cost);
        if (uniq_kids.insert(ch_can.key()).second) cut_tree += c.tree;
    }
    if (d && (cheapest + 1 > res.cost || (cheapest + 1 == res.cost && cut_tree < res.tree))) {
        res.cost = cheapest + 1; res.choice = -1; res.tree = cut_tree;
    }
    return cache.emplace(s.key(), res).first->second;
}

// Find subset mask `m` such that xorMask(gens, m) == target!
static uint8_t find_subset_mask(const std::vector<uint8_t>& gens, uint8_t target) {
    int d = gens.size();
    for (int m = 0; m < (1 << d); ++m) {
        uint8_t acc = 0;
        for (int i = 0; i < d; ++i) if (m & (1 << i)) acc ^= gens[i];
        if (acc == target) return static_cast<uint8_t>(m);
    }
    assert(false);
    return 0;
}

// Compute explicit biorthogonal witnesses (vL, uR, vR, uL) achieving exact delta!
static void find_elim_witness(const std::vector<uint8_t>& H, uint8_t extra, int expected_delta,
                              std::vector<uint8_t>& vL, std::vector<uint8_t>& uR,
                              std::vector<uint8_t>& vR, std::vector<uint8_t>& uL) {
    vL.clear(); uR.clear(); vR.clear(); uL.clear();
    // 1. Collect ker_L(H) (subset of 0..63, no d!) and ker_R(H) (subset of 0..255)
    std::vector<uint8_t> kerL, kerR;
    for (int x = 1; x < 64; ++x) {
        bool ok = true;
        for (uint8_t h : H) if (actLeft(h, x) != 0) { ok = false; break; }
        if (ok) kerL.push_back(x);
    }
    for (int y = 1; y < 256; ++y) {
        bool ok = true;
        for (uint8_t h : H) if (actRight(h, y) != 0) { ok = false; break; }
        if (ok) kerR.push_back(y);
    }
    // 2. Pick vL: a basis of kerL modulo {x in kerL : actLeft(extra, x) == 0}!
    //    (We take ALL of kerL modulo ker(extra), then restrict vR to the orthogonal complement in kerR!)
    //    Check! Let imL = span { actLeft(extra, x) : x in kerL }.
    //    Then dim(vL) = dim(imL) = left_drop!
    Basis imL_basis;
    std::vector<uint8_t> act_vL;
    for (uint8_t x : kerL) {
        uint8_t ax = actLeft(extra, x);
        if (imL_basis.reduce(ax) != 0) {
            imL_basis.add(ax);
            vL.push_back(x);
            act_vL.push_back(ax);
        }
    }
    // 3. Pick vR: a basis of { y in kerR : parity(ax & y) == 0 for all ax in act_vL }
    //    modulo { y : actRight(extra, y) == 0 }!
    //    Notice dim(vR) = right_drop - cross_rank, so dim(vL) + dim(vR) == expected_delta ALWAYS!!
    Basis imR_basis;
    std::vector<uint8_t> act_vR;
    for (uint8_t y : kerR) {
        bool iso = true;
        for (uint8_t ax : act_vL) if (__builtin_parity(ax & y)) { iso = false; break; }
        if (!iso) continue;
        uint8_t ay = actRight(extra, y);
        if (imR_basis.reduce(ay) != 0) {
            imR_basis.add(ay);
            vR.push_back(y);
            act_vR.push_back(ay);
        }
    }
    assert((int)(vL.size() + vR.size()) == expected_delta);

    // 4. Find dual uR[0..kL-1] in 0..255 with parity(act_vL[a] & uR[b]) == (a == b)
    int kL = vL.size();
    uR.resize(kL);
    for (int b = 0; b < kL; ++b) {
        bool found = false;
        for (int u = 1; u < 256; ++u) {
            bool ok = true;
            for (int a = 0; a < kL; ++a) {
                if (__builtin_parity(act_vL[a] & u) != (a == b ? 1 : 0)) { ok = false; break; }
            }
            if (ok) { uR[b] = u; found = true; break; }
        }
        assert(found);
    }
    // 5. Find dual uL[0..kR-1] in 0..127 (includes bit 6 = d!) with parity(act_vR[a] & uL[b]) == (a == b)
    int kR = vR.size();
    uL.resize(kR);
    for (int b = 0; b < kR; ++b) {
        bool found = false;
        for (int u = 1; u < 128; ++u) {
            bool ok = true;
            for (int a = 0; a < kR; ++a) {
                if (__builtin_parity(act_vR[a] & u) != (a == b ? 1 : 0)) { ok = false; break; }
            }
            if (ok) { uL[b] = u; found = true; break; }
        }
        assert(found);
    }
}

struct EmitNode {
    std::vector<uint8_t> gens;
    int bound;
    int kind; // 0=zero, 1=elim, 2=cut
    // For elim:
    int child_idx = 0;
    int sym_idx = 0; // applySym(sym_idx, nodes[child_idx].gens) <= span(gens)
    uint8_t extra = 0;
    uint8_t extra_mask = 0;
    std::vector<uint8_t> child_sub_masks;
    std::vector<uint8_t> vL, uR, vR, uL;
    // For cut:
    struct CutChild { int child_idx; int sym_idx; std::vector<uint8_t> sub_masks; };
    std::vector<CutChild> cut_children;
};

static std::unordered_map<uint64_t, int> node_id;
static std::vector<EmitNode> emitted_nodes;

static int emit_dfs(const Basis& s_raw) {
    Basis s = canon_with_sym(s_raw).first;
    auto it = node_id.find(s.key());
    if (it != node_id.end()) return it->second;
    const Bound& b = cache.at(s.key());
    auto gens = s.gens();
    int d = gens.size();

    EmitNode en;
    en.gens = gens;
    en.bound = b.cost;
    if (b.choice == 0) {
        en.kind = 0;
        assert(d == 0 && b.cost == 0);
    } else if (b.choice > 0) {
        en.kind = 1;
        auto H_raw_gens = hp_gens(gens, b.choice);
        Basis H_raw = basis_of(H_raw_gens);
        auto [H_can, to_can] = canon_with_sym(H_raw);
        int cid = emit_dfs(H_can);
        int from_can = invert_sym(to_can); // apply_sym(from_can, H_can) == H_raw <= span(gens)!
        en.child_idx = cid;
        en.sym_idx = from_can;
        en.extra = gens[__builtin_ctz(b.choice)];
        en.extra_mask = find_subset_mask(gens, en.extra);
        // Transport H_can's gens via from_can
        std::vector<uint8_t> H_trans;
        for (uint8_t x : emitted_nodes[cid].gens) {
            uint8_t tx = apply_sym(from_can, x);
            H_trans.push_back(tx);
            en.child_sub_masks.push_back(find_subset_mask(gens, tx));
        }
        int delta = b.cost - emitted_nodes[cid].bound;
        assert(delta >= 0);
        find_elim_witness(H_trans, en.extra, delta, en.vL, en.uR, en.vR, en.uL);
    } else {
        en.kind = 2;
        assert(b.cost >= 2);
        for (int norm = 1; norm < (1 << d); ++norm) {
            auto H_raw_gens = hp_gens(gens, norm);
            Basis H_raw = basis_of(H_raw_gens);
            auto [H_can, to_can] = canon_with_sym(H_raw);
            int cid = emit_dfs(H_can);
            int from_can = invert_sym(to_can);
            assert(b.cost <= emitted_nodes[cid].bound + 1);
            EmitNode::CutChild cc;
            cc.child_idx = cid;
            cc.sym_idx = from_can;
            for (uint8_t x : emitted_nodes[cid].gens) {
                uint8_t tx = apply_sym(from_can, x);
                cc.sub_masks.push_back(find_subset_mask(H_raw_gens, tx));
            }
            en.cut_children.push_back(std::move(cc));
        }
    }
    int my_id = emitted_nodes.size();
    emitted_nodes.push_back(std::move(en));
    node_id[s.key()] = my_id;
    return my_id;
}

static void print_u8_list(std::ostream& out, const std::vector<uint8_t>& v) {
    out << "[";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i) out << ",";
        out << (int)v[i];
    }
    out << "]";
}

static void write_node_lit(std::ostream& out, const EmitNode& n) {
    out << "⟨";
    print_u8_list(out, n.gens);
    out << ", " << n.bound << ", ";
    if (n.kind == 0) {
        out << ".zero";
    } else if (n.kind == 1) {
        out << ".elim " << n.child_idx << " " << n.sym_idx << " "
            << (int)n.extra << " " << (int)n.extra_mask << " ";
        print_u8_list(out, n.child_sub_masks); out << " ";
        print_u8_list(out, n.vL); out << " ";
        print_u8_list(out, n.uR); out << " ";
        print_u8_list(out, n.vR); out << " ";
        print_u8_list(out, n.uL);
    } else {
        out << ".cut [";
        for (size_t j = 0; j < n.cut_children.size(); ++j) {
            if (j) out << ",";
            const auto& cc = n.cut_children[j];
            out << "⟨" << cc.child_idx << "," << cc.sym_idx << ",";
            print_u8_list(out, cc.sub_masks);
            out << "⟩";
        }
        out << "]";
    }
    out << "⟩";
}

// Emit balanced binary search tree over indices [lo, hi).
static void write_tree(std::ostream& out, size_t lo, size_t hi) {
    if (lo + 1 == hi) {
        out << "(.leaf n" << lo << ")";
        return;
    }
    size_t mid = lo + (hi - lo) / 2;
    out << "(.branch " << mid << " ";
    write_tree(out, lo, mid);
    out << " ";
    write_tree(out, mid, hi);
    out << ")";
}

static void write_lean_cert(const char* path) {
    std::ofstream out(path);
    assert(out.good());
    size_t ncnt = emitted_nodes.size();
    out << "/-! Auto-generated 288-symmetry-compressed certificate for single-entry sharing\n"
        << "    (A_22 = A'_22 = d, even with an arbitrary Boolean oracle of d).\n"
        << "    " << ncnt << " nodes total, indexed via a balanced binary tree for fast\n"
        << "    pure-kernel verification in ShareLower.lean. -/\n"
        << "namespace BeyondStrassen.ShareLowerCert\n\n"
        << "structure CutBranch where\n"
        << "  child : Nat\n"
        << "  sym : Nat\n"
        << "  masks : List Nat\n\n"
        << "inductive Rule where\n"
        << "  | zero\n"
        << "  | elim (child sym extra extraMask : Nat) (childMasks vL uR vR uL : List Nat)\n"
        << "  | cut (branches : List CutBranch)\n\n"
        << "structure CertNode where\n"
        << "  gens : List Nat\n"
        << "  bound : Nat\n"
        << "  rule : Rule\n\n";
    for (size_t i = 0; i < ncnt; ++i) {
        out << "def n" << i << " : CertNode := ";
        write_node_lit(out, emitted_nodes[i]);
        out << "\n";
    }
    out << "\ninductive NodeTree where\n"
        << "  | leaf (n : CertNode)\n"
        << "  | branch (mid : Nat) (l r : NodeTree)\n\n"
        << "def NodeTree.get : NodeTree → Nat → CertNode\n"
        << "  | .leaf n, _ => n\n"
        << "  | .branch mid l r, i => if i < mid then l.get i else r.get i\n\n"
        << "def tree : NodeTree := ";
    write_tree(out, 0, ncnt);
    out << "\n\ndef numNodes : Nat := " << ncnt << "\n"
        << "def rootIdx : Nat := " << (ncnt - 1) << "\n"
        << "def getNode (i : Nat) : CertNode := tree.get i\n\n"
        << "end BeyondStrassen.ShareLowerCert\n";
}

int main(int argc, char** argv) {
    init_syms();
    init_actions();
    Basis all;
    for (int i = 0; i < 8; ++i) all.add(1 << i);
    const Bound& root = solve(all);
    int root_id = emit_dfs(all);
    std::cout << "Root id=" << root_id << ", bound=" << root.cost
              << ", total compressed nodes=" << emitted_nodes.size() << "\n";
    for (int i = 1; i + 1 < argc; ++i) {
        if (std::string_view(argv[i]) == "--lean") {
            write_lean_cert(argv[i + 1]);
            std::cout << "Wrote Lean certificate to " << argv[i + 1] << "\n";
        }
    }
    return 0;
}
