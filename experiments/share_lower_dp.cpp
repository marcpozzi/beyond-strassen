// Generate lower-bound certificates on subspaces of eight scalar matrix-product outputs.
// c++ -std=c++17 -O3 experiments/share_lower_dp.cpp -o /tmp/bs-share-dp
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string_view>
#include <unordered_map>
#include <unordered_set>

struct Basis {
    // Reduced binary rows indexed by their most significant set bit.
    std::array<uint8_t, 8> rows{};

    int dimension() const {
        return std::count_if(rows.begin(), rows.end(), [](int row) { return row != 0; });
    }

    int reduce(int x) const {
        for (int i = 7; i >= 0; --i) {
            if (x & (1 << i)) x ^= rows[i];
        }
        return x;
    }

    void add(int x) {
        x = reduce(x);
        if (x == 0) return;
        int pivot = 31 - __builtin_clz(x);
        for (auto& row : rows) {
            if (row & (1 << pivot)) row ^= x;
        }
        rows[pivot] = x;
    }

    uint64_t key() const {
        uint64_t packed = 0;
        for (int row : rows) packed = (packed << 8) | row;
        return packed;
    }

    std::array<int, 8> generators() const {
        std::array<int, 8> basis{};
        std::copy_if(rows.begin(), rows.end(), basis.begin(), [](int row) { return row != 0; });
        return basis;
    }
};

struct Bound {
    Basis right_image, left_image, left_kernel;
    int cost = 0;
    int choice = 0; // zero for the base case, -1 for a cut, positive for elimination
    uint64_t tree_size = 1;
};

int left_variables;
// action[output_mask][left_input] is the coefficient vector on all eight right bits.
int action[256][256];
std::unordered_map<uint64_t, Bound> cache;
std::unordered_set<uint64_t> emitted;

void initialize(const std::array<int, 4>& generators, int count) {
    left_variables = 4 + count;
    for (int x = 0; x < (1 << left_variables); ++x) {
        int a[2] = {x & 15, x & 15};
        for (int i = 0; i < count; ++i) {
            if (x & (16 << i)) a[1] ^= generators[i];
        }
        for (int mask = 0; mask < 256; ++mask) {
            for (int index = 0; index < 8; ++index) {
                if (!(mask & (1 << index))) continue;
                int block = index / 4, row = index % 4 / 2, column = index % 2;
                for (int inner = 0; inner < 2; ++inner) {
                    if (a[block] & (1 << (2 * row + inner))) {
                        action[mask][x] ^= 1 << (4 * block + 2 * inner + column);
                    }
                }
            }
        }
    }
}

Basis hyperplane(const std::array<int, 8>& basis, int dimension, int normal) {
    int pivot = __builtin_ctz(normal);
    Basis child;
    for (int i = 0; i < dimension; ++i) {
        if (i == pivot) continue;
        int row = basis[i];
        if (normal & (1 << i)) row ^= basis[pivot];
        child.add(row);
    }
    return child;
}

void joint_images(const Basis& space, Bound& bound) {
    for (int mask : space.rows) {
        if (!mask) continue;
        for (int i = 0; i < left_variables; ++i) {
            bound.right_image.add(action[mask][1 << i]);
        }
        for (int j = 0; j < 8; ++j) {
            int column = 0;
            for (int i = 0; i < left_variables; ++i) {
                if (action[mask][1 << i] & (1 << j)) column |= 1 << i;
            }
            bound.left_image.add(column);
        }
    }
    for (int x = 1; x < (1 << left_variables); ++x) {
        bool in_kernel = true;
        for (int row : bound.left_image.rows) {
            if (__builtin_parity(x & row)) {
                in_kernel = false;
                break;
            }
        }
        if (in_kernel) bound.left_kernel.add(x);
    }
}

const Bound& solve(const Basis& space) {
    auto found = cache.find(space.key());
    if (found != cache.end()) return found->second;
    Bound result;
    joint_images(space, result);

    int dimension = space.dimension();
    auto basis = space.generators();
    int cheapest_child = 100;
    uint64_t cut_size = 1;
    for (int normal = 1; normal < (1 << dimension); ++normal) {
        const Bound& child = solve(hyperplane(basis, dimension, normal));
        int left_drop = result.left_image.dimension() - child.left_image.dimension();
        int right_drop = result.right_image.dimension() - child.right_image.dimension();

        // On the right kernel, coefficient vectors are taken modulo its annihilator.
        Basis restricted;
        int extra = basis[__builtin_ctz(normal)];
        if (left_drop && right_drop) {
            for (int x : child.left_kernel.rows) {
                if (x) restricted.add(child.right_image.reduce(action[extra][x]));
            }
        }
        int cost = child.cost + left_drop + right_drop - restricted.dimension();
        bool cheaper_witness = result.choice == 0 || child.tree_size + 1 < result.tree_size;
        if (cost > result.cost || (cost == result.cost && cheaper_witness)) {
            result.cost = cost;
            result.choice = normal;
            result.tree_size = child.tree_size + 1;
        }
        cheapest_child = std::min(cheapest_child, child.cost);
        cut_size += child.tree_size;
    }
    if (dimension && (cheapest_child + 1 > result.cost ||
                      (cheapest_child + 1 == result.cost && cut_size < result.tree_size))) {
        result.cost = cheapest_child + 1;
        result.choice = -1;
        result.tree_size = cut_size;
    }
    return cache.emplace(space.key(), result).first->second;
}

void print_basis(std::ostream& out, const Basis& space) {
    out << "[";
    bool first = true;
    for (int row : space.rows) {
        if (!row) continue;
        if (!first) out << ",";
        out << row;
        first = false;
    }
    out << "]";
}

void certificate(std::ostream& out, const Basis& space) {
    if (!emitted.insert(space.key()).second) return;
    const Bound& result = cache.at(space.key());
    auto basis = space.generators();
    int dimension = space.dimension();
    if (result.choice < 0) {
        for (int h = 1; h < (1 << dimension); ++h) {
            certificate(out, hyperplane(basis, dimension, h));
        }
    } else if (result.choice > 0) {
        certificate(out, hyperplane(basis, dimension, result.choice));
    }

    if (dimension) out << ",\n";
    out << "[";
    print_basis(out, space);
    out << "," << result.cost << ",";
    if (result.choice > 0) {
        out << "\"eliminate\",";
        print_basis(out, hyperplane(basis, dimension, result.choice));
    } else if (result.choice < 0) {
        out << "\"cut\"";
    } else {
        out << "\"zero\"";
    }
    out << "]";
}

int main(int argc, char** argv) {
    const char* certificate_path = nullptr;
    int first_generator = 1;
    if (argc >= 3 && std::string_view(argv[1]) == "--certificate") {
        certificate_path = argv[2];
        first_generator = 3;
    }
    int count = argc - first_generator;
    if (count < 1 || count > 4) return 2;
    std::array<int, 4> generators{};
    for (int i = 0; i < count; ++i) {
        std::string_view arg(argv[first_generator + i]);
        const char* end = arg.data() + arg.size();
        auto parsed = std::from_chars(arg.data(), end, generators[i]);
        if (parsed.ec != std::errc{} || parsed.ptr != end || generators[i] < 0 || generators[i] > 15) {
            std::cerr << "Expected a decimal 4-bit matrix mask.\n";
            return 2;
        }
    }
    initialize(generators, count);
    Basis all;
    for (int i = 0; i < 8; ++i) all.add(1 << i);
    int result = solve(all).cost;

    std::array<int, 20> histogram{};
    for (int h = 1; h < 256; ++h) {
        ++histogram.at(solve(hyperplane(all.generators(), 8, h)).cost);
    }
    std::cout << "L=";
    for (int i = 0; i < count; ++i) std::cout << generators[i] << ",";
    std::cout << " full lower " << result << " subspaces " << cache.size()
              << " hyperplane lower histogram";
    for (int i = 0; i < static_cast<int>(histogram.size()); ++i) {
        if (histogram[i]) std::cout << " " << i << ":" << histogram[i];
    }
    std::cout << "\n";
    if (certificate_path) {
        std::ofstream out(certificate_path);
        if (!out) return 3;
        out << "[\n";
        certificate(out, all);
        out << "\n]\n";
        out.close();
        if (!out) return 3;
        std::cout << "Certificate has " << emitted.size() << " nodes.\n";
    }
}
