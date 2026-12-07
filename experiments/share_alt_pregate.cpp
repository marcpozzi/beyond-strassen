// Exact classification of one matrix-only product supplied before three ANDs
// for one vector. Each six-variable function is its full 64-row truth table.
// Build: c++ -O3 -std=c++17 experiments/share_alt_pregate.cpp -o /tmp/pregate
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>

using Word = std::uint64_t;

unsigned leadingBit(Word nonzero) {
    return 63 - __builtin_clzll(nonzero);
}

struct Space {
    std::array<Word, 64> pivots{};
    std::vector<Word> generators;

    Word reduce(Word value) const {
        Word remainder = 0;
        while (value) {
            unsigned index = leadingBit(value);
            if (pivots[index]) {
                value ^= pivots[index];
            } else {
                Word bit = Word{1} << index;
                remainder |= bit;
                value ^= bit;
            }
        }
        return remainder;
    }

    bool add(Word value) {
        Word remainder = reduce(value);
        if (!remainder) {
            return false;
        }
        pivots[leadingBit(remainder)] = remainder;
        generators.push_back(value);
        return true;
    }

    // Entry m is the sum of generators whose index bits are set in m.
    std::vector<Word> elements() const {
        std::vector<Word> sums{0};
        for (Word generator : generators) {
            const size_t count = sums.size();
            for (size_t i = 0; i < count; ++i) {
                sums.push_back(sums[i] ^ generator);
            }
        }
        return sums;
    }
};

// Add one product of reachable signals that lies in the envelope and gives
// a new direction. For each left operand, solve for all possible right ones.
bool grow(Space& reachable, const Space& envelope) {
    const auto& generators = reachable.generators;
    const auto signals = reachable.elements();
    const size_t dimension = generators.size();

    // Each column is a remainder modulo the envelope. For left operand zero
    // the columns vanish. Flipping one generator updates them by one row.
    constexpr size_t maxDimension = 11;  // 8 initial signals and 3 more gates.
    assert(dimension <= maxDimension);
    std::array<std::array<Word, maxDimension>, maxDimension> productsModuloEnvelope{};
    for (size_t i = 0; i < dimension; ++i) {
        for (size_t j = 0; j < dimension; ++j) {
            productsModuloEnvelope[i][j] = envelope.reduce(generators[i] & generators[j]);
        }
    }

    std::array<Word, maxDimension> columns{};
    for (unsigned step = 1; step < signals.size(); ++step) {
        const unsigned leftMask = step ^ (step >> 1);  // Gray code
        const unsigned flipped = __builtin_ctz(step);
        for (size_t j = 0; j < dimension; ++j) {
            columns[j] ^= productsModuloEnvelope[flipped][j];
        }

        // Preserve the right operand's coefficients through elimination. A
        // dependent column yields one kernel basis vector. If the kernel
        // yields any new product, one of these basis vectors yields one.
        std::array<Word, 64> pivots{};
        std::array<unsigned, 64> pivotMasks{};
        for (size_t j = 0; j < dimension; ++j) {
            Word remainder = columns[j];
            unsigned rightMask = 1u << j;
            while (remainder) {
                unsigned index = leadingBit(remainder);
                if (!pivots[index]) {
                    pivots[index] = remainder;
                    pivotMasks[index] = rightMask;
                    break;
                }
                remainder ^= pivots[index];
                rightMask ^= pivotMasks[index];
            }
            if (!remainder && reachable.add(signals[leftMask] & signals[rightMask])) {
                return true;
            }
        }
    }
    return false;
}

// Literal alternative. Even masks suffice because bit zero selects constant
// one: complementing an operand changes its product by a reachable signal.
bool literalGrow(Space& reachable, const Space& envelope) {
    const auto envelopeSignals = envelope.elements();
    const auto signals = reachable.elements();
    const std::unordered_set<Word> allowed(envelopeSignals.begin(), envelopeSignals.end());
    const std::unordered_set<Word> available(signals.begin(), signals.end());

    for (size_t i = 2; i < signals.size(); i += 2) {
        for (size_t j = 2; j < i; j += 2) {
            Word product = signals[i] & signals[j];
            if (allowed.count(product) && !available.count(product)) {
                return reachable.add(product);
            }
        }
    }
    return false;
}

void close(Space& reachable, const Space& envelope, bool literal) {
    const auto extend = literal ? literalGrow : grow;
    while (reachable.generators.size() < envelope.generators.size()) {
        if (!extend(reachable, envelope)) {
            break;
        }
    }
}

int determinant(int matrix) {
    int a = matrix & 1;
    int b = (matrix >> 1) & 1;
    int c = (matrix >> 2) & 1;
    int d = (matrix >> 3) & 1;
    return (a & d) ^ (b & c);
}

struct ColumnProblem {
    Space initial;
    Word top = 0;
    Word bottom = 0;

    bool solvedBy(const Space& reachable) const {
        return reachable.reduce(top) == 0 && reachable.reduce(bottom) == 0;
    }
};

ColumnProblem makeColumnProblem(unsigned p, unsigned q) {
    ColumnProblem problem;
    std::array<Word, 6> inputs{};
    Word sharedProduct = 0;
    for (unsigned row = 0; row < 64; ++row) {
        const Word bit = Word{1} << row;
        const unsigned matrix = row & 15;
        const unsigned vector = row >> 4;

        for (size_t i = 0; i < inputs.size(); ++i) {
            if ((row >> i) & 1) {
                inputs[i] |= bit;
            }
        }
        if (__builtin_parity(p & matrix) && __builtin_parity(q & matrix)) {
            sharedProduct |= bit;
        }
        if (__builtin_parity(matrix & vector)) {
            problem.top |= bit;
        }
        if (__builtin_parity((matrix >> 2) & vector)) {
            problem.bottom |= bit;
        }
    }
    problem.initial.add(~Word{0});
    for (Word input : inputs) {
        problem.initial.add(input);
    }
    problem.initial.add(sharedProduct);
    return problem;
}

void classifyPlane(int p, int q, bool literal) {
    const ColumnProblem problem = makeColumnProblem(p, q);
    Space base = problem.initial;
    base.add(problem.top);
    base.add(problem.bottom);
    assert(problem.initial.generators.size() == 8 && base.generators.size() == 10);

    Space reachable = problem.initial;
    close(reachable, base, literal);
    const auto signals = reachable.elements();

    // Three gates allow at most one dimension outside the base envelope.
    // Enumerate every direction that the first product outside it can add.
    std::set<Word> extraDirections;
    for (size_t i = 1; i < signals.size(); ++i) {
        for (size_t j = 1; j < i; ++j) {
            Word direction = base.reduce(signals[i] & signals[j]);
            if (direction) {
                extraDirections.insert(direction);
            }
        }
    }

    bool feasible = problem.solvedBy(reachable);
    for (Word direction : extraDirections) {
        if (feasible) {
            break;
        }
        Space envelope = base;
        envelope.add(direction);
        Space extended = reachable;
        close(extended, envelope, literal);
        feasible = problem.solvedBy(extended);
    }

    const int invertibles = determinant(p) + determinant(q) + determinant(p ^ q);
    const size_t initialGains = reachable.generators.size() - problem.initial.generators.size();
    std::printf("%d %d invertibles=%d initial-gains=%zu envelopes=%zu feasible=%d\n",
                p, q, invertibles, initialGains, extraDirections.size(), int(feasible));
    std::fflush(stdout);
}

int main(int argc, char** argv) {
    const bool literal = argc > 1 && std::string(argv[1]) == "--literal";
    const int firstArgument = literal ? 2 : 1;
    const int filterCount = argc - firstArgument;
    if (filterCount != 0 && filterCount != 2) {
        return 2;
    }

    const int selectedP = filterCount ? std::atoi(argv[firstArgument]) : 0;
    const int selectedQ = filterCount ? std::atoi(argv[firstArgument + 1]) : 0;
    for (int p = 1; p < 16; ++p) {
        for (int q = p + 1; q < 16; ++q) {
            // Take each plane once, in the order p < q < p XOR q.
            if (q >= (p ^ q)) {
                continue;
            }
            if (filterCount && (p != selectedP || q != selectedQ)) {
                continue;
            }
            classifyPlane(p, q, literal);
        }
    }
}
