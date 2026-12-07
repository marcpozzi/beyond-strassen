# Bounded 20-gate exploration, 5 December 2026

No 20-AND circuit was found. The random walks below are restricted to
depth-one circuits and give no global lower bound. The separate exhaustive
local calculation does establish a precise obstruction around the supplied
21-gate symmetric-pair circuit.

## Exact local obstruction

The 21 seed gate functions are linearly independent modulo affine functions.
Their 21 nonzero coefficient columns in the nine output readouts are all
distinct. Consequently retaining any 19 seed gate classes and adjoining one
new wire cannot compute the target: modulo those 19 classes, the target space
has dimension two, whereas the new wire supplies at most one. This assertion
does not restrict the function computed by the new wire.

For a depth-one replacement of three gates by two, the analogous target
quotient must have dimension at most two. Of the 1,330 three-element subsets,
only 13 pass this necessary test. For each such subset let R be the span of
the retained 18 gate classes and E=R+T, with T the nine target quadratics.
Here dim R=18 and dim E=20. If two new depth-one products suffice, their
quadratic classes must belong to E: their images must span the entire
two-dimensional target quotient, hence neither can have any component
outside E. Both classes must be decomposable alternating forms, equivalently
their polar matrices have rank two, and their nonzero E/R classes must differ.

All 2^20 forms in each of the 13 envelopes were enumerated. **There are no
rank-two forms in any nonzero quotient coset**, so no replacement exists.
The C++ enumerator uses a Gray-code walk. An independent Python/NumPy checker
constructs all binary sums, derives the target directly from ordinary matrix
multiplication, and confirms every count. Across the envelopes there are
10,223,616 forms in nonzero cosets.

Therefore a 20-gate **depth-one** circuit must change at least four quadratic
gate classes of this particular 21-gate seed. This is a local statement,
not an impossibility result for arbitrary 20-gate circuits or other seeds.

## Heuristic search

Each term is `(u,v,w)`: linear input masks u,v on 18 variables and a 9-bit
output coefficient mask w. The search preserves
`sum (u wedge v) tensor w` exactly over F₂. It uses:

- Common-factor flips `(a,b,w),(a,c,z) -> (a,b+c,w),(a,c,z+w)`.
- Equal-output flips `(a,b,w),(c,d,w) -> (a,b+c,w),(c,d+a,w)`.
- Rank bumps by splitting an operand or an output mask.
- Removal of zero terms, merging equal planes, and merging common-factor
  products with equal output masks.

Changing bases inside an operand plane can change a Boolean product's linear
part. The saved output correction is the XOR of `(u & v)` for all terms
contributing to that output. Thus the search handles Boolean idempotence
without silently dropping linear terms.

| Seed | Restarts | Maximum terms | Attempted moves | Best |
|---:|---:|---:|---:|---:|
| 101 | 100 | 23 | 20,000,000 | 21 |
| 202 | 100 | 24 | 20,000,000 | 21 |
| 303 | 10,000 | 23 | 1,065,704,452 | 21 |
| 404 | 10,000 | 24 | 1,492,146,296 | 21 |
| 505 | 10,000 | 25 | 1,758,111,825 | 21 |

The full-target runs total 4,355,962,573 attempted moves, 52,816,638 actual
flips, 1,056,183 exact ANF checks, and about 170 seconds of measured search
time. Attempted moves include incompatible randomly selected term pairs;
these counts are not numbers of distinct circuits or exhaustive coverage.
Seeds 101 and 202 were pilot runs before the early-restart rule for frozen
walks was added. The current source reproduces the algorithms and parameters
of runs 303–505, which include that rule.

An additional run projected the outputs onto the six off-diagonal entries
and the two diagonal differences. With seed606, 2,000 restarts, term cap23,
and 147,726,866 attempted moves, its best remained21. This does not disprove a
16-gate projection circuit and supplies no new projection lower bound.

Every saved full/projection witness was independently checked on all262,144
inputs. The verifier also accepted an affine-equivalent operand-plane basis
change and rejected a deliberately damaged affine correction.

## Reproduction

From the repository root, with assertions enabled:

```sh
c++ -O3 -std=c++17 experiments/three_by_three_20_search.cpp -o /tmp/bs-three-20
/tmp/bs-three-20 certificates/three-by-three-20-seed.txt /tmp/run303.json 303 10000 200000 23 500
/tmp/bs-three-20 certificates/three-by-three-20-seed.txt /tmp/projection.json 606 2000 100000 23 500 projection
python3 experiments/three_by_three_20_verify.py /tmp/run303.json /tmp/projection.json
python3 experiments/three_by_three_20_local.py
c++ -O3 -std=c++17 experiments/three_by_three_20_local_search.cpp -o /tmp/bs-three-local
/tmp/bs-three-local certificates/three-by-three-20-seed.txt /tmp/local.json
python3 experiments/three_by_three_20_local_verify.py
```

The independent local verifier reads the committed-path receipt
`certificates/three-by-three-20-local-search.json`; compare a regenerated
`/tmp/local.json` with that file before replay. It needs NumPy; all other
Python scripts use only the standard library. No Lean formalization or
historical-priority claim is made for the local obstruction.
