# Full-oracle matrix-vector complexity with sequential feedback

5 December 2026. This strengthens the earlier depth-one oracle result. Two
independent exhaustive implementations show that arbitrary-depth 2×3
matrix-vector multiplication has full-oracle AND complexity **exactly five**.
A final-gate projection then gives complexity **exactly six** for 3×3
matrix-vector multiplication. This is a finite computational proof with an
explicit completeness argument; it is **not Lean-formalized**. It does not
establish column additivity or an 18-gate lower bound for matrix multiplication.

## Precise model

The data input is `x ∈ F₂³`. Every Boolean function of the matrix `A` is free.
Each AND operand is an XOR of a fixed subset of `x`, a fixed subset of earlier
AND results, and an arbitrary function of `A`. Output XOR coefficients are
also fixed; arbitrary A-only output offsets are free. The coefficients of `x`
and prior gates may not themselves depend on A without paying for gates.

For a fixed circuit skeleton, the arbitrary A-only operand offsets may choose
independently among all Boolean program settings at each A. Consequently,
computing every 2×3 matrix A is equivalent to the skeleton's reachable outputs
containing all 64 ordered pairs of linear functions of x. A fixed free linear
output readout only translates this set, so it can be omitted when asking
whether the set contains all 64 matrices.

## Complete finite normal form

1. Replace each gate `g_i(A,x)` by `g_i(A,x) + g_i(A,0)`. The subtracted term is
   free in the oracle, and can be absorbed in every later operand offset.
   Thus all tracked signals vanish at x=0.
2. Write a gate's two operands as `u+a` and `v+b`, where u,v are fixed linear
   combinations of x and earlier normalized gates, while a,b depend only on A.
   Removing its value at x=0 gives `uv + b u + a v`.
3. If the formal coefficient vectors of u,v span a line, the gate has exactly
   the two permitted choices `{0,u}`. If they span a plane, its choices are
   `{uv, uv+u, uv+v, uv+u+v}`. All bases of the same plane give the same set:
   replacing v by u+v changes the product by u²=u. Actual functional
   dependencies at particular program settings are allowed and retained.
   A gate with two zero coefficient vectors is A-only and can be removed.
   Zero values at particular program settings remain covered by the line
   choice 0; identity-copy padding is covered by its other choice u.
4. A fixed invertible change of the three x coordinates puts the first gate's
   line at `span(x₀)` or plane at `span(x₀,x₁)`. This does not change the
   universality question, since right multiplication permutes the set of all
   coefficient matrices. These are the two first-gate cases.
5. At later gates the coefficient space has dimensions 4,5,6. Its lines and
   planes number respectively 50,186,714. A plane is enumerated once by taking
   the two smallest nonzero vectors in its three-element set.

The gate choices above permit arbitrary A-only program bits at every gate,
including nonlinear functions of A. No restriction on intermediate degree in
x or on feedback is imposed. Distinct program settings that give the same
ordered prefix truth tables are merged, since all future choices depend only
on those tables and fresh unrestricted program bits.

## Output normalization and exhaustive pruning

Assume a universal circuit with at most four gates exists. Its two output
readout rows must have rank two; otherwise their nontrivial fixed linear
combination would be independent of A. A minimal circuit uses its last gate.
If fewer than four gates suffice, append identity-copy gates, so a four-gate
circuit using its last gate also exists.

An invertible output transformation puts the last gate's coefficients at
`(0,1)`. Such a transformation again permutes all 64 coefficient matrices.
The first output therefore reads a nonzero subset `s` of the first three
gates, and the second reads `g₄ + t`, with t a subset of the first three.
Adding the first output to the second lets t be chosen from one representative
of each coset modulo span(s), leaving four choices. The implementation sets
t's highest nonzero coordinate of s to zero.

For every three-gate prefix and every nonzero s, enumerate all distinct
normalized prefix truth-table triples. Keep only states for which the first
readout is linear in x. A universal circuit must reach all eight linear
functions. Moreover, for each of these first-row functions, it needs at least
two distinct prefix states: a fixed state and final gate offer at most four
second-row functions, whereas eight are required. This is only a necessary
condition, used to discard impossible prefixes.

For each remaining prefix/readout, all 714 final-gate line/plane choices and
all four second-readout cosets are evaluated literally. Record every pair of
linear output truth tables reached. Universality requires all 64 pairs.

## Results and independent check

| Exhaustive stage | Count |
|---|---:|
| Normalized three-gate prefixes | 18,600 |
| Prefix/readouts reaching all eight first rows | 42 |
| Valid prefix-state counts among those | 24 with 8; 12 with 32; 6 with 64 |
| Prefix/readouts surviving the two-state condition | 18 |
| Final gate/readout candidates evaluated | 51,408 |
| Candidates reaching all 64 matrices | **0** |
| Largest coverage among final candidates | **32** |

All 18 surviving prefixes are in fact depth one, and their first readout is
the XOR of all three gates. Their explicit coefficient masks are included in
the independent JSON receipt. The search did not assume this property.

The C++ implementation represents all eight x values in a byte. The separate
Python implementation represents the seven nonzero x values, generates planes
by sets of nonzero vectors, and accumulates output pairs as Python sets.
Their stage counts and entire final-coverage histograms agree. The independent
JSON receipt records SHA-256 hashes of both executable sources; the Python
checker rejects optimized mode because its assertions are required. The C++ run
was about 0.1 seconds; Python about 6 seconds on this host.

Both implementations also check matching positive controls by literal
truth-table enumeration. For each pair (w,t), w specifies which outputs use
the gate and t is the normal to its input plane. The gate's two program bits
select its four normalized functions. The following five-gate list reaches
all 64 two-row matrices:

    (3,4), (1,2), (2,1), (1,6), (2,5).

The six-gate list reaches all 512 three-row matrices:

    (3,4), (5,2), (6,1), (1,6), (2,5), (4,3).

Therefore the unrestricted full-oracle 2×3 cost is exactly five.

## Consequence for 3×3 matrix-vector multiplication

Suppose five gates compute A x with three outputs. Choose a fixed rank-two
output projection annihilating the last gate's fixed output coefficient
vector (if it is zero, any rank-two projection works). The projected outputs
use only the first four gates. As A ranges over all 3×3 matrices, the projected
coefficient matrix ranges over all 2×3 matrices. More explicitly, choose a
fixed linear section taking each two-row matrix B to a three-row matrix A with
P A=B. Restricting every A-only oracle function to this section gives a valid
B-only oracle circuit for B x with four gates. This contradicts the completed
four-gate exclusion.

Together with the checked six-gate positive control, this proves the
unrestricted full-oracle 3×3 matrix-vector cost is exactly six. Arbitrary
nonlinear sequential feedback cannot lower it to five.

This does **not** allow multiplying six by three to infer an 18-gate lower
bound for three jointly computed columns. A circuit can share nonlinear
intermediates between columns; the necessary direct-sum theorem remains open
in this work.

## Reproduction

```sh
c++ -std=c++17 -O3 experiments/three_by_three_18_oracle_feedback.cpp -o /private/tmp/bs18-oracle-feedback
/private/tmp/bs18-oracle-feedback --complete
python3 experiments/three_by_three_18_oracle_feedback_check.py
```

Receipts:

- `certificates/three-by-three-18-oracle-feedback.txt`
- `certificates/three-by-three-18-oracle-feedback-independent.json`
