# Structural screens toward 18 AND gates

5 December 2026. These experiments address the trace-annihilator projection of
3×3 multiplication. They do **not** prove a new unrestricted lower bound of 18.

## First-gate input-hyperplane screen

`three_by_three_18_restrict.cpp` specializes the eight outputs to a chosen input
hyperplane in the 18 original bits. It builds all 256 alternating polar forms
by literal evaluations of matrix multiplication, then runs the existing
last-gate/private-direction recurrence through all 417,199 output subspaces.
The constant and linear terms introduced by Boolean substitution are free and
therefore do not affect this computation. The eight outputs remain independent
modulo affine functions: every original nonzero combination has polar rank at
least six, and restriction to an input hyperplane loses at most two ranks.

`three_by_three_18_first_gate.py` enumerates the 35 orbits of the 262,143 nonzero
input normals under the trace-preserving GL₃×GL₃ action and factor-swapping
transpose. Writing normals as (X,Y), the action is

    (X,Y) -> (P X Q⁻¹, Q Y P⁻¹).

This is dual to invertible input changes whose output change is conjugation,
so the trace-annihilator output space is preserved. Explicit generators are a
3-cycle and a transvection in each GL₃, plus (X,Y)->(Yᵀ,Xᵀ).

**Observed outcome:** every representative gives recurrence value **15**.
All 262,143 normals are covered; run time was about 24.6 seconds on this host.
These are exploratory exhaustive computations, not independently replayed
proof certificates. The outcome is a limitation of this recurrence, not an
upper bound of 15 for any projection.

For a first AND u·v, that gate becomes affine on each of u=0, v=0, u+v=0.
A restricted lower bound 16 on any one of these hyperplanes would exclude a
16-gate original circuit. This test eliminates no first-gate operand plane:
all normal bounds are 15. The plane {A₀₀,A₀₁,A₀₀+A₀₁} is a simple surviving
example. Translating an input hyperplane changes a quadratic target only by
affine terms after reparameterization, so checking the other affine coset
cannot improve this polar-based bound.

A stronger future approach would retain the nonlinear zero-set promise
u·v=0 (the union of two hyperplanes), or analyze equality conditions across
multiple restricted circuits. The present DP treats each hyperplane separately
and loses this compatibility information.

Reproduce:

```sh
c++ -std=c++17 -O3 experiments/three_by_three_18_restrict.cpp -o /private/tmp/bs-three18-restrict
python3 experiments/three_by_three_18_first_gate.py
```

Output: `certificates/three-by-three-18-first-gate.json`.

## A completed restricted-model result: full-oracle matrix-vector cost

**Claim:** computing A·x for an arbitrary 3×3 binary A and three-bit x requires
exactly **six depth-one AND gates**, even when every Boolean function of A is
available for free. No arbitrary-depth or column-additivity claim is made.

Each depth-one gate has operands a(A)+u·x and b(A)+v·x, with fixed u,v∈F₂³.
Let w∈F₂³ be the gate's fixed output-readout vector. Its quadratic-in-x part
is w⊗(u∧v), independent of A. Its A-dependent linear-in-x coefficient vectors
lie in w⊗span(u,v). Constant-in-A coefficients from Boolean squares and free
linear readouts only translate this coefficient space; they do not enlarge
its dimension.

If u,v are independent, identify their wedge with the nonzero normal t to
their plane. There are 7 choices each of w,t, hence 49 possible nonzero
quadratic terms. Since A·x has no quadratic-in-x part, all those terms must
XOR to zero. If u,v are dependent, the quadratic term vanishes and the gate
adds at most one adjustable coefficient direction.

The generic matrix A ranges over all 512 coefficient matrices, whose affine
span has dimension nine. Therefore, in a hypothetical five-gate circuit with
q nonzero quadratic terms, the span of the associated w⊗plane(t) spaces must
have dimension at least 9−(5−q).

C++ and a separate Python implementation exhaust all multisets of the 49
terms, allowing repetition. Results:

| q | Multisets examined | Quadratic cancellations | Maximum coefficient-span rank | Rank plus 5−q |
|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 0 | 5 |
| 1 | 49 | 0 | — | — |
| 2 | 1,225 | 49 | 2 | 5 |
| 3 | 20,825 | 98 | 4 | 6 |
| 4 | 270,725 | 1,764 | 6 | 7 |
| 5 | 2,869,685 | 8,183 | 7 | 7 |

Every possible five-gate case falls short of nine coefficient directions.
Fewer than five gates can be padded with unused gates, so they are excluded
as well. The established symmetric-pair six-gate column construction supplies
the matching upper bound with an A-only oracle. As a positive control, its
six (w,t) pairs are

    (3,4), (5,2), (6,1), (1,6), (2,5), (4,3).

Their quadratic tensors cancel and their adjustable coefficient spaces span
all nine dimensions; the Python checker checks these facts.

This finite result is independently checked but **not Lean-formalized**.
It does not rule out a five-gate circuit with nonlinear intermediate reuse,
and six gates per isolated column cannot simply be summed to infer 18 for
three jointly computed columns.

Reproduce:

```sh
c++ -std=c++17 -O3 experiments/three_by_three_18_oracle_depth1.cpp -o /private/tmp/bs-three18-oracle-depth1
/private/tmp/bs-three18-oracle-depth1
python3 experiments/three_by_three_18_oracle_check.py
```

Outputs: `certificates/three-by-three-18-oracle-depth1.txt` and
`certificates/three-by-three-18-oracle-depth1-independent.json`.
