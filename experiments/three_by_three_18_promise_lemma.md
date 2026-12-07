# A quadratic lower bound on the union of two hyperplanes

5 December 2026. This is a mathematical derivation with an independent finite
check. It is **not yet Lean-formalized**, and it does **not** establish the
18-AND lower bound for 3×3 matrix multiplication.

## Exact scalar theorem

Let V = F₂ⁿ. Let s,t be independent linear functionals on V, and put

    Ω = {x ∈ V : s(x)t(x)=0} = ker(s) ∪ ker(t).

Let q:V→F₂ be a Boolean polynomial of degree at most two. Write B_q for
its alternating polar form, B_q(x,y)=q(x+y)+q(x)+q(y)+q(0). Define MC_Ω(q)
to be the minimum number of two-input AND gates in a finite circuit that
agrees with q on Ω. XOR, both constants, and unrestricted reuse of earlier
AND outputs are free. The circuit can behave arbitrarily outside Ω.

Then

    MC_Ω(q) = ½ min(rank(B_q), rank(B_q + s⊗t + t⊗s)).

In words, the exact cost is that of the cheaper of the two quadratic
completions q and q+st. This theorem permits nonlinear intermediate reuse;
it is not a depth-one or bilinear statement.

The same assertion applies to independent affine operands s,t after
translating an intersection point of s=0 and t=0 to the origin. Translation
changes a quadratic polynomial only by affine terms and preserves polar rank.

### 1. Affine restriction preserving a chosen direction

For any k-AND circuit on V and any nonzero linear functional r on V, there
is a linear subspace L⊆V with codim(L)≤k such that:

* every wire of the circuit restricts to an affine function on L;
* r restricted to L is nonzero.

Proof. Process the paid gates in their circuit order, starting with L=V.
The input coordinates and constants are affine. Suppose all earlier wires
are affine on the current L. Write the next operands as a+α and b+β, with
a,b linear on L and α,β∈F₂.

If a,b are linearly dependent, their product is already affine on L: one
linear part is zero, or they are equal and a²=a. No restriction is needed.

If a,b are independent, at most one of them equals r restricted to L.
Choose c among a,b that differs from r restricted to L, and replace L by
L∩ker(c). This increases codimension by one. The chosen operand becomes a
constant, so the gate output becomes affine. Also r stays nonzero: a
linear functional vanishes on ker(c) exactly when it is in span(c), and
over F₂ a nonzero functional in span(c) must equal c. Earlier affine wires
remain affine under restriction. Thus the invariant holds after each gate,
with at most one codimension spent per AND. Free output decoders are affine
too. This proves the claim.

The argument does not assume the selected operand has constant term zero:
killing its linear part is enough to make the gate free. It also never
assumes later AND operands are affine functions of the original inputs
before the earlier restrictions have been performed.

### 2. Quadratic gluing on the union

Apply the preceding lemma to a k-AND circuit agreeing with q on Ω, using
r=s+t. Let a be its affine output on L. Then q+a vanishes on Ω∩L.
Since r|L≠0, the restrictions s|L and t|L cannot be equal.

If either restriction is zero, Ω∩L=L, so q itself is affine on L.

Otherwise s|L,t|L are independent. Choose linear coordinates S=s|L,
T=t|L and remaining coordinates z on L. The unique squarefree ANF of a
degree-at-most-two polynomial vanishing when S=0 contains only terms
divisible by S. Vanishing also when T=0 forces every term to be divisible
by ST. Degree at most two therefore forces

    (q+a)|L = ε (st)|L,    ε∈F₂.

In either case, one of q and q+st is affine on L. The only potentially bad
case, s|L=t|L≠0, was excluded by preserving r=s+t. Considering the two
hyperplanes independently does not provide this exclusion.

### 3. Convert affine restriction into rank

If a quadratic f is affine on a subspace L of codimension d, its polar
form vanishes on L×L. A basis extending a basis of L writes its polar
matrix as

    [ 0  A ]
    [ Aᵀ D ].

Its rank is at most 2d: the columns belonging to L have support in the last
d rows, and there are only d other columns. Applying this to q or q+st
gives

    min(rank(B_q), rank(B_{q+st})) ≤ 2 codim(L) ≤ 2k.

This proves the lower bound even when the circuit's values off Ω are
higher-degree functions.

For the upper bound, any alternating polar form of rank 2h has a
symplectic basis. In the corresponding linear coordinates, its quadratic
function is the sum of h products of pairs of linear forms, plus an affine
function. Thus a quadratic of polar rank 2h costs at most h ANDs. Choose
the cheaper completion q or q+st; they agree on Ω. This proves equality.

## A vector-valued necessary condition

For quadratic targets q₁,…,q_m, the same proof supplies one common L with
codimension at most k, and bits ε₁,…,ε_m, such that every
q_i+ε_i st is affine on L. Consequently their completed polar forms all
vanish on L×L. The completion choice extends linearly to all output
combinations.

This is a necessary condition for an unrestricted k-AND promise circuit.
It is not asserted sufficient for vector-valued computation. In particular,
individual scalar costs cannot be added to obtain a multi-output bound.

## Application to a hypothetical first gate

A first gate has affine operands. If their linear parts are dependent, the
gate is already affine and can be removed. For independent operands u,v,
restrict the circuit to Ω={uv=0}. The first gate is now zero, so one common
suffix circuit computes all promised targets using one fewer AND.

This is stronger information than two independently chosen suffix circuits
on u=0 and v=0: their gate coefficients, nonlinear wires and output decoders
must agree as one circuit on the union.

In coordinates (s,t,z), every function on Ω has a unique representation

    f = a(z) + s b(z) + t c(z).

For g=a′+s b′+t c′, multiplication on Ω is exactly

    fg = aa′
       + s(ab′ + a′b + bb′)
       + t(ac′ + a′c + cc′).

This identity allows arbitrary-degree a,b,c and gives an exact coupled
representation for future circuit search. It must not be truncated to
quadratic intermediate wires.

## A concrete trace-projection consequence

For 3×3 multiplication, use the convention

    q_M(A,B) = Σᵢⱼₖ Mᵢⱼ Aᵢₖ Bₖⱼ.

Its polar rank is 6 rank(M). A full-rank M therefore has polar rank 18.
All trace-zero masks belong to the eight-dimensional trace-annihilator
output space. Three explicit full-rank, trace-zero masks are

    M₁ = 85, M₂ = 179, M₃ = 489,

where bit 3i+j denotes Mᵢⱼ. Their inverse masks are respectively

    340, 421, 241,

and the three inverses XOR to zero. Direct multiplication verifies all six
inverse identities. The corresponding inverse 18×18 polar matrices also
sum to zero: up to one fixed permutation, the polar of q_M has off-diagonal
blocks given by M, repeated across the three inner indices, and taking the
inverse replaces those blocks by the corresponding inverse/transposed
blocks.

For any independent operand normals s,t, let
β_i = sᵀ B_{q_Mi}^{−1} t. Their XOR is zero, so at least one β_i is zero.
For a nondegenerate alternating matrix P, the update
P+s⊗t+t⊗s is nonsingular when sᵀP⁻¹t=0. Indeed, if the updated matrix kills
x, then x=P⁻¹s(tᵀx)+P⁻¹t(sᵀx); applying sᵀ and tᵀ shows both coefficients
are zero when the cross-pairing is zero, since the inverse form is also
alternating. Hence x=0.

For that i, both quadratic completions have rank 18. The scalar theorem
therefore implies: **for every first-gate zero-set promise, at least one of
these three fixed trace-projection scalar outputs still needs nine ANDs**.

This concrete consequence is much weaker than the needed multi-output
promise lower bound 16. It does not establish trace-projection complexity
17 or full multiplication complexity 18.

## Independent exhaustive check

Two implementations exhaust all scalar circuits of at most two ANDs on
six Boolean inputs with x₀x₁=0, modulo affine readouts:

* `three_by_three_18_promise_rank.cpp` uses exact 48-point truth tables.
* `three_by_three_18_promise_check.py` uses squarefree Boolean ANFs in the
  quotient by x₀x₁, with a separate rank implementation.

Constants can be removed from gate operands modulo the existing affine
signal space: (a+α)(b+β)=ab+αb+βa+αβ. Likewise a previously computed gate may
be replaced by its representative modulo affine input functions. Therefore
this enumeration includes all affine constants and nonlinear reuse of the
first AND by the second. Output readouts use the second AND with coefficient
one and either coefficient on the first; cases with fewer gates are included
by padding or coincident operands.

For each nonzero first-gate class, the second operands range over all
2-dimensional planes in the span of the six inputs and that first gate.
The three basis choices of a plane give products differing only by an
available affine signal, so one canonical basis per plane suffices. A
nonzero first-gate class is independent of the six inputs on the promise.
Dependent second operands add no power and are represented by circuits
with fewer gates, whose outputs also occur in the enumeration.

Both implementations report exactly:

| Quantity | Count |
|---|---:|
| Promise points | 48 |
| Nonzero first-gate classes modulo affine functions | 605 |
| Second-operand planes considered | 1,613,535 |
| Quadratic output cases, with repetitions | 915,390 |
| Such cases using the earlier AND in an operand | 127,680 |
| Quadratic promise classes | 16,384 |
| Classes whose cheaper completion has rank 6 | 3,360 |
| Reachable classes, all with cheaper-completion rank ≤4 | 13,024 |
| Counterexamples to the theorem | 0 |

This is a validation of the implementation and of the small special case;
the general theorem above rests on its proof, not this enumeration.

Reproduce from the repository root:

```sh
c++ -O3 -std=c++17 experiments/three_by_three_18_promise_rank.cpp -o /private/tmp/bs-three18-promise-rank
/private/tmp/bs-three18-promise-rank
python3 experiments/three_by_three_18_promise_check.py --n 6 --out experiments/three_by_three_18_promise_receipt.json
```

The next unsolved step is to combine the common completed quadratic space
with a multi-output invariant strong enough to rule out fifteen ANDs on
every first-gate promise. The existing separate-hyperplane DP cannot supply
that coupling on its own.
