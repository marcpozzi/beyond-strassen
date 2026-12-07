# A scalar circuit with one extra gate can hide many cubic signals

This is an obstruction to two proposed proof shortcuts, not a counterexample
to the desired two-output inequality or to quadratic-pair quadraticization.
The construction and its checks are independent of the earlier paper's proof.

## The construction

Let `t` be a positive even integer. Use `2t+2` independent Boolean inputs

```
a, b, c₁,…,cₜ, d₁,…,dₜ.
```

The following is an unrestricted circuit with `t+2` AND gates; all displayed
sums are XORs and cost nothing:

```
g₀ = ab
hᵢ = cᵢ(g₀+dᵢ)                 for i=1,…,t
h* = (c₁+⋯+cₜ)(g₀+d₁+⋯+dₜ)
Q  = h₁+⋯+hₜ+h*
f  = g₀+Q.
```

The cubic terms cancel exactly:

```
Q = Σ_{i≠j} cᵢdⱼ.
```

Thus `Q` is quadratic. Its cross matrix on the `c,d` variables is `I+J`,
where every entry of `J` is one. Over F₂, `J²=tJ=0` for even `t`, so
`(I+J)²=I`; the cross matrix is invertible. Consequently the alternating
polar ranks are

```
rank(B_g₀)=2,     rank(B_Q)=2t,     rank(B_f)=2t+2.
```

The scalar quadratic rank theorem therefore gives `MC(f)=t+1`. The displayed
circuit spends only one gate more than that optimum.

## The two relevant readout dimensions

These dimensions are taken modulo affine input functions. The gates above
have no affine terms, so this quotient does not change the calculation.

The higher-degree parts of the `hᵢ` are the `t` distinct cubic monomials
`abcᵢ`. They are linearly independent. The higher-degree part of `h*` is
their sum, and `g₀` has no higher-degree part. Thus the higher-degree image
of the gate span has dimension `t`.

For a gate combination to be quadratic, its coefficients on all `hᵢ` must
equal its coefficient on `h*`. Its coefficient on `g₀` is arbitrary. The
entire quadratic readout space is consequently exactly

```
{0, g₀, Q, g₀+Q},
```

which has dimension two. The entire gate span has dimension `t+2` because
`g₀` and `Q` are independent and the higher-degree image has dimension `t`.

For `t=8`, this gives a circuit on 18 inputs with:

| Quantity | Value |
|---|---:|
| AND gates | 10 |
| Scalar output polar rank | 18 |
| Exact scalar multiplicative complexity | 9 |
| Excess gates above the scalar optimum | 1 |
| Independent higher-degree gate combinations | 8 |
| Dimension of the quadratic readout space | 2 |
| Polar ranks in that quadratic readout space | 0, 2, 16, 18 |

In particular, neither of the following proposed shortcuts is valid:

* Bounding the dimension of higher-degree intermediate signals by the number
  of gates above the scalar optimum.
* Bounding half the polar rank of a scalar output by the dimension of the
  circuit's quadratic readout space.

The last AND can also cause a large jump in the maximum polar rank of that
quadratic space: immediately before `h*`, its only nonzero member is `ab`,
of rank two; afterwards it contains `f`, of rank `2t+2`.

This example does not bound the size of the smallest equivalent circuit,
and does not rule out a normal form obtained by rewriting the circuit. The
scalar output has its stated `t+1`-gate quadratic implementation.

## Why the desired pair inequality is not refuted

The quadratic plane here contains the low-rank form `ab`. It does not contain
two forms whose three nonzero combinations all have rank 18. For `t=8`, the
three scalar complexities in this plane are `1,8,9`, whose sum is `18`, below
twice the displayed circuit cost `20`.

The high-degree terms also have considerable structure: they all share the
factor `ab`. A successful invariant may be able to charge or remove this
structure. Merely counting independent cubic signals loses that information.

## Independent exact checks

Run:

```sh
python3 experiments/pair_inequality_structure_surplus.py
```

The checker covers `t=2,4,6,8` and uses two representations:

1. Squarefree ANF sets, with multiplication implemented by union of monomial
   supports and XOR cancellation. It enumerates every affine combination of
   the paid gate outputs and identifies all quadratic readouts.
2. Full Boolean truth tables, with actual gates evaluated by bitwise AND and
   XOR. A Boolean Moebius transform independently recovers every gate's ANF.
   Polar matrices are also reconstructed directly from evaluations at zero,
   unit vectors, and their pairwise sums.

For the 18-input case, the truth-table computation checks all 262,144 input
assignments. Both representations give rank 18, higher-degree dimension eight,
and quadratic readout dimension two. Assertions are required; the checker
refuses Python's `-O` mode.

These are exact computational checks and the preceding general argument is
the mathematical proof. The generic cancellation identity is additionally
proved in `lean/QuadraticScalarSurplusIdentity.lean`: for any list of Boolean
pairs `(cᵢ,dᵢ)` and any `a,b`, `circuit_identity` verifies the circuit's output
equals `ab + Σcᵢdᵢ + (Σcᵢ)(Σdᵢ)`. The three reported theorems use no axioms,
and the module passes an independent `leanchecker` replay. The polar-rank,
gate-count, and readout-dimension statements are not formalized in that module.
