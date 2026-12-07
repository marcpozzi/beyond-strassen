# Restriction and pencil checks for the five-output target

The target is the span of output masks `[12,53,66,151,259]` in 3×3 Boolean
matrix multiplication. These files do not alter the existing lower-bound
proofs.

## A nonsingular two-output pencil

The space contains the following three masks:

- `123 = 12 XOR 53 XOR 66`;
- `174 = 12 XOR 53 XOR 151`;
- `213 = 123 XOR 174 = 66 XOR 151`.

Their 3×3 coefficient matrices, written as three row masks, are `(3,7,1)`,
`(6,5,2)`, and `(5,2,3)`. All have rank three. Literal evaluations of the
quadratic forms on the 18 input unit vectors and their pairwise sums confirm
that all three alternating polar matrices have rank 18.

Thus each nonzero combination of the two outputs needs at least nine product
terms in a depth-one circuit. Each active gate appears in exactly two of the
three combinations. Counting appearances gives `2k >= 9+9+9 = 27`, hence
`k >= 14` for depth-one circuits computing this pair.

To obtain the same lower bound for unrestricted circuits, one additionally
needs the classical theorem that two quadratic Boolean outputs admit an
AND-optimal quadratic/depth-one circuit. This source theorem is being checked
separately; the finite checker does not assume or formalize it. The ordinary
private-direction recurrence alone gives only ten for this pair: each
nonzero scalar has zero polar radical, leaving no private-direction gain.

There is a stronger checked subspace: `D = span(123,174,271)` is contained in
H5 and every one of its seven nonzero masks has coefficient rank three. Its
seven two-dimensional hyperplanes are all nonsingular pencils. Once the
classical two-output theorem is applied, each of these hyperplanes has
unrestricted lower bound 14. The ordinary last-gate projection then gives
**D >=15**, hence **H5 >=15** by output decoding. This uses no additivity
assumption. The same argument applies to any larger output space containing D.
The source theorem remains the only external step in this deduction.

`five_output_elimination_pair_check.py` independently computes membership,
coefficient ranks, literal polar matrices, and the appearance bound. Its JSON
receipt includes all full-rank pencils in H5 and a hash of the checker source.

## Completed input-hyperplane screen

For a first AND with independent affine operand normals u,v, the gate becomes
affine on a suitable coset of each of the three hyperplanes with normals
u,v,u+v. If any restriction had lower bound 13, this would exclude a 13-gate
circuit for H5. Affine translations change quadratic targets only by free
linear and constant terms, so the polar recurrence treats both cosets equally.

The inner GL3 action preserves every output of A B. On input normals (C,D),
it acts by `(C,D) -> (C S^-1,S D)`. Its 2,109 nonzero-normal orbits cover all
262,143 input hyperplanes. The existing private-direction/last-gate recurrence
was applied to all 374 subspaces of the restricted five-dimensional output
space for each representative.

Observed bounds:

| Restricted recurrence bound | Input normals |
|---|---:|
| 13 | 98 |
| 12 | 262,045 |

The operand plane `[17,11,26]` survives: all three normals give bound 12.
Therefore this restriction screen does not prove H5 >=14. It is negative
search evidence, not an upper bound for any target and not a proof that a
13-gate circuit exists. The exhaustive recurrence/orbit computation is not
independently kernel-certified.

Reproduce:

```sh
c++ -std=c++17 -O3 experiments/five_output_elimination_restrict.cpp -o /private/tmp/five-output-restrict
python3 experiments/five_output_elimination_hyperplanes.py
python3 experiments/five_output_elimination_pair_check.py
```

Receipts are `certificates/five-output-elimination-hyperplanes.json` and
`certificates/five-output-elimination-pair.json`.
