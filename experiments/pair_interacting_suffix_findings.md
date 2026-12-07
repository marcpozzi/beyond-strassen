# Four interacting gates after the fixed eight-product prefix

No exclusion of four interacting suffix gates was obtained. In particular, this work does not prove a 13-gate lower bound for the promise or an 18-gate matrix lower bound.

## Stronger unrestricted search: UNKNOWN after 300 seconds

`experiments/pair_interacting_suffix_search.py` retains the existing optimal eight-product prefix on the all-three-rank-drop-flags promise. Each additional gate may read arbitrary affine combinations of all eighteen original inputs, all eight prefix products, and all earlier suffix gates. The final target readout is free and affine. Candidate errors away from the promise are unrestricted.

The new encoding uses exact Boolean circuit symmetries:

- Operand constants can be removed by adding an already-available affine expression to the new gate wire and rewiring later free XORs.
- Among the six bases of a two-dimensional operand-coefficient plane, use the two numerically smallest nonzero vectors. The identity `a(a+b)=ab+a` makes the corresponding wire correction free. Dependent operands can be replaced by a zero gate.
- The last gate can be required in the readout: if it was unused, replace it by zero and include that zero.

These transformations permit nonlinear previous gates and make no quadraticization assumption.

The fixed five-gate suffix positive control passes all 196608 promised inputs. The four-gate instance has 348 sampled promise points, 35337 SAT variables, and 133714 clauses. CaDiCaL reached its 300-second limit with status **UNKNOWN**. It did not return UNSAT or a verified candidate. Even UNSAT would exclude only this fixed prefix, since no normal-form theorem places an arbitrary 12-gate circuit into it.

Receipts: `certificates/pair-interacting-suffix-normalized.json` and `certificates/pair-interacting-suffix-normalized-positive.json`. The pinned earlier scripts and receipts were not modified.

## A local theorem for a quadratic first extra gate

After an invertible linear coordinate change, the eight fixed products are

`q_i = x_i y_i`, for i from 1 through 8,

and the remaining two coordinates are the promise operands u,v, with `uv=0`. The script checks independence of all eighteen coordinate forms. Let S be the free linear span of constants, raw inputs, and these eight products.

**Claim.** If `a,b` belong to S and their product `ab` is quadratic on the promise, then `ab`, modulo S, equals one product of raw affine input functions.

Here quadratic means that the promised function has an extension of degree at most two in these input coordinates. The claim concerns one gate only.

Write `a=A+sum c_i q_i` and `b=B+sum d_i q_i`, after removing constants. For distinct i,j, the coefficient of the quartic monomial `x_i y_i x_j y_j` is

`c_i d_j + c_j d_i`.

These monomials remain distinct and nonzero modulo `uv`. Quadraticity makes every such coefficient zero. Consequently the two binary vectors c,d are dependent: one is zero, or they are equal. In the equal case, replace `(a,b)` by `(a+b,b)` and compensate by the free signal b. One operand is now raw-linear.

Thus the only remaining oracle term has the form `A * sum c_i q_i`, with A raw-linear. For each selected i, every raw coordinate outside the i-th pair gives a distinct cubic monomial. Quadraticity forces all those coefficients to vanish. If at least two different q_i are selected, A must be zero. If exactly one q_i is selected, A is supported on its two coordinates, and

`(alpha*x_i + beta*y_i) q_i = (alpha+beta) q_i`,

which is already free. This proves the claim.

Therefore a first suffix gate whose output is quadratic can be replaced by a raw-affine-input product without changing the available signal span. This does not eliminate a nonquadratic first gate whose higher-degree terms cancel later.

`lean/pair_interacting_suffix_normalization.lean` proves the algebraic core: removal of constants, operand-plane rebasing, dependence of Boolean coefficient vectors from the vanishing quartic cross coefficients, diagonal oracle absorption, summing absorbed oracle terms, and the shared-oracle normal form. All six theorems compile and replay with exactly `propext` and `Quot.sound`. **Extraction of the coefficient conditions from quadraticity is not formalized**, so the complete one-gate claim above is not yet a single Lean theorem.

As independent finite checks, the algebra audit enumerates every operand plane with two and three disjoint product oracles on the corresponding promises. It checks 10795 and 698027 operand planes, respectively. Every quadratic product belongs, modulo the free oracle space, to the set of raw-affine products. There are no violations. This finite audit does not replace the general argument or establish a four-gate result.

## Why flattening the prefix cannot prove five further gates

The sixteen factors of the fixed eight products are independent. On any affine flat where all eight products become affine, each factor pair must satisfy one of its three nonzero linear relations. These eight relations are independent. Hence every such flat is contained in one of the 3^8=6561 maximal flats of dimension ten.

The exact polar-rank distribution of the remaining scalar target on those flats is:

| Rank | Number of flats |
|---|---:|
| 2 | 4 |
| 4 | 168 |
| 6 | 1839 |
| 8 | 4550 |

There is also a structural explanation. In the coordinates consisting of the sixteen prefix factors followed by u,v, the target polar form is nondegenerate on the final two-dimensional block. Its Schur complement on the factor coordinates separates the eight factor pairs into groups of five and three, with no cross terms between the groups. On a flat choosing one direction from each factor pair, these become alternating forms of dimensions five and three, of rank at most four and two. Restoring the nondegenerate final block adds two, giving rank at most eight.

Thus any restriction that makes the entire prefix affine and then applies the ordinary scalar quadratic-rank lower bound can yield at most four further gates. Adding the promise restriction cannot increase that rank. This is a proof-method obstruction, not a four-gate construction.

The exact matrices, group partition, and enumeration are recorded in `certificates/pair-interacting-suffix-algebra.json`, reproduced by `experiments/pair_interacting_suffix_algebra.py`.
