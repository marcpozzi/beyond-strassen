# Nine first-product promises: exact depth-one classification

This investigation does **not** establish the requested unrestricted 13-gate lower bound. It supplies a correct nine-orbit reduction, exact depth-one costs for all nine cases, and a bounded attempt to falsify the unrestricted claim.

## The affine rebasing correction

The promise is the complement of the affine codimension-two flat where both first-gate operands equal one. Merely replacing `(u,v)` by another homogeneous basis of their normal plane can change that flat.

For `M` in `GL2(F2)`, instead use `t' = M(t+(1,1))+(1,1)`, where `t=(u,v)`. This affine permutation fixes `(1,1)` and permutes the other three points. Consequently `u'v'=uv` as a Boolean function. Explicitly the third operand is `w=u+v+1`; every ordered pair of distinct members of `{u,v,w}` has product `uv`.

`lean/pair_promise13_restriction_rebase.lean` proves the five nonidentity presentations, and its combined theorem has only `propext` and `Quot.sound` as axioms. The module compiles and replays. Translation of the original input variables can move the excluded affine flat to any other coset with the same normal plane; quadratic target functions change only by free affine terms under translation.

## Why there are exactly nine orbits

The pair's nonsingular polar pencil identifies its binary input space with a six-dimensional symplectic space over `E=F8`. The two output polars are trace functionals of the same E-valued symplectic form `omega`. Its symplectic group preserves both target quadratics up to free affine terms.

Identify input normals with vectors by the nondegenerate trace pairing. A two-dimensional binary normal plane has one of these types:

1. Its two generators lie on one E-line. This is one orbit: the seven nonzero scalars in E act transitively on the seven binary planes inside E. A nonidentity scalar cannot stabilize a binary plane of dimension two, because its minimal polynomial has degree three.
2. Its generators `a,b` are E-independent. The scalar `h=omega(a,b)` is invariant under a binary change of basis because every invertible binary two-by-two matrix has determinant one. There is one orbit for each of the eight possible h. For h nonzero, extend `(a,b/h)` to a symplectic basis. For h zero, extend the independent isotropic pair to a symplectic basis. These extensions prove transitivity within each class.

Affine rebasing and translations, as above, make this a classification of the actual zero-set promises, not merely of homogeneous spans.

Convenient representatives in the original matrix input coordinates are:

- E-dependent: `u=A00`, `v=A10`;
- E-independent with h zero: `u=A00`, `v=A01`;
- the seven nonzero-h cases: `u=A00`, with v any nonzero binary combination of `B00,B01,B02`.

For a separate count check, the normal-plane orbit sizes are respectively 262143, 1431300780, and 1431650304 for each of the seven nonzero-h cases. Their sum is the total number `(2^18-1)(2^18-2)/6` of binary two-dimensional normal planes. These counts concern normal planes; there are four affine excluded-flat cosets for each plane, related by translations.

The algebraic orbit classification is not yet formalized in Lean. `experiments/pair_promise13_restriction_orbits.py` verifies the concrete dual E-line, checks all six affine rebasings, verifies the counts, and constructs the upper witnesses described next.

## Exact depth-one costs

Let `d0,d1,d2` record whether adding `uv` lowers the half-rank of the corresponding scalar pencil member from nine to eight. These three bits are independent binary trace functionals of h. For h zero all three are zero. For h nonzero the seven nonzero bit patterns occur exactly once.

The only quadratic extensions of each promised output differ by a constant multiple of `uv`. The four *coherent* pair completions have polar half-rank sums

`27 - epsilon*d0 - eta*d1 - (epsilon+eta)*d2`.

A shared depth-one product contributes to exactly two of the three scalar readouts, so the sum of scalar lower bounds is at most twice the number of gates.

- On the two h-zero orbits, the minimum half-rank sum is 27. The depth-one cost is exactly 14: the lower bound is 14, and restricting the existing full 14-gate circuit supplies the upper bound.
- On each of the seven nonzero-h orbits, the depth-one cost is exactly 13. The minimum half-rank sum is 26 when the flag pattern has weight one, and 25 when it has weight two or three. The script constructs a 13-product upper witness for every class.

For the four patterns of weight at least two, the upper witness comes from deleting a vanishing product in the full 14-gate circuit. For the three weight-one patterns, the script finds a coherent completed bilinear pair with ranks 8,9,9 and writes it as `P=U+W`, `Q=V+W` with ranks 4,5,4. Factoring U,V,W gives thirteen affine products.

Every 13-gate representative is verified directly against the original matrix targets on all 196608 points of its promise. The literal ranks of all four coherent completions are also checked. The results and concrete gates are in `certificates/pair-promise13-restriction-orbits.json`.

## Unrestricted falsification attempt

`experiments/pair_promise13_restriction_suffix.py` fixes eight optimal quadratic products computing the first promised scalar output in the all-three-flags case, and allows four additional ANDs with arbitrary affine feedback from all original inputs, all eight prefix products, and all previous suffix gates. The second target has a free affine readout.

A fixed five-gate suffix provides a positive control and passes all 196608 promised inputs. The four-gate search first fits 220 sampled inputs, but its candidate fails on 97968 actual promise inputs. After adding 128 widely distributed counterexamples, the 348-row synthesis instance reaches its 25-second solver limit. Its final status is **UNKNOWN**, not UNSAT. No 12-gate promised circuit was found, and no unrestricted lower bound follows from this bounded search. Even an UNSAT result here would exclude only this particular fixed eight-gate prefix.

## A modest unrestricted observation

For the two h-zero orbits, representatives have both normals on the A side. Thus all nine B variables remain private. The coefficient image of any scalar pencil member, as A ranges over the union of its two operand hyperplanes, affinely spans the full nine-dimensional coefficient space.

The usual private-variable elimination argument can use full affine span in place of surjectivity: invertible linear coefficient changes and surjective linear projections preserve full affine span; after all private-dependent gates are removed, a surviving private coefficient vector would have to be constant. This gives an unrestricted scalar lower bound nine for these two promises, and the ordinary last-output cut gives a pair lower bound ten.

These statements are now formalized in `lean/PrivateVariablesAffineSpan.lean` and `lean/PairPromisePublicLower10.lean`. The latter's `pair_promise_lower10` uses the actual unrestricted `Program` and `ZeroProduct` interfaces for both representatives. Both modules compile and pass independent kernel replay. This proves ten, not the requested thirteen; the orbit transport and the full unrestricted promise-13 theorem remain unformalized or unproved, respectively.
