# The specific pair: exact depth-one cost and a restriction barrier

The target is `(q123,q174)` on the 18 matrix-entry bits. All three nonzero members of its binary pencil have polar rank 18. This note makes **no unrestricted pair lower-bound claim** beyond the already established bounds.

## Explicit constructions

The restriction `A00=0` has a 12-product bilinear circuit. Its concrete masks are in `certificates/pair-inequality-restriction-circuit12.json`. The independent verifier reconstructs the target directly from matrix multiplication and checks both outputs on all 131072 assignments. The three polar ranks are all 16.

`lean/PairRestrictionUpper12.lean` proves an unrestricted `Program 12` upper bound for the explicitly expanded restricted targets. It has been replayed by Lean's independent checker. This file uses its own 17-input model, rather than an imported identification with the full matrix model.

Restore the omitted bit by adding just two products:

- `A00 * (B00 + B01)` to the first output;
- `A00 * (B01 + B02)` to the second output.

This gives a full 14-product bilinear circuit. `certificates/pair-inequality-full-circuit14.json` contains its complete input and gate masks; `experiments/pair_inequality_restriction_full_upper_verify.py` independently checks both full matrix targets on all 262144 assignments and recovers ranks 18,18,18.

`lean/PairUpper14.lean` identifies the expanded targets with the existing `ThreeByThreeLower.q 123` and `q 174` definitions, proves both an unrestricted `Program 14` upper bound and a `DepthOne 14` witness, and combines the latter with the previously established depth-one lower bound. The theorem `depthOne_exact14` therefore certifies that the full pair's depth-one cost is exactly 14. This does not establish its unrestricted cost: the current unrestricted interval remains 10 through 14.

## Why a single input-hyperplane restriction cannot prove 14

This is an algebraic argument, not yet a Lean formalization. For the pair's two nonsingular alternating polar forms `B0,B1`, the self-adjoint operator `T=B0^{-1}B1` satisfies the irreducible polynomial `T^3+T+I=0`. It gives the 18-dimensional binary input space the structure of a 6-dimensional space over `E=F8`.

The trace pairing determines a nondegenerate alternating E-bilinear form `omega` by `Tr(c*omega(x,y))=B0(cx,y)`. Alternation for all three field basis elements follows from alternation of `B0,B1` and `B0(T^2*x,x)=B0(T*x,T*x)=0`. In an E-symplectic basis the target pair is, up to free binary-linear terms, `(Tr Q,Tr(alpha*Q))`, where `Q=sum_{i=1}^3 x_i*y_i`.

The group `Sp6(F8)` preserves both polar forms, hence changes each Boolean quadratic output only by a free linear term. The trace pairing identifies every nonzero binary input normal with a unique nonzero vector, and `Sp6(F8)` is transitive on these vectors. Thus every nonzero input hyperplane is equivalent to `A00=0` for the pair, modulo free linear changes and affine output terms. Translation handles the nonzero affine coset as well.

Consequently every input-hyperplane restriction has a 12-gate depth-one upper bound. Each scalar pencil member restricts to rank 16; three scalar lower bounds of 8 and depth-one gate counting prove that 12 is exact in the depth-one model on every hyperplane.

A method that removes the first AND gate by restricting to one input hyperplane, and then uses only the resulting restricted problem's gate lower bound, cannot prove the full pair requires 14 gates. It would need a restricted lower bound of at least 13, while an explicit 12-gate circuit exists. This is a limitation of that proof strategy, not a 13-gate full-pair construction.

## The stronger union-of-hyperplanes promise remains open

Keeping the whole first-gate promise `u*v=0` retains more information than selecting a single hyperplane. On this promise, two quadratic extensions differ by a constant multiple of `u*v`. Coherent choices of the two output extensions force the third choice to be their XOR; these choices cannot be minimized independently.

The completed pencil has half-rank sum at least 25, giving a depth-one promised lower bound of 13 by the same shared-gate count. What is missing is a justified conversion of an arbitrary unrestricted promised circuit to a depth-one quadratic representation without extra gates. In the Boolean function algebra, a function vanishing on this promise can have the form `u*v*h` with nonconstant `h`. Thus the simple fact about quadratic extensions does not apply to arbitrary circuit outputs or intermediates. No such conversion is established here.
