# Independent two-copy lower bound by two terminal cuts

**Referee correction.** The 432 all-invertible cases in the auxiliary two-copy enumeration use a disputed application of Mirwald–Schnorr Theorem 4.6. The combinatorial counts reproduce, but this route does not independently prove fourteen. The Lean all-copy theorem uses private-variable elimination and is unaffected.

Two binary 2×2 matrix products on independent bits require 14 ANDs jointly. Here is a finite proof of the lower bound, independent of classifying all input restrictions or enumerating circuits. It combines a small output-space enumeration with a mathematical lower bound for every positive certificate. The code is standalone Python. From the repository root run:

    python3 experiments/twocopy_search_cuts.py
    python3 experiments/twocopy_search_cuts.py --all

## Terminal cuts

Write the byte D for the coefficient of the last AND in the eight output decoders, packing the row-major coefficient matrices by copy. A minimum circuit has D≠0. Take the seven-dimensional space of output observations annihilating D; all seven decoders omit the last gate. The coefficient of the last surviving AND in any basis of these decoders is a linear functional on this seven-space, hence is represented by another byte E modulo span(D). Deleting that gate preserves every binary observation orthogonal to both D and E. If that coefficient is zero one may restrict to any nonzero E modulo D. Thus a circuit with at most 13 gates gives a prefix of at most 11 gates for this six-dimensional output observation. Unused gates may equivalently be padded to a positive budget. All statements are about the affine decoders; the two gates can be arbitrarily nonlinear.

If D is supported on a single copy, cutting the last gate preserves a hard six-gate pair from that copy and the full other copy. Four plus two private-variable eliminations protecting all the other outputs give joint cost at least 6+7 for the prefix, already proving 14. For mixed D it suffices to check the 225×127 choices of D,E; the script can check all of them without reducing by symmetry.

## Three checkable certificate rules

1. **coupled_nil.** A two-plane in the six-space has one mask H of rank one in each copy; the other masks F, F+H both have rank two in each. Within each copy make F the identity by independent linear row/column operations. Then det(I+H)=1 implies tr(H)=0, so H is nonzero nilpotent and conjugate to the elementary upper-right matrix. Perform this independently in both copies. The two observations become the sum of the traces and the sum of the upper-right entries. The former has eight private coordinates with independent coefficients; removing them preserves the latter, an ordinary dot product of four independent pairs. The two observations thus need at least twelve gates.

2. **invertible.** Every nonzero mask of a two-plane has rank two in both copies. Each scalar observation is a dot product of eight independent pairs and costs eight. Mirwald and Schnorr, Theorem 4.6 (1992), allows one-level normalization for *two quadratic outputs* in the Boolean functional model. Each useful one-level product contributes to two of the three nonzero observations. Twice the gate count must be at least 3×8. [Original theorem](https://doi.org/10.1016/0304-3975(92)90235-8)

3. **lifted_nil.** Three independent target masks are not required here. Instead find two masks giving a hard nilpotent pair purely in the first copy. In the projection to the second copy find another nilpotent pair, and choose lifts of its two generators into the six-space. The lifted functions may each include an arbitrary offset depending only on the first copy. Eliminate the four trace-private variables in the second copy, preserving its upper-right entry with its offset, and both first-copy targets. Then eliminate the two upper-right private variables; its unknown offset is public for this elimination. This leaves the pure first-copy hard pair, which costs six. The same conclusion holds on swapping copies.

These three certificate rules imply at least twelve unrestricted gates in every tested six-space. Only the second rule uses the classical two-output normalization theorem. Formal polynomial and bilinear normalizations for the eight-output function are unnecessary.

## Result

For (rank(D₁),rank(D₂))=(1,1) or (2,2), every second-cut direction has a coupled_nil certificate. For the representative (2,1), D=0x19, 119 have coupled_nil certificates, four more invertible certificates and the remaining four lifted_nil certificates. For example E=0x20 leaves the first-copy trace and two off-diagonal entries, and on the second copy the functions Y₂₁, Y₂₂ and X₁₁+Y₁₁. The pair tr(Y)+X₁₁, Y₂₁ removes six second-copy gates, while the surviving first-copy triple costs six. All 28,575 flags are covered in the symmetry-free run; see certificates/twocopy-search-all.txt. The machine-readable representative witnesses are under certificates/twocopy-search-witnesses.jsonl. Taking two separate seven-gate programs attains fourteen. In particular no twelve-gate rank-one/rank-one projected prefix exists. This argument by itself gives no general all-copy additivity theorem.
