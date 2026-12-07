# Low-rank first targets: the seventeen-direction case is excluded on paper

The unrestricted matrix lower bound of **18 remains unproved**. The
unconditional Lean-checked matrix lower bound remains **17**, with the
previous upper bound **21**. This note supersedes the remaining-case table
in `first_target_progress.md`; it does not change earlier proof files.

## Current case split

| Case in a twelve-gate promise circuit | Result |
|---|---|
| First target at nine, raw rank eighteen | Excluded by the previous written proofs |
| First target at nine, raw rank seventeen | **Excluded by the new written proof** |
| First target at nine, raw rank sixteen | Still unresolved in general |
| First target at ten or eleven | Still unresolved in general |
| Entire circuit has only one central paid feedback source | Excluded by a new written proof, regardless of first-target position |

Here raw rank counts independent original-input directions in the prefix's
operands, not paid-wire coefficients. None of the complete gate-nine
exclusions is yet an end-to-end Lean theorem.

## Why seventeen directions can now be handled

The scalar readout extends globally to the rank-sixteen quadratic `q+p`,
where `p` is the original promise product. In a seventeen-direction prefix,
one raw direction is therefore absent from the quadratic part of this
scalar target. Eliminate the earliest gate using that direction by
substituting its first operand to zero. This substitution can be nonlinear,
but it leaves the scalar target unchanged and produces an eight-gate
circuit for a nonsingular quadratic on sixteen variables.

That circuit attains the scalar correlation bound. Equality forces its
actual rewritten dependency structure to have no feedback, and forces its
sixteen raw ports to be independent. Unwinding the substitution describes
every original intermediate signal, not just the first output.

The remaining identity is `A + L*B = 0`, with `A,B` affine in later port
coordinates and the quadratic part of `L` using earlier coordinates only.
Either the eliminated gate can be moved after the eight quadratic gates,
or each decoder can be handled by at most two affine case splits. In the
two-split branch, the selected and complementary groups of quadratic
products each lose one product, leaving six reference products.

On every resulting affine piece, both completed errors against the second
target have polar rank at least eight. Hence every decoder available after
the prefix has promised signed correlation at most **16,384**. Three more
AND gates can raise this by at most a factor of eight, giving **131,072**,
below the **196,608** promised inputs. This excludes the entire raw-rank-17
case, allowing arbitrary feedback before and after the first target.

The complete derivation, including affine offsets, the original output's
free affine correction, constant cases, and the actual-circuit saturation
step, is in `gate9_lowrank_rank17_proof.txt`. It received two independent
mathematical reviews in addition to the derivation. Its coordinate/rank
and correlation bridges have not all been formalized.
An independent identity audit also checks 8,192 decoders and 22,976
decision-tree leaves across eight raw-rank-17 normal-form instances,
including affine constants and free-input output corrections.

## What also advances the sixteen-direction case

`gate9_lowrank_reduction.txt` proves several class exclusions:

- Every nine-gate forward fan, including dependent raw ports. The key is
  retaining the fact that the first output uses all eight remaining
  products after the central gate becomes affine. A subset and its
  complement impose a stronger residual-rank bound than rank sum alone.
- Families sharing a sum of several earlier quadratic products, with a
  final gate cancelling their cubic terms.
- A family with active quartic intermediates and two levels of nonlinear
  dependence. Decoder-specific affine decision trees exclude three-gate
  suffixes without assuming a common quadraticization of every wire.

The identity audit checks all 65,536 inputs for each of six quartic-family
instances, all 3,072 paid decoders in total, and 8,712 decision-tree leaves.
These checks audit the general written argument; they do not enumerate all
nine-gate circuits.

Simple proposed normal forms are false. Explicit nine-gate scalar circuits
can have many cubic signals, and others can have genuinely quartic signals,
despite only one gate beyond the scalar optimum. The examples refute those
normalization shortcuts, not the desired lower bound. The particular
families treated above are excluded by the stronger arguments, but there is no proof
that every sixteen-direction prefix belongs to those families.

A further active example blocks the most direct attempt to transfer the
seventeen-direction proof to sixteen directions:

    w0=ab;  w1=c*w0;  w2=d*(e+w1);  w3=(a+c+d)*(f+w1),
    q=w0+w2+w3=ab+de+(a+c+d)*f.

Its scalar polar has rank six. Adding five disjoint products gives nine
gates and raw rank sixteen. All four displayed gates matter to the output;
the cubic and quartic intermediates cannot simply be moved after an optimal
quadratic prefix while retaining the whole signal space. Testing all 256
raw-port translations finds no additional quadratic fiber with the same
polar outside the 64 ordinary input translations. Thus the proposed
one-direction extension fails for this representation. The simple
`c`-then-`d` decision tree also fails its product-count requirement. These
facts exclude two specific proof shortcuts, not all possible transformations
or a lower bound for this prefix's second-output suffix. The checker is
`gates10_11_lift_counterexample.py`.

## New Lean conclusions

Six new modules compile and independently replay in Lean's kernel:

1. `FirstTargetQuotient` and `FirstTargetQuotientTargets` prove affine-section
   descent and constant quadratic completion for the actual scalar targets.
   Existence of the required affine coordinates and section remains an
   explicit geometric premise.
2. `FirstTargetElevenOneFresh` proves the exact remaining last-gate fiber
   condition when one input direction is fresh. It also proves that the
   condition permits an arbitrary nonlinear multiplier; it does not turn
   that multiplier into an affine function.
3. `FirstTargetFixedPrefixSharp` sharpens the **actual fixed-prefix** weighted
   correlation bound from 16,384 to **12,288**, with 512 kernel-checked
   inverse witnesses. The corresponding promised correlation is 6,144.
4. `FirstTargetDependentExtras` proves bounds for whole supplied signal
   families: two dependent extra products cost a factor of at most three;
   arbitrarily many products sharing one supplied signal cost a factor of
   at most two. Arbitrary nonlinear suffixes are permitted.
5. `FirstTargetFixedNonlinear` combines these results on the original
   eighteen-input `q174` zero-product-promise interface. After the recorded
   eight-product oracle, either enlarged nonlinear family still needs
   **at least four additional gates**. This excludes the corresponding
   nonlinear nine-gate-prefix families. It also proves that a successful
   five-gate suffix after that fixed oracle admits a no-feedback realization
   preserving every original decoder.

The concrete endpoints are `original_dependent_suffix_lower_four` and
`original_switched_suffix_lower_four`. They have no assumed correlation
estimate or missing lower-bound hypothesis. Their restriction to the
specified original oracle family is explicit and essential.

## Gates ten and eleven

`gates10_11_single_source_fan.txt` excludes entire twelve-gate circuits whose
feedback comes from one central product. A suitable promise-contained
hyperplane makes the central gate affine and leaves eleven quadratic
products, contradicting polar rank sum 48. If both full outputs were
already quadratic, their feedback can be removed directly and coherent
completed rank sum is at least 50, again too large.

For the rank-17 eleven-gate prefix, the last operands normalize to
`(t+u(z))*v(z)`. The exact condition is

    r+u*v = q0,             v = ell + h*w,

where the promise is `t*h=0` and `w` is an arbitrary Boolean function.
The first equation alone reduces to a hyperplane pair that really does
have a twelve-product circuit. The second equation and the shared
eleven-gate computation must therefore be used; rank counting alone does
not close this branch. See `gates10_11_one_fresh.txt`.

## Verification and remaining obligation

Run `python3 experiments/lowrank_gate_lean_check.py`. It checks all **55**
previously pinned Lean source hashes, freshly compiles the six new modules
and two reused dependencies, independently replays each, audits theorem
axioms, and records the exact scope in
`certificates/lowrank-gate-progress-manifest.json`.

The general sixteen-direction first-nine case, the remaining first-ten and
first-eleven cases, and formalization of the written exclusions remain.
Thus `PairZeroProductLower13`, unrestricted pair lower14, and matrix lower18
are still not discharged.
