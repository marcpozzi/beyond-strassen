# First-target cases: new exclusions and the remaining lower-bound gap

The unrestricted matrix lower bound of 18 is **not proved**. The checked
overall bounds remain 17 through 21. This investigation substantially
reduces the first-target-at-nine case, but does not eliminate all remaining
twelve-gate promise circuits.

Here q and g are the two quadratic targets, every nonzero member of their
pencil has polar rank 18, and the promise is p=s*t=0 with independent
homogeneous input normals. The prefix's raw rank is the dimension of the
span of its original-input operand parts, before paid-wire feedback.

| First target position | Prefix raw rank / promise | Current result |
|---|---|---|
| 9 | q+p has rank 18 | Excluded by a written mathematical proof |
| 9 | q+p has rank 16; raw rank 18 | Excluded by a written mathematical proof |
| 9 | q+p has rank 16; raw rank 16 or 17 | Unresolved |
| 10 | All remaining possibilities | Unresolved |
| 11 | Raw rank 16 | Final gate is affine; reduces to an unresolved 16-variable pair |
| 11 | Raw rank 17 or 18 | Unresolved |

The complete first-nine exclusions in the table are not yet end-to-end Lean
theorems. Their analytic, combinatorial, and geometric bridges are identified
below. No unproved statement has been added as a Lean axiom.

## The useful simplification: remove the fan's central gate

A forward fan has one central product ab; every other prefix gate uses only
raw affine inputs and possibly that product. The relevant nine-gate scalar
readout has the form

    C = Q0 + a*b*c + an affine correction,

where Q0 is quadratic and the three homogeneous directions a,b,c are
independent. If C agrees with a quadratic on p=0, its cubic defect factors
through p. Therefore the two-dimensional promise-normal plane lies inside
span(a,b,c).

That plane intersects span(a,b) nontrivially. Choose a corresponding affine
hyperplane contained entirely in the promise. On it ab becomes affine,
so the central gate is free and the other eight prefix gates are quadratic.
The three original nonsingular target forms restrict to polar rank 16.
Scalar quadratic-oracle extraction replaces any three-gate suffix by at most
three affine products while retaining the first target. The resulting
eleven-gate depth-one pair would satisfy

    48 = 16+16+16 <= 4*11 = 44,

which is impossible. This argument covers arbitrary interactions in the
suffix. It needs no enumeration of the remaining three gates. See
`first_target9_fan_hyperplane.txt`.

## Why the relevant nine-gate prefixes reduce to this structure

When q+p still has rank 18, every initially affine promised correlation is
at most 512 in absolute value. Success on all 196608 promised points forces
the reverse character expansion to retain at least three quarters of its
maximum absolute coefficient mass. A sharp equality argument forces either
a quadratic prefix or a single-source fan. Both are excluded. The raw rank
must be 18 because both quadratic completions are nonsingular. The complete
written proof is `first_target_global_rank_preserving_nine.txt`.

When q+p has rank 16, the Fourier coefficients of any nine-gate extension
lie on an integer lattice. Agreement on the three promised slices and
Parseval's identity then force a much narrower spectrum: the normalized
coefficients are only 0, ±1/512, or ±1/256. Equivalently, the omitted fourth
slice is bent on sixteen variables.

For raw rank 18, the exact port formula turns that restriction into feedback
rank at most two. If the scalar decoder uses every gate, the graph is a star.
If it omits one gate, only a small set of source patterns is possible.
Algebra excludes the patterns with genuine incoming and outgoing feedback,
or shows that their quadratic completion has a nonzero radical. The
survivors are forward fans or can be reordered into the previously excluded
eight-gate quadratic-prefix case. These arguments are in
`first_target9_fourier.txt` and `first_target9_omitted_output.txt`.

## Checked Lean components

- `FirstTargetFourierLattice`: correlation divisibility through arbitrary
  `Program` gates.
- `FirstTargetFullCubeLattice`: the complete 18-input instance; every output
  of a nine-gate circuit has integer Walsh coefficients divisible by 512.
- `FirstTargetNineSpectrum`: the integer energy and finite-sum equality
  argument behind the restricted spectrum.
- `FirstTargetGlobalReverseMass`: the exact reverse-expansion mass bound and
  its maximum-equality characterization.
- `FirstTargetReverseSemantics`: actual unrestricted `Program` circuits are
  represented without changing their gate count; the mass controls their
  correlations. Exact saturation yields a no-feedback realization preserving
  every original decoder.
- `FirstTargetElevenFresh`: two independent fresh input directions recover
  affine last-gate operands from the three quadratic promise fibers.
- `FirstTargetEightSaturation`: for the actual three scalar targets and any
  nonaffine product of affine inputs, an eight-gate promised prefix admits a
  no-feedback realization preserving all promised output decoders. Its exact
  promise count and initial correlation bound are proved, not assumed for
  those scalar instances.

The spectrum's coordinate/rank bridge, the three-quarter fan classification,
the fan hyperplane reduction, and the general scalar oracle rank formula
remain written proofs. A verified component does not silently discharge
those remaining formalization tasks.

The eight-gate result is stronger than merely replacing the first output by
a cheap circuit: it retains the whole supplied signal family, including
every signal needed by a later suffix. It follows because attaining the
correlation bound forces every reverse-expansion path to use every gate.
Any paid-wire feedback would make some path skip a gate and lose mass.

This also replaces the earlier written port argument for the eight-gate
prefix's quadraticity. It does not by itself prove the final pair exclusion;
the suffix-extraction and rank-counting steps still have their stated scope.

## Gate eleven gives a smaller problem, not a contradiction

With a sixteen-dimensional prefix span, the last gate must introduce two
independent missing directions. Comparing the three promise fibers recovers
its old-coordinate operands as affine functions. Removing its rank-two
contribution leaves a quadratic pair on sixteen variables, with polar
profile (16,16,16) or (16,16,14).

All twelve applicable representative cases were checked exactly. They consist
of two unchanged F8 blocks and a four-dimensional local block. Their
depth-one lower bound is twelve; the corresponding unrestricted lower bound
is still missing. Applying the depth-one bound to the nonlinear prefix would
reintroduce the original gap. See `first_target11_fresh_directions.txt`.

## Rejected shortcut

The local coherent-correlation potential

    max_(a,b free) |corr(q+a) corr(g+b) corr(q+g+a+b)|

can grow by more than four under one AND, even for the six-variable
nonsingular quadratic pencil and an actual two-gate prefix. An independent
literal truth-table check gives 2048 before the new gate and 9216 after it,
with 9216 > 4*2048. This refutes that proposed local induction, not the global
correlation conjecture and not the requested lower bound.

## Verification

Run `python3 experiments/first_target_lean_check.py` to verify the 48 prior
source hashes, freshly compile all seven new modules, independently replay
their proofs with `leanchecker`, audit their axioms, and regenerate the
progress manifest. The manifest explicitly keeps the 18-gate lower bound
unproved. Previously checked dependencies are reused from the pinned cache.
