# Compatible completions: a scalar oracle theorem and a smaller remaining case

The compatible-completion inequality for **all** twelve-gate promise
circuits remains unproved. The unrestricted matrix lower bound remains 17;
18 still depends on the missing two-output argument.

There is a substantive new exclusion: no four-gate suffix after the fixed
eight-product prefix can compute the second target, even with unrestricted
nonlinear reuse. This now follows from a mathematical lower bound, replacing
the earlier inconclusive SAT search for that class.

The concrete exclusion is also proved end to end in Lean by
`CompatibleFixedPrefixLower.suffix_lower_five`. It checks the actual 512
matrix certificates and applies the correlation argument to the unrestricted
`Program` model. The general rank formula and the first-target-at-eight
reduction below remain written mathematical proofs.

`CompatibleFixedPrefixBridge.original_suffix_lower_five` states the result
on the original `BitVec 18` zero-product promise, using the existing
`ThreeByThreeLower.q 174` target and the eight explicitly recorded products.
Its target, promise, prefix-oracle, and input-coordinate identities are
checked in Lean, so this is a theorem about the original fixed-prefix
problem rather than only a separate correlation model.

## The new general theorem

Let A be any initially free space of quadratic functions containing the
ordinary affine inputs. Let q be quadratic and let the promise be
Omega={st=0}, where the homogeneous linear parts of the affine forms s,t
are independent. Equivalently, (s,t) maps onto all four Boolean pairs. Then

    MC relative to A on Omega of q
      = min_(a in A, epsilon in F2) rank(B_(q+a+epsilon*st))/2.

The left side permits arbitrary nonlinear intermediates and arbitrary
behavior away from the promise. Only the initially free functions must be
quadratic. This restriction is essential to the present proof.

The circuit part has a short proof. For a fixed target q, let phi(f) be
the sum over promised inputs of (-1)^(q+f). The Boolean identity

    2 phi(b+uv) = phi(b)+phi(b+u)+phi(b+v)-phi(b+u+v)

shows that one AND can at most double a bound on the absolute correlation
of every available affine decoder. After k gates, successful computation
therefore requires |Omega| <= 2^k M, where M bounds all initially free
correlations. This is proved for the actual unrestricted `Program` model
in `lean/CompatibleGlobalDualNorm.lean`.

To connect correlation to quadratic rank, use the exact identity

    bias_Omega(R) = (2/3) [bias_full(R)+bias_full(R+st)].

If both completions have polar half-rank at least k+1, their full-cube
biases have magnitude at most 2^(-k-1). The promised bias is then at most
(2/3)*2^(-k), too small for a k-gate circuit. Conversely, a rank-minimizing
quadratic completion can be computed by its usual product decomposition.
This proves equality. The full proof is in
`compatible_global_oracle_extraction.txt`.

## What it excludes

For the concrete eight-product prefix, all 512 completed quadratic cosets
of the second target have polar rank at least ten. Their minimum is ten,
so the new theorem forces **five additional gates**.

The exact maximum promised correlation, including every free affine shift,
is 1/32. A four-gate suffix permits a factor at most 16, giving the
contradiction 1 <= 1/2. The weaker integer bound M=8192 over 196608 promised
inputs also suffices and is convenient for the Lean proof.

The formal proof uses the sum of the two full-cube correlations, which
equals twice the promised correlation. It bounds every initially free
decoder by 16384. Four gates can raise this only to 262144, whereas a
correct output on the promise must have correlation sum 393216. The free
family even includes every A-only Boolean function, and no restriction is
placed on the suffix's off-promise behavior.

The result covers a larger class as well. If a quadratic prefix already
computes one of the two targets, its entire remaining suffix can be
replaced by affine-input products without increasing the gate count.
The new scalar theorem first flattens each quadratic prefix gate and then
extracts the second target relative to that free quadratic space. Thus
the compatible-completion inequality holds for this whole class, with no
depth or feedback restriction on the suffix.

## First appearance at gate eight is impossible

For our target pencil, every nonzero original scalar combination has polar
rank eighteen. Suppose the first such combination appears after eight
gates. Its gate operands use at most sixteen independent input-linear
forms, spanning U. The promise plane cannot lie in U: quadratic gluing
would otherwise force the original rank-eighteen target to be supported
on U.

Consequently the promise projects onto all of U, and the same eight-gate
prefix computes a full-cube quadratic on those coordinates. Its completed
polar rank is sixteen, so U has dimension sixteen and the output is bent.
The port/Fourier formula for eight gates with sixteen independent raw
operand forms forces every feedback coefficient to vanish. The prefix
is therefore quadratic, and the preceding exclusion applies.

This is a written mathematical reduction, with finite checks of its port
identities; it is not an end-to-end Lean theorem. Details are in Section 4
of `compatible_specific_scalar_suffix.txt`.

## Remaining obstacle

A twelve-gate counterexample must first acquire a nonzero combination of
the two targets at gate 9, 10, or 11, with nonquadratic intermediate signals
already present. Having only one, two, or three gates left does not reduce
this to the earlier small-circuit checks: those gates can use the entire
nonlinear prefix.

We cannot assume such a prefix is quadratic. The previously checked optimal
nine-gate scalar example already disproves that assumption. We also cannot
multiply three separate spectral-norm estimates: F=ab and G=c(d+ab) have
phase norms 2,3,3, whose product 18 exceeds 4^2. The latter outputs are
cubic, so this refutes that unrestricted shortcut without deciding the
quadratic-output claim.

More precisely, the remaining cases require excluding suffixes of three,
two, or one gates after first-target prefixes of nine, ten, or eleven
gates, respectively. The initial nonlinear signals available to those
suffixes are the unresolved issue.

## Additional checked structure

The target pair cannot omit any input direction from its paid operands.
The proof observes that a hidden translation would make both output
derivatives constant on one common hyperplane, contradicting nonsingularity
of all three pencil members. Its abstract semantic core is Lean-checked in
`compatible_specific_translation.lean`. For twelve gates this leaves six
linear dependencies among the twenty-four raw operand slots.

Separate exhaustive work verifies the compatible-completion inequality
through four gates on at most six inputs. This finite result does not
establish the twelve-gate case. Its exact scope and independently checked
oracle reduction are in `compatible_stress_six_findings.txt`.

## A further global candidate, still unproved

Let beta(f) be the largest absolute correlation of f with an affine input
function on the full cube. A different possible route is

    beta(f) * beta(g) * beta(f+g) >= 2^(-2k).

For our full-cube quadratic pair, each beta is 2^(-9), so this would imply
k >= 14 directly. It survived 846400 sampled circuits and exhaustive
extensions of two particular disjoint-product prefixes, but it remains a
conjecture. A proposed local factor-four induction is false for general
free signal spaces; an explicit counterexample is recorded. This cannot
be used to close any formal gap. Precise scopes, controls, and the primary
source audit are in `compatible_global_joint_correlation.txt`.

## Reproducing the formal checks

Run `python3 experiments/compatible_completion_lean_check.py`. It checks
that all 40 previously pinned Lean sources are unchanged, compiles the
eight new modules into a fresh directory, runs `leanchecker` on each,
audits the printed axioms, and writes the replay receipt and progress
manifest in `certificates/compatible-completion-*`. Previous checked
dependencies are reused from the pinned cache.

`python3 experiments/compatible_fixed_prefix_lean_certificate.py --check`
reproduces all 512 inverse witnesses without modifying the proof source.
An intentionally corrupted inverse witness was rejected by Lean; that
negative-control receipt is `compatible-fixed-prefix-corruption-check.txt`.
No assumed two-output lower bound is used in the new suffix theorem.
