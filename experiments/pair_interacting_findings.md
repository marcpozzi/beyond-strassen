# Interacting nonlinear gates: checked progress and remaining gap

The unrestricted 12-gate promise circuits have **not** been excluded. The
unconditional matrix lower bound remains 17, with an upper bound of 21.
The previously checked route to 18 still requires the unproved
`PairZeroProductLower13` premise.

## A Lean reduction that retains feedback

`lean/PairInteractingFeedback.lean` proves a normal form for the last two
gates of an arbitrary circuit. The prefix may contain arbitrary nonlinear
signals, and the domain may be the first gate's zero set.

There is one common prefix family C and one common penultimate product
`w=u*v`. For each target T, one of two cases holds:

- `T+f*h` is free from C together with w, for some f,h free from C;
- `T+a*(w+b)` is free from C, for some a,b free from C.

The common-prefix quantifiers are outside the quantifier over targets. The
normalized last factors may depend on the target. This is a necessary
description of the circuit, not a simultaneous replacement circuit or a
gate-count inequality. It applies to a 12-gate circuit by taking a ten-gate
prefix.

The Boolean reduction follows [Alhodali and Morse, Lemma 12](https://arxiv.org/html/2611.15992v2#S6.SS1).
Its proof here uses the existing unrestricted `Restriction.Program` model.
The separate module `pair_interacting_suffix_normalization.lean` checks six
additional algebraic lemmas used by the suffix search. Its coefficient
extraction argument is written, not fully formalized.

## A stronger finite check, with coherent extensions

The new six-variable enumeration checks arbitrary feedback through three
gates. For every quadratic output pair f,g on the promise `p=st=0`, it checks

    min_(e,d) [rank(f+e*p) + rank(g+d*p)
              + rank(f+g+(e+d)*p)] <= 4*k,       k <= 3.

The completion of f+g must be the sum of the other two completions. This
condition matters: for the actual 18-variable target, taking the three
scalar minima separately can give only 24, whereas compatible choices give
at least 25. A lower bound of 13 needs the stronger information.

All three first-product orbits passed. The independent full-cube check also
passed. `pair_interacting_structure_coherent_reduction.txt` explains how
collecting at most 2k input linear forms reduces arbitrary input dimension
to these six-variable cases when k is at most three. The enumeration and
this written reduction are **not Lean proofs**. They provide no iteration
from three gates to twelve.

## Optimal scalar prefixes can have nonquadratic wires

On `A0*A1=0`, consider the three paid gates

    w  = A0*B0
    h  = (w+B1+B2)*A2
    h' = (w+B1)*(A1+A2).

Their sum is `A0*B0+A1*B1+A2*B2+A0*A1*B0`, so it computes the
three-term dot product on the promise. On the subcube `A1=B1=B2=0`, both
h and h' equal `A0*A2*B0`. Their parity over its eight points is one;
every quadratic has parity zero there. Thus neither wire has any quadratic
completion on the promise.

`lean/PromiseOptimalNonquadratic.lean` checks the actual three-gate program,
the cancellation, the output's full-rank polar form, and this obstruction
to every quadratic completion. It also checks a scalar lower-bound theorem
in the public/private coordinate model. Those are separately stated formal
facts; there is no hidden coordinate-transport assumption in their statements.

An invertible change of the nine private coordinates and six additional
independent products extend the construction to the actual scalar q123.
`promise_optimal_nonlinear_prefix.py` checks it on all 262144 inputs,
including all 196608 promised inputs. The existing formal `scalar_lower9`
supplies optimality on this promise. The connection of this nine-gate
extension to q123 is Python-verified, not a new end-to-end Lean theorem.

Consequently an arbitrary optimal scalar prefix cannot be assumed to have
only quadratic intermediate wires. The weaker possibility of replacing its
whole quadratic readout space is still open: this example has a cheap
replacement for h+h', which the Lean file explicitly verifies.

## Restrictions on possible next arguments

The investigations identify several assumptions that cannot be used:

- One common affine replacement for two bottom products need not preserve
  even two quadratic readouts. This fails on a four-variable example, though
  the readouts themselves remain cheap to compute by different products.
- A quadratic supported inside another quadratic's support need not differ
  from it by a two-product quadratic on the promise. An explicit
  six-variable example has both relevant scalar costs equal to three.
- Making the fixed eight-product prefix affine cannot expose a scalar
  target of polar rank ten. All 6561 maximal such flats have rank at most
  eight, with a separate structural explanation. Therefore this particular
  restriction strategy cannot force a fifth suffix gate.

The examples and exact checks are recorded in the structure and suffix
findings files. None is a 12-gate counterexample to the requested claim.

## Search status and exact outstanding work

The normalized fixed-prefix search permits arbitrary nonlinear feedback in
four suffix gates. It reached its 300-second limit with status **UNKNOWN**.
Its five-gate positive control is correct at all 196608 promised inputs.
Even a completed exclusion for this search would cover only the fixed
eight-gate prefix, not every possible prefix.

To finish the requested proof, we still need a sound exclusion of every
12-gate circuit on every first-gate zero set, or a different proof of the
full two-output lower bound 14. The new tail reduction leaves two explicit
algebraic cases to analyze, but their required universal obstruction is
unproved. No unconditional 18-gate theorem has been added.

## Verification record

`pair_interacting_lean_check.py` freshly compiles and independently
kernel-replays the three new Lean modules. All 37 earlier pinned Lean
sources are unchanged. The combined manifest is
`certificates/pair-interacting-progress-manifest.json`; it records the
unproved premise and distinguishes Lean proofs from finite checks.
