# What a hypothetical 17-AND circuit must do

5 December 2026. The unrestricted 17 lower bound is now fully Lean-checked.
The following is a further structural reduction, independently checked with
finite certificates but **not Lean-formalized**. It does **not** prove the
unrestricted lower bound 18. No historical novelty claim is made.

**Proof-audit update:** combining this reduction with the published
Mirwald–Schnorr two-output theorem would prove the unrestricted lower bound
18. Its proof has not been reconstructed or formalized here. See
[the conditional argument](../paper/three-by-three-lower18.md). The structural
certificate does not establish the missing unrestricted pair theorem.

## The last three readout matrices form a field code

Write an arbitrary 17-gate circuit's final matrix readout as

\[
AB=L(A,B)+\sum_{j=1}^{17} C_j g_j(A,B),
\]

where L is affine, each C_j is a binary 3×3 matrix, and the gate functions g_j
may have arbitrary degree. Put

\[
D_r=\operatorname{span}\{C_{18-r},\ldots,C_{17}\}.
\]

The first 17−r gates compute every scalar output with coefficient matrix in
D_r^⊥, for the entrywise matrix pairing. This uses the actual chronological
prefix; no interchange or reordering of dependent gates is assumed.

The independently certified output-space bounds force the following.

1. C_17 is invertible. A zero coefficient would leave the complete product
   computable with 16 gates. A nonzero rank-one or rank-two coefficient would
   leave an eight-output projection whose certified lower bound is 17.
2. D_2 has dimension two: otherwise its orthogonal space still requires at
   least 16 gates, while the available prefix has only 15. After multiplying
   the normal matrices by C_17⁻¹, there are exactly 255 two-dimensional
   extensions of span(I). Of these, 231 have orthogonal-space lower bound 16;
   the other 24 have lower bound 15. The surviving spaces are exactly those
   whose three nonzero matrices are all invertible.
3. D_3 has dimension three: dimension at most two leaves a lower bound at
   least 15, while the available prefix has only 14. Every surviving
   two-dimensional space is equivalent to span(I,T), where T³=T+I. Of its
   127 three-dimensional extensions, 126 have orthogonal-space lower bound
   15. The unique survivor is span(I,T,T²), with certified lower bound 14.

Consequently **all seven nonzero matrices in D_3 are invertible**. There are
1,344 such two-dimensional normal spaces and 192 such three-dimensional
spaces under row/column symmetries. Each surviving two-dimensional space has
exactly one surviving three-dimensional extension.

After normalization by C_17⁻¹, D_3 is a copy of F₈ acting by multiplication
on its three-dimensional binary vector space. In particular the last three
coefficient matrices obey the concrete identity

\[
C_{16}C_{17}^{-1}C_{15}=C_{15}C_{17}^{-1}C_{16}.
\]

This is a restriction on actual circuit readout coefficients, stronger than
the bare numerical lower bound. It does not constrain the degree of the
last gates by itself.

## A smaller sufficient target for an unrestricted bound of 18

Masks use bit 3i+j for matrix entry (i,j). An explicit standard field code is

    I = 273,  T = 172,  T² = 370,
    D = span{I,T,T²} = span{99,172,273}.

Its orthogonal space has basis

    H = span{12,19,38,66,132,259}.

Among H's 63 nonzero coefficient matrices, 49 have rank two and 14 have rank
three. An equivalent representative already present in the original table is

    H = span{11,20,33,71,129,259}     (record 495),
    H^⊥ = span{84,163,286}.

The first 14 gates of any hypothetical 17-gate circuit compute a symmetry
copy of these six outputs. Therefore an **unrestricted lower bound of 15 for
this specific six-output problem would prove the full lower bound 18**.

The standard D is the centralizer of T. Thus the six-output problem can also
be described as computing AB modulo F₈, or as computing the six independent
coordinates of the commutator (AB)T−T(AB). Under the identification
M₃(F₂)=End_F₂(F₈), write

    A(x)=a₀x+a₁x²+a₂x⁴,   B(x)=b₀x+b₁x²+b₂x⁴.

Modulo the coefficient of x, their composition is determined by

    c₁ = a₀b₁ + a₁b₀² + a₂b₂⁴,
    c₂ = a₀b₂ + a₁b₁² + a₂b₀⁴.

These are two F₈-valued outputs, hence six binary outputs. This is an
equivalent formulation of a sufficient target, not a lower-bound proof.

## The fourth-last gate reduces the target to five outputs

Apply the same chronological-prefix argument once more. D₄ must have
dimension four: otherwise the first 13 gates would compute a projection
whose already certified lower bound is at least 14. The standard field code
D has exactly 63 four-dimensional extensions. Of these, 49 have
orthogonal-space lower bound 14; the other 14 have lower bound 13.

The 14 survivors form a single symmetry orbit. In the F₈ coordinates above,
they are exactly

    D + span{aF}  or  D + span{aF²},   a ∈ F₈ nonzero,

where F(x)=x². This is a concrete constraint on C₁₄ modulo the space spanned
by C₁₅,C₁₆,C₁₇. A useful explanation for the 49 rejected directions is that
every rank-one endomorphism has the form x↦a·Tr(bx), a,b≠0. Its two
nontrivial Frobenius coefficients are (ab²,ab⁴). These give exactly the
49 pairs with both coefficients nonzero. The other 14 quotient directions
have just one nonzero Frobenius coefficient.

The rejected extensions have nonzero-matrix rank distribution
{rank one: 1, rank two: 4, rank three: 10}. Each surviving extension instead
has {rank two: 7, rank three: 8}. An explicit survivor and its orthogonal
five-output space are

    F = 417,  F² = 177,
    D₄ = span{99,172,273,417} = span{28,99,172,269},
    H₅ = D₄^⊥ = span{12,53,66,151,259}.

An equivalent original-table representative is

    H₅ = span{10,21,97,129,261}     (record 489).

Its 31 nonzero coefficient matrices consist of 21 rank-two and ten rank-three
matrices. The first 13 gates of any hypothetical 17-gate circuit compute a
symmetry copy of this H₅. Hence the stronger sufficient target is now:
**prove an unrestricted lower bound of 14 for this particular five-output
problem**. That would prove the unrestricted full lower bound 18.

In the linearized-polynomial formulation, H₅ is equivalent to outputting
(c₁ mod F₂, c₂) ∈ (F₈/F₂)×F₈, using the formulas for c₁,c₂ above. This keeps
two binary coordinates of c₁ and all three coordinates of c₂.

## A proved depth-one obstruction

For H₅ there is a particularly short weighted-count argument. A coefficient
matrix of rank r has polar rank 6r. Every AND of affine input forms has polar
rank at most two, so its scalar readout needs at least 3r selected gates.
Across all 31 nonzero outputs of H₅, the total selected-gate count is at least

    21·6 + 10·9 = 216.

In a five-dimensional linear readout code, each gate coordinate is either
always zero or appears in exactly 16 of the 32 words. Thirteen gates provide
at most 13·16=208 appearances. The contradiction proves **H₅ needs at least
14 depth-one gates**, and therefore the full product needs at least
**18 depth-one gates**.

There is also an independent coding obstruction at the preceding six-output
stage, which serves as a useful cross-check:

Every nonzero scalar output in H has polar rank at least 12: a coefficient
matrix of rank r gives polar rank 6r for 3×3 multiplication. An AND of two
affine input forms has polar rank at most two. Thus, in a depth-one circuit,
the readout coefficient vector of every nonzero element of H has Hamming
weight at least six.

A hypothetical 14-gate depth-one circuit therefore supplies a binary linear
code of length 14, dimension six, and minimum distance at least six. The
dimension is exactly six because the six quadratic outputs are independent
modulo affine functions. Such a code cannot exist:

* If its distance is at least seven, radius-three Hamming balls give
  64(1+14+91+364)=30,080>2¹⁴.
* Otherwise choose a codeword c of weight six. Restrict the code to the eight
  coordinates outside its support. The kernel is exactly span(c), since a
  nonzero word supported on those six coordinates must equal c. The residual
  code has dimension five. For every x outside span(c), both x and x+c are
  nonzero, so 12≤wt(x)+wt(x+c)=6+2wt(x_outside). Its distance is at least three.
  Radius-one Hamming balls then give 32(1+8)=288>2⁸.

Hence H needs at least **15 depth-one AND gates**, and the full product needs
at least **18 depth-one AND gates**. Circuits with fewer gates can be padded;
the obstruction is therefore a lower bound, not just an exclusion at one size.

## Genuine higher-degree intermediates are necessary

There is also an elementary quadratic flattening lemma. Suppose Boolean
functions a, b and ab all have algebraic degree at most two. The four functions

    ab,  a(1+b),  (1+a)b,  (1+a)(1+b)

are quadratic fiber indicators whose supports partition the input cube. If
one is zero, then ab is one of 0, a, b or 1+a+b and adds no new affine-span
direction. Otherwise every indicator is a nonzero quadratic, hence has
weight at least one quarter of the cube. All four must attain exactly that
weight. A minimum-weight nonzero quadratic is the product of two affine
linear forms, so ab is such a product.

For completeness, the weight fact follows directly from quadratic normal
form. If the polar rank is 2s, a quadratic is an affine translate of
u₁v₁+⋯+u_sv_s plus a linear form on the radical. A nonzero radical linear
part makes it balanced. Otherwise its relative weight is
1/2 ± 2^(−s−1). Weight 1/4 is possible only at s=1, with no radical linear
part, giving precisely a product of two affine forms. Constant and affine
cases obey the same lower bound. With fewer than two input variables, four
nonempty fibers cannot arise.

Apply the lemma inductively to a circuit in which every gate function remains
quadratic. At each step either the new gate is redundant in the affine span
of its already available operands, or it can be replaced by a depth-one
product of original affine inputs. The circuit can therefore be flattened
without increasing its AND count.

Combining this with the five-output obstruction proves that **the first 13
gates of any hypothetical unrestricted 17-gate matrix-product circuit must
contain an intermediate of degree at least three**. Dependencies that keep
every intermediate quadratic cannot suffice. It remains possible that
higher-degree intermediates allow cancellations; that case is not excluded.

## Checkable evidence

Run:

```sh
python3 experiments/three_by_three_18_rigidity.py
```

The script extracts and independently verifies finite proof nodes and edges
(counts and hashes are recorded in the JSON receipt), with explicit symmetry
words. It checks elimination gains using
literal 18×18 alternating polar matrices, and checks every hyperplane in
each last-gate-cut proof. It then enumerates the needed normal-space orbits
and all 255, 127 and 63 normalized extensions above. It does not trust the search
table's numerical bounds without their proof steps.

The script also exhaustively sanity-checks the quadratic flattening lemma
on every pair of quadratic Boolean functions on up to four variables,
including 4,194,304 pairs at four variables. The general proof is the weight
argument above; this small exhaustive check is not its justification.

Artifacts:

* `certificates/three-by-three-18-rigidity-proof.json`: explicit finite proofs.
* `certificates/three-by-three-18-rigidity.json`: verified classifications,
  rank distributions, and coding-bound arithmetic.

The finite steps here are independently checked Python proofs, not a Lean
endpoint. The fully formalized unrestricted result remains the lower bound 17.
