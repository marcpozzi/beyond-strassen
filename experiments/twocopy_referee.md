# A dot-product mask and the direct sum of binary matrix products

All signals are Boolean functions. Constants and affine operations are free. An AND can use arbitrary affine combinations of original inputs and previous AND outputs. The multiplication below is over F₂. The arguments are mathematical proofs in this model.

## A mask that can be peeled off

Let F(z) be any vector of Boolean functions, d any nonzero vector of the same output dimension, and x,y two independent k-bit blocks disjoint from z. Put q(x,y)=x·y. Then

    MC(F(z) + d q(x,y)) = MC(F) + k.

The upper bound computes F and the k terms of q separately. For the lower bound select any coordinate with d_j=1. Its value is F_j(z)+x·y. The coefficients of its private variables y are the k coordinate functions of x, independent modulo constants.

Use the private-variable elimination argument of [the single-copy proof](../PROOF.md). For clarity, at every pivot keep the readouts of the **entire** masked vector. The earliest gate mentioning a remaining private bit in an operand has a public-only prefix. An occurring private bit can be replaced by the rest of the operand, which is an affine combination of public inputs, public prefix gates and remaining private bits. The gate becomes zero, and the replacement uses only signals available where needed. Every new readout computes the old function evaluated at this same substitution. The new private coefficients of the selected coordinate are the old nonpivot coefficients plus constant multiples of the pivot coefficient. They remain independent modulo constants, so this can be repeated k times. A private gate always exists while the selected coordinate has a nonconstant derivative in any remaining private bit.

After k substitutions we have some simultaneous evaluation y=Y(x,z); neither a formula nor any degree bound for Y is needed. All readouts compute F(z)+d q(x,Y(x,z)). Restrict the remaining x coordinates to zero. The q term vanishes for every z, even though the substituted private bits may depend on the bits of z. The resulting circuit computes F and costs at least k fewer gates than the original circuit. This proves the claim. In particular, this is a lower bound for *masking an existing output* with an independent dot product, including when several outputs are masked with the same bit.

### Any independently masked scalar quadratic

Let Q(w) be an arbitrary scalar Boolean function of algebraic degree at most two on disjoint inputs, F any vector function and d any nonzero constant output vector. Then MC(F+d Q)=MC(F)+MC(Q). Indeed, the alternating polar form of Q has even rank 2k. Choose a symplectic basis of the nondegenerate part together with a basis for the radical. In those linear input coordinates Q and the sum of k disjoint products xᵢyᵢ have the same polar form. Their difference has zero polarization and degree at most two, so it is affine: its coefficient on every squarefree quadratic monomial vanishes, as seen by evaluating the polarized difference on two distinct unit vectors. Adding d times this affine difference to the readouts is free. The extra radical coordinates can be set to zero for the lower bound. The previous result now applies, and the ordinary scalar complexity of Q itself is k by the same argument with scalar F=0. In particular, adjoining one independent scalar quadratic Q to the output vector of any F adds exactly MC(Q) gates: the resulting vector can freely recover F+dQ. For vectors F of positive output dimension any nonzero d suffices; an empty F gives the scalar statement directly. This mathematical corollary is not a historical priority claim.

## A last-gate lower bound for one active product

Write the columns of a 2×k matrix as (aᵢ,bᵢ) and the rows of a k×2 matrix as (cᵢ,eᵢ). Thus C₁₂=a·e, C₂₁=b·c, C₂₂=b·e. Let F(z) be any vector function on independent inputs. Suppose a circuit with t gates computes (C,F). Write (D,d) for the constant output coefficients of its last gate, where D is the 2×2 active block. We claim that whenever D≠0,

    t ≥ 3k+1 + MC(F).

First suppose d≠0. By permuting rows and columns within C, and permuting the corresponding input rows and columns, put a nonzero entry of D at (2,2). This only relabels coordinates. Set q=C₂₂ and ε=D₁₂+D₂₁. The following quantities have zero coefficient of the last gate, by D₂₂=1:

    G = F + d q,       f = C₁₂ + C₂₁ + ε C₂₂.

All these readouts are therefore available in the prefix with t−1 gates. Take a,c as the 2k private bits; b,e,z are public. The quantity G is public-only. The private terms of f are a·e+c·b, with coefficients the 2k independent public coordinates in e,b. Its offset ε q is arbitrary public data as allowed by the elimination lemma. Deleting at least 2k gates preserves G over every value of b,e,z. Apply the dot-product-mask result to G with x=b and y=e. The surviving circuit needs at least MC(F)+k gates. This proves the claimed inequality.

If d=0, we already have F itself in the prefix. Rotate D into the common kernel of trace and upper-right coordinate, using independent invertible row and column transformations within the first product. The zero, rank-one and invertible representatives in this kernel are 0, E₂₁ and I. Both selected outputs of C are then available alongside F from the prefix, up to free changes of input basis. Their expressions are tr C=a·c+b·e and C₁₂=a·e. Take c,b private. Eliminating their 2k gates via the trace preserves (a·e,F). Using e as k private variables eliminates another k gates while preserving F. Thus again t−1≥MC(F)+3k. The same reasoning covers an empty F.

The requirement D≠0 concerns the chosen block. This is a terminal-coefficient lemma, and alone does not give universal additivity of an arbitrary single product with an arbitrary F if the last gate feeds F exclusively.

## Induction on the number of independent products

Take s independent products of shapes (2×kⱼ)(kⱼ×2), with kⱼ≥1. A minimum circuit has a last gate whose output coefficient is nonzero in at least one block: the zero-gate case cannot compute even a single nonlinear entry, and a last gate unused by every final decoder can be omitted. Choose an active block j for this gate. The remaining blocks are some independent function F. The lemma gives

    MC(all blocks) ≥ (3kⱼ+1) + MC(all blocks except j).

Induct with the empty function of cost zero. The bound is the sum of all 3kⱼ+1, regardless of the order in which active blocks are removed. For kⱼ=2, Strassen gives seven gates independently for each block. Therefore s independent binary 2×2 matrix products have **exact unrestricted Boolean multiplicative complexity 7s**. For kⱼ=1, the four-entry outer product costs four by the same lower bound and its direct construction, so additivity also holds for mixtures of inner sizes one and two. We assert only the stated lower bound for general inner dimensions.

## The original seven-bit target

For two size-two products and joint terminal directions D=d=E₂₂, the seven outputs are the three entries away from (2,2) in each block, plus the XOR of their bottom-right entries. Their linear span contains f and G in the mixed branch. The argument there, starting with the observed seven-bit map itself, proves its cost is at least 13. In particular no twelve-gate prefix computes it. The same lower bound holds for every mixed terminal direction observable in the quotient. The proof of 14 for the full system does not require the exact optimum of a seven-bit quotient to be 13.

## Referee checks

* A masked output is not assumed free as an intermediate. The prefix supplies G by actual XOR readout: adding d times the chosen C readout cancels the terminal bit.
* The coordinate f is valid for any terminal rank: its readout coefficient is D₁₂+D₂₁+εD₂₂=0. Its offset involves only b,e.
* Each pivot narrows only the private variables. Every public assignment survives and all readouts share the same substitution. Arbitrary feedback through earlier ANDs remains legal.
* The mask is zero on the entire fiber x=0. The specialization therefore recovers F even if eliminating private bits introduced arbitrary dependence on z.
* The upper bound uses ordinary independent copies of Strassen. The lower bound covers every minimum unrestricted circuit even if the final gate contributes across many blocks. A final gate whose selected block direction is zero is handled by choosing an active block instead.

## One last mixed AND cannot rescue a separated prefix

Consider the seven-bit quotient which observes the two sets of three unmasked entries and the XOR of the two missing entries. It has the following slice property. Fix either input block to any constant and the other block's full product is recoverable from the outputs by affine readouts. The same property holds for the quotient by any mixed direction (D₁,D₂) with both components nonzero, since the projection is injective on either single four-dimensional output block.

Suppose every AND except possibly the last has operands and output local to one of the two blocks and the prefix is a disjoint union of local circuits. All prefix readouts split as a(x)+b(y), and a and b may be arbitrary affine combinations of their local nonlinear signals. Allow the last gate to mix both blocks without restriction. We show any such circuit for the quotient still costs at least fourteen gates.

Write that last gate as

    g = (a(x)+b(y))(c(x)+d(y)).

If no final output uses g, omit it. If some output uses g, then g is additively separable, because every target coordinate and every free prefix readout is additively separable. Fix x₀,y₀ and write ā(x)=a(x)+a(x₀), and likewise for b,c,d. Taking one difference in x and another in y gives the identity

    ā(x) d̄(y) = c̄(x) b̄(y)  for every x,y.

If this common table is nonzero, its factorization as a product of one-bit functions on disjoint domains is unique over F₂. Indeed its support is the Cartesian product of the two nonempty supports, whose coordinate projections recover both supports. Hence ā=c̄ and d̄=b̄. The two original gate operands differ by a constant. Their Boolean product is either the first operand or zero, both available for free.

If the common table is zero, then (a is constant or d is constant) and (c is constant or b is constant). These alternatives say that the entire gate is local to x, local to y, or one of its operands is constant. Thus in all cases the final gate is replaceable by at most one local gate or free operations. If a local function appeared through a constant combination of local wires, its constant value can be hardwired. No assumption on the degrees of the four component functions entered this argument.

We now have two disjoint local gate lists with possibly joint affine output readouts. Fix y and simplify every y-only gate to a constant. By the slice property the x-only list computes all four entries of the x product, so it has at least seven gates. Interchange x and y for the same conclusion about the y-only list. Their combined cost is at least fourteen. This rules out a superficially plausible route to a thirteen-gate circuit for the quotient. Its unrestricted complexity is still only bounded between thirteen and fourteen by this argument.
