# Sharing exactly one matrix entry still costs fourteen gates

Let the left matrices be A and A′, with independent coordinates except for a single shared entry. The two right matrices B,C have independent coordinates disjoint from the left inputs. Then the unrestricted Boolean multiplicative complexity of (AB,A′C) is exactly **14**. More generally, the same result holds when the only relation on A,A′ is a rank-one linear observation of A−A′ equal to zero. Row and column changes place any nonzero rank-one coefficient at the bottom-right entry. Reparameterizing the right inputs and output rows realizes these changes at zero cost. The upper bound uses two independent Strassen circuits.

## Recurrence giving a finite lower bound

The outputs span a space of eight Boolean quadratic forms. For any subspace S of their coefficient masks, write MC(S) for the cost of computing a basis of S. All bases are equivalent by free XORs. The following inequalities apply to arbitrary sequential circuits, including nonlinear intermediate gates. They concern forms as functions on bits.

1. For nonzero S, MC(S) ≥ 1 + min MC(H) over hyperplanes H of S. In a minimum circuit the last paid signal occurs in at least one basis output with a nonzero readout coefficient. Its readout coefficients on a fixed basis extend linearly to S. Their kernel is a hyperplane computed from the prefix. No nonzero S in this model is affine, as the eight coordinates stay nonzero and independent modulo affine even on A′=A.

2. Fix any hyperplane H of S and f ∈ S outside H. For a form g, let B_g be its alternating polar form. Let V be the intersection of the radicals of B_g over g ∈ H, and V₀ its counterpart for g ∈ S. Put

       δ = dim V − dim V₀ − rank(B_f restricted to V × V)/2.

   Then MC(S) ≥ MC(H) + δ.

For the second inequality, the restriction of B_f to V/V₀ has an isotropic subspace of dimension δ. Indeed an alternating form of rank 2r splits into r symplectic pairs and radical directions; take one vector per pair and all radical directions. Lift that subspace to a complement of V₀ inside V to obtain δ independent private directions W, with B_f(W,W)=0 and W ∩ V₀ = 0.

Make the directions W the last δ coordinates by a free linear change of inputs. The forms in H have constant first differences along W, so they are independent of the private bits up to removable affine terms. The form f is affine in those bits, with coefficients that are independent linear functions of the public bits modulo constants. In fact if a private direction gave a constant coefficient, its pairing with all public directions would vanish; its pairing with all private directions already vanishes. It would lie in V₀. Subtract the affine terms from H at the readouts for free. In a circuit for these corrected outputs and f, consider the first AND with an operand involving a private bit. Such an AND exists while a private bit remains, since otherwise f would have only constant coefficients on the private bits. Earlier ANDs depend only on public inputs. Thus the chosen operand is a nonzero linear combination of the private bits plus a function of the public inputs. Take that linear combination as one new private coordinate, and set it equal to the public function. This public function is already an affine combination of available inputs and earlier wires. Substituting it into later gates and readouts costs no gate and introduces no circular dependence. The operand becomes zero and its AND disappears. The other private coordinates remain free. Their coefficients in f remain independent modulo constants under the private change of basis and deletion, although the purely public part of f may change. The corrected outputs of H keep their original values for every public input. Repeat until all δ bits have been eliminated. The residual circuit computes the corrected H on the public coordinates; extending by the original free affine terms realizes H on all inputs. This proves the inequality. The argument makes no assumption on the degrees of intermediate gates.

## Computation

Use a basis of L = span(1,2,4) in row-major four-bit masking for A′−A. Thus the unrestricted source coordinates are the four bits of A, the three difference coefficients, then the four bits each of B,C. The generators naturally have bilinear matrices M over seven left and eight right bits. For each H the joint polar radical splits into a left kernel and a right kernel. For the added form f the polar rank restricted to these two kernels is twice the rank of the cross matrix. The checker can therefore use bit operations on two small binary matrices. In particular δ equals the two kernel dimension losses from H to S minus this cross rank. The scalar mask chosen outside H is arbitrary, since H vanishes under polar pairing on V.

The search memoizes the best lower bound given by rules 1 and 2 down to the empty space. It visits all 417,199 subspaces of the eight-dimensional observation space. For the shared-entry instance, all 255 terminal hyperplanes have certified lower bound 13, giving 14 for the full target. Each certificate elimination row names a previously certified child H; each cut row uses all hyperplanes of S. The JSON contains only nodes needed by the proof.

    c++ -std=c++17 -O3 experiments/share_lower_dp.cpp -o /tmp/share-lower
    /tmp/share-lower --certificate /tmp/share-lower.json 1 2 4

As a cross-check, passing the single generator `0` makes A′ equal to A, with one unused difference bit. The same recurrence certifies 12 on all 255 hyperplanes and 13 for the full pair of outputs. Restriction to A′=A transfers this lower bound to every linear difference space L.

**Scope.** A shared linear observation with an invertible coefficient matrix is equivalent to sharing the trace. Its difference plane is the three-dimensional span of 9,2,4. In that case this same lower-bound search reaches thirteen. It does not decide between thirteen and fourteen. In each of the five types of two-dimensional difference plane the search also stops at thirteen. Before a matching construction any such lower bound is one-sided. No historical-priority claim follows from these calculations.
