# Exactly which single preprocessing ANDs support three gates per column?

Fix binary 2×2 matrices A and A′ with A′−A ranging freely over a linear subspace L, and independent right matrices B,C. The following result concerns an architecture: one common two-input AND H, followed by separate column circuits. Each column circuit may read H and every raw input, retain arbitrary nonlinear intermediate signals, and use arbitrary affine readouts. Different column circuits share only H and their raw inputs. Within this architecture a 13-gate algorithm exists **if and only if** L can be carried into the off-diagonal plane by invertible left and right matrix transformations. The unrestricted 13-gate upper bound on these spaces follows from the explicit shared-diagonal circuit. The converse here pertains to the stated architecture.

## Why testing 35 preprocessing bits suffices

Project all independent input coordinates onto a chosen column's six bits (its left matrix and its own right vector). This projection is a linear surjection. If either affine operand of H varies along its kernel, the surjection has an affine section on which the operand is zero. To construct the section, start with a linear right inverse and add a suitable scalar multiple of a fixed kernel vector that flips the operand. Substitution now makes H constant, while every assignment of the six retained bits still occurs. The best circuit for an unrestricted 2×2 matrix times one vector costs four ANDs; for a direct lower bound, eliminate the two entries of the top row as private bits of its dot product, preserving the bottom dot product of cost two. Thus such a column would need at least four further gates.

Even when H is useful, every column needs at least three further gates. Otherwise restricting to an arbitrary affine section gives a circuit with at most three *total* gates on six bits. With four columns and thirteen gates, all four engines therefore have exactly three. Both operands of H must descend to every column's six bits. The intersection eliminates every right-vector variable and retains precisely the linear forms of A which vanish on L. Indeed the same form must be expressible using A′=A+δ with no δ dependence. All other raw inputs accessible to a single column engine may now be specialized by a free affine section.

Constants in the operands and changes of basis of the two operand normals alter H only by a free affine signal. A dependent pair makes H affine and cannot work. Consequently there are just 35 relevant choices, the 2-planes in the dual of the four matrix bits. A nonzero mask here is regarded as a 2×2 matrix of coefficients in row-major order.

## Exact test

For each plane with basis p,q enumerate all 64 assignments of matrix entries and the right vector. The shared signal is h=p(A)q(A). Start with S spanned by the constant one, the six input bits and h. Its dimension is eight. The span W₀ of S and the two target dot products has dimension ten. A circuit with three additional gates may visit at most one new direction modulo W₀.

Compute the reachable closure of S in W₀ by adjoining only genuine products of reachable signals that belong to W₀. Every circuit remaining inside W₀ lies in the closure by induction. If it exits W₀ for the first time, its first exiting product is made from the closure. Enumerate all distinct nonzero remainders d of these products modulo W₀; for each, compute the closure inside W₀+span(d). A full target is reachable exactly when it lies in at least one such closure or in the original closure. Indeed every admitted independent product consumes one gate, and the full envelope is only three dimensions above the initial S. Neither the normalizing output directions nor their coset representatives are given to the circuit.

The default product-extension test solves, for each left operand u, the linear equations imposing uv ∈ W on its right operand v. It then explicitly tests a basis of that kernel for a nonzero extension modulo the current S. The alternate mode enumerates literal pairs of reachable truth tables, with exact set membership in W and S. It skips the complemented copies of operands because they change the product by free signals already in S. Both methods operate on Boolean truth tables, including all nonlinear intermediate functions.

| Number of invertible masks in the three nonzero elements of the plane | Planes | Feasible |
|---:|---:|---:|
| 0 | 6 | 0 |
| 1 | 18 | 18 |
| 2 | 9 | 0 |
| 3 | 2 | 0 |

All feasible planes are equivalent to span(E₁₁,E₂₂). Indeed the other two nonzero masks have rank one and their sum has rank two. Their left factors are independent, as are their right factors. Independent basis changes carry them to E₁₁,E₂₂. Their common annihilator is the off-diagonal plane. This proves the architectural converse and also gives the explicit construction for every successful class. All fifteen lines and eighteen of the thirty-five two-dimensional perturbation spaces have this architecture. The other seventeen planes and all larger variation spaces cannot use this architecture at cost thirteen. This argument leaves open circuits with more general reuse across columns.

## A nonlinear sharing promise

Even the two diagonal bits need not match between matrices. For column (u,v) of any right operand and left matrix (a,b;c,d), use H=ad and three gates:
- Compute S=(a+v)(d+u)+H.
- Output S+(b+d+u)v and S+(a+c+v)u.

Consequently any number g of independent right matrices paired with left matrices whose products of diagonal entries all agree can be handled in exactly 6g+1 gates on the promised domain. The upper bound uses a single H across all 2g columns. Since the promise permits all left matrices to coincide and to range over every binary matrix, its lower bound is the unrestricted cost 3(2g)+1 of a 2×2 by 2×(2g) shared multiplication, by [Obuchi, Theorem G and matching construction](https://doi.org/10.5281/zenodo.24783207). At g=2 the promise includes 160 of 256 ordered pairs of left matrices (12²+4²=160), compared with 64 pairs if the two diagonal bits themselves must agree. Promised-domain cost charges the circuit for producing the outputs, with no requirement to recognize the promise. This is a separate claim from linear difference-space classification.

## Reproduce

~~~sh
c++ -std=c++17 -O3 experiments/share_alt_pregate.cpp -o /tmp/share-pregate
/tmp/share-pregate > /tmp/share-fast.txt
/tmp/share-pregate --literal > /tmp/share-literal.txt
diff -u certificates/share_alt_pregates.txt /tmp/share-fast.txt
diff -u /tmp/share-fast.txt /tmp/share-literal.txt
~~~
