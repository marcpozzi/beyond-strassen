# A six-variable audit of the quadratic-pair proof step

This note distinguishes a false intermediate inference from the stronger
statement it was used to prove. **No counterexample to unrestricted two-output
quadraticization has been established here.** The counterexample below does
show that the available private-variable argument cannot be copied into Lean
as written.

On six Boolean variables, let

    f1 = x0*x3 + x1*x4 + x2*x5,
    f2 = x0*x5 + x1*x3 + x1*x5 + x2*x4,
    g  = x0*x3.

Addition is XOR. The alternating polar ranks of f1, f2, and f1+f2 are all six.
Their three scalar one-level costs are therefore three each. Every active
product in a two-output one-level circuit appears in exactly two of the three
nonzero output combinations, giving `2k >= 9`, hence `k >=5`.

Five products attain this:

    p0 = x0*x3
    p1 = x1*x4
    p2 = x2*x5
    p3 = (x0+x1)*(x3+x5)
    p4 = x2*x4
    f1 = p0+p1+p2
    f2 = p0+p3+p4.

Thus the level-one pair complexity is exactly five, so the displayed shared
product is part of an optimal shared decomposition. This contradicts the
upper bound `floor(3n/4)` at n=6 as rendered in the [available OCR of
Mirwald–Schnorr, Theorem 4.5](https://www.academia.edu/122036468/The_multiplicative_complexity_of_quadratic_boolean_forms).
An image of the original formula would be needed to exclude a rounding-symbol
OCR error. The support counterexample below does not depend on that symbol.

Let D(f) be the row space of the polar matrix. The shared product g has
rank two. Both remainders `r1=f1+g` and `r2=f2+g` have rank four. Explicitly,

    D(g)  = span(x0,x3),
    D(r1) = span(x1,x2,x4,x5),
    D(r2) = span(x0+x1,x2,x4,x3+x5).

Consequently D(g) intersects each remainder support trivially, but
`D(r1)+D(r2)` is the entire six-dimensional dual input space. In particular,
D(g) is contained in their joint support. Independent coordinates for g and
each remainder separately do not give coordinates making g independent of
both remainders simultaneously.

The elimination argument in the available text of Theorem 4.6 requires
substitution along input coordinates that leave an original output and g
unchanged. Here both original outputs have nonsingular polar forms: every
nonzero input direction has a nonconstant derivative. Hence neither original
output has any nonzero private input direction, in any invertible linear
coordinate system. The stated support argument cannot supply one. Choosing a different optimal
shared product does not fix this: each original output remains nondegenerate,
while the proposed elimination still requires a nonzero private direction.

`pair_theorem_audit.py` checks the five-gate identities on all 64 assignments,
computes the polar matrices by literal evaluation, checks all support
relations, and tests all 63 nonzero directions for each original output. Its
receipt is `certificates/pair-theorem-audit.json`.

These findings prevent treating this proof step as a ready-to-formalize
lemma. They do not decide the unrestricted complexity of this pair or the
18-variable pair needed for the matrix lower bound. An alternative proof of
the two-output theorem, or a direct unrestricted lower bound for the specific
pair, remains necessary.

The same obstruction is now checked in
`lean/QuadraticPairLowerAudit.lean`. Its theorems prove nondegeneracy of all
three pencil members, the five-product identities, polar-kernel sizes,
identification of the displayed dual spaces with the actual polar images,
separate disjointness, failure of joint disjointness, and absence of private
input directions. The finite proofs use kernel `decide`; no native decision
procedure or additional axiom is used. The module's axioms are contained in
`propext`, `Quot.sound`, and `Classical.choice`.

The Python receipt reproduces exactly and pins both the Python and Lean source
hashes. Mutation checks reject replacing the shared product by `x0*x4` and
reject adding `x0*x4` to the second output.

## A narrower alternative still requiring proof

Full depth-one conversion is stronger than necessary. It would suffice to
prove that an unrestricted k-gate circuit for two quadratic outputs f,g
satisfies

    MC(f) + MC(g) + MC(f+g) <= 2k.

For the target pair, the three kernel-checked scalar lower bounds of nine
would then give 27<=2k. This inequality has not been proved here.

A potential based only on the quadratic parts of intermediate wires is
insufficient. With four inputs a,b,c,d, two gates

    g1 = (a+b)*(c+d),
    g2 = g1*(a+c)

have quadratic parts g1 and ad+bc; their XOR has quadratic part ac+bd.
The three half-ranks sum to 1+2+2=5, exceeding twice the gate count, four.
The second gate also has cubic part acd+abc+abd+bcd. Any valid argument
must account for the cancellation of these higher-degree terms when the
final outputs are quadratic. Last-gate cuts and scalar promise bounds alone
do not establish the required sum inequality.

## Bounded unrestricted four-gate falsification test

`pair_theorem_sat_audit.py` encodes all 64 input assignments of this pair.
Every gate operand may use a constant, every original input, and every earlier
gate, with fixed XOR coefficients. Both outputs have arbitrary free affine
readouts. The sole symmetry break orders the operands of each AND; swapping
them preserves the circuit exactly. No degree or depth restriction is imposed.

The four-gate instance had 4,891 variables and 17,797 clauses. CaDiCaL 2.1.2
returned **UNKNOWN at its 90-second time limit**. No counterexample was found,
and no unsatisfiability claim follows. This is an exploratory test, not a Lean
proof. As controls, the fixed five-gate construction returned SAT and its
recovered circuit was independently evaluated on all 64 inputs; the zero-gate
purely affine instance returned UNSAT.

The receipts `certificates/pair-theorem-sat-four.json`,
`pair-theorem-sat-positive.json`, and `pair-theorem-sat-affine.json` record the
statuses and source/CNF hashes. The positive receipt includes the verified
circuit. A run can be reproduced with:

```sh
python3 experiments/pair_theorem_sat_audit.py --gates 4 --seconds 90 --prefix /private/tmp/pair-theorem-sat-four
```
