import Std

/-! A generic cancellation identity for the scalar-surplus example.
This certifies the semantic identity, not a two-output lower bound.
The list contains the values of (c_i,d_i) at one arbitrary input assignment. -/
namespace BeyondStrassen.QuadraticScalarSurplusIdentity

def sumLeft : List (Bool × Bool) → Bool
  | [] => false
  | (c, _) :: ps => xor c (sumLeft ps)

def sumRight : List (Bool × Bool) → Bool
  | [] => false
  | (_, d) :: ps => xor d (sumRight ps)

def diagonal : List (Bool × Bool) → Bool
  | [] => false
  | (c, d) :: ps => xor (c && d) (diagonal ps)

def hiddenSum (g : Bool) : List (Bool × Bool) → Bool
  | [] => false
  | (c, d) :: ps => xor (c && xor g d) (hiddenSum g ps)

/-- Every hidden cubic contribution has the same factor g. -/
theorem hidden_sum_identity (g : Bool) (ps : List (Bool × Bool)) :
    hiddenSum g ps = xor (diagonal ps) (g && sumLeft ps) := by
  induction ps with
  | nil => cases g <;> rfl
  | cons p ps ih =>
    obtain ⟨c, d⟩ := p
    simp only [hiddenSum, diagonal, sumLeft, ih]
    generalize diagonal ps = u
    generalize sumLeft ps = v
    cases g <;> cases c <;> cases d <;> cases u <;> cases v <;> rfl

/-- The final product cancels the common-factor contributions. -/
theorem return_identity (g : Bool) (ps : List (Bool × Bool)) :
    xor (hiddenSum g ps) (sumLeft ps && xor g (sumRight ps)) =
      xor (diagonal ps) (sumLeft ps && sumRight ps) := by
  rw [hidden_sum_identity]
  generalize diagonal ps = u
  generalize sumLeft ps = v
  generalize sumRight ps = w
  cases g <;> cases u <;> cases v <;> cases w <;> rfl

/-- The output of the t+2-gate circuit is the stated quadratic expression.
Use g=a&&b; hiddenSum contains the t products c_i&&(g xor d_i),
and the remaining product is sumLeft&&(g xor sumRight). -/
theorem circuit_identity (a b : Bool) (ps : List (Bool × Bool)) :
    xor (a && b)
      (xor (hiddenSum (a && b) ps)
        (sumLeft ps && xor (a && b) (sumRight ps))) =
    xor (a && b) (xor (diagonal ps) (sumLeft ps && sumRight ps)) := by
  rw [return_identity]

#print axioms hidden_sum_identity
#print axioms return_identity
#print axioms circuit_identity
end BeyondStrassen.QuadraticScalarSurplusIdentity
