import Std

/-! Kernel-producing normalization of Boolean polynomials.  This uses only
ordinary rewrite proofs; there is no trusted solver or native computation. -/
namespace BeyondStrassen.BooleanPolynomialNormalize

theorem not_eq_xor_true (a : Bool) : (!a) = xor a true := by cases a <;> rfl
theorem xor_cancel_left (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl
theorem and_repeat_left (a b : Bool) : (a && (a && b)) = (a && b) := by
  cases a <;> cases b <;> rfl

macro "bool_polynomial" : tactic => `(tactic|
  simp only [not_eq_xor_true, Bool.and_xor_distrib_left,
    Bool.and_xor_distrib_right, Bool.and_assoc, Bool.and_comm,
    Bool.and_left_comm, Bool.and_self, and_repeat_left,
    Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
    Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm,
    Bool.xor_self, xor_cancel_left, Bool.false_xor, Bool.xor_false])

-- These checks cover expansion, cancellation, complements, and mixed notation.
example (a b c : Bool) : xor (a && xor b c) (a && b) = (a && c) := by
  bool_polynomial
example (a b c : Bool) : xor (xor a b) (xor c (xor a b)) = c := by
  bool_polynomial
example (a b : Bool) : (a && !b) = xor a (a && b) := by
  bool_polynomial
example (a b c : Bool) : (((a != b) != a) && c) = (b && c) := by
  bool_polynomial

#print axioms xor_cancel_left
end BeyondStrassen.BooleanPolynomialNormalize
