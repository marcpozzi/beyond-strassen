import Std

/-! Integer energy rigidity behind the nine-gate, rank-drop-promise
Fourier constraint. This module checks the arithmetic and finite-sum
argument. The Fourier-coordinate and actual-circuit bridges are separate;
this module alone is not a circuit lower bound. -/
namespace BeyondStrassen.FirstTargetNineSpectrum

def energy (s : Int) : Int :=
  3 * ((s+1)*(s+1)) + ((s-1)*(s-1))

theorem energy_identity (s : Int) : energy s = 4 + 4 * (s*(s+1)) := by
  simp only [energy, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.one_mul, Int.mul_one]
  omega

theorem consecutive_product_nonneg (s : Int) : 0 ≤ s*(s+1) := by
  by_cases hs : 0 ≤ s
  · exact Int.mul_nonneg hs (by omega)
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem energy_ge_four (s : Int) : 4 ≤ energy s := by
  rw [energy_identity]
  have h := consecutive_product_nonneg s
  omega

theorem energy_eq_four_iff (s : Int) : energy s = 4 ↔ s=0 ∨ s=(-1) := by
  constructor
  · intro h
    rw [energy_identity] at h
    have hp : s*(s+1)=0 := by omega
    rcases Int.mul_eq_zero.mp hp with hs | hs
    · exact Or.inl hs
    · exact Or.inr (by omega)
  · rintro (rfl | rfl) <;> decide

theorem sum_energy_ge (shifts : List Int) :
    4 * (shifts.length : Int) ≤ (shifts.map energy).sum := by
  induction shifts with
  | nil => simp
  | cons s ss ih =>
    have hs := energy_ge_four s
    simp only [List.length_cons, List.map_cons, List.sum_cons, Int.natCast_add,
      Int.natCast_one]
    omega

/-- Parseval equality forces equality in every frequency coset. -/
theorem integer_spectrum_rigidity (shifts : List Int)
    (hparseval : (shifts.map energy).sum = 4 * (shifts.length : Int)) :
    ∀ s ∈ shifts, s=0 ∨ s=(-1) := by
  induction shifts with
  | nil => simp
  | cons s ss ih =>
    have hs := energy_ge_four s
    have ht := sum_energy_ge ss
    simp only [List.length_cons, List.map_cons, List.sum_cons, Int.natCast_add,
      Int.natCast_one] at hparseval
    have he : energy s = 4 := by omega
    have htail : (ss.map energy).sum = 4 * (ss.length : Int) := by omega
    intro t htmem
    rcases List.mem_cons.mp htmem with rfl | hm
    · exact (energy_eq_four_iff t).mp he
    · exact ih htail t hm

/-- The four normalized coefficients are either the original bent pattern
or one surviving coefficient of magnitude two. -/
theorem local_coefficient_patterns (s : Int) (h : energy s=4) :
    (s+1=1 ∧ s-1=(-1)) ∨ (s+1=0 ∧ s-1=(-2)) := by
  rcases (energy_eq_four_iff s).mp h with rfl | rfl
  · decide
  · decide

#print axioms integer_spectrum_rigidity
#print axioms local_coefficient_patterns
end BeyondStrassen.FirstTargetNineSpectrum
