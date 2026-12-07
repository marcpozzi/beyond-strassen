import Restriction
/-! Boolean algebra used in the normalized suffix search and the local
one-quadratic-gate argument. This does not formalize coefficient extraction
from quadraticity and does not exclude a four-gate interacting suffix. -/
namespace BeyondStrassen.PairInteractingSuffixNormalization
open Restriction

def scaled {X : Type} (c : Bool) (f : Signal X) : Signal X :=
  fun x => c && f x

theorem strip_constants {X : Type} (a b : Signal X) (c d : Bool) :
    mul (plus a (fun _ => c)) (plus b (fun _ => d)) =
      plus (mul a b) (plus (scaled c b)
        (plus (scaled d a) (fun _ => c && d))) := by
  funext x
  cases c <;> cases d <;> cases ha : a x <;> cases hb : b x <;>
    simp [mul,plus,scaled,ha,hb]

theorem operand_plane_rebase {X : Type} (a b : Signal X) :
    mul a (plus a b) = plus (mul a b) a := by
  funext x
  cases ha : a x <;> cases hb : b x <;> simp [mul,plus,ha,hb]

/-- The vanishing quartic cross coefficients force two nonzero Boolean
oracle-coefficient vectors to agree. The index i witnesses that c is nonzero. -/
theorem dependent_oracle_vectors {I : Type} (c d : I → Bool)
    (h : ∀ i j, xor (c i && d j) (c j && d i) = false)
    (i : I) (hi : c i = true) :
    (∀ j, d j = false) ∨ c = d := by
  cases hd : d i with
  | false =>
    left
    intro j
    have hj := h i j
    simpa [hi,hd] using hj
  | true =>
    right
    funext j
    have hj := h i j
    cases hcj : c j <;> cases hdj : d j <;> simp_all

/-- Within one independent factor pair, the apparent cubic term is free. -/
theorem diagonal_oracle_absorption {X : Type} (x y : Signal X) (a b : Bool) :
    mul (plus (scaled a x) (scaled b y)) (mul x y) =
      scaled (xor a b) (mul x y) := by
  funext z
  cases a <;> cases b <;> cases hx : x z <;> cases hy : y z <;>
    simp [mul,plus,scaled,hx,hy]

def sumSignals {X : Type} : List (Signal X) → Signal X
  | [] => fun _ => false
  | q :: qs => plus q (sumSignals qs)

private theorem distribute {X : Type} (a b c : Signal X) :
    mul a (plus b c) = plus (mul a b) (mul a c) := by
  funext x
  cases ha : a x <;> cases hb : b x <;> cases hc : c x <;>
    simp [mul,plus,ha,hb,hc]

/-- Absorption for each selected oracle combines without additional products. -/
theorem absorb_oracle_sum {X : Type} (a : Signal X)
    (qs : List (Bool × Signal X))
    (h : ∀ t ∈ qs, mul a t.2 = scaled t.1 t.2) :
    mul a (sumSignals (qs.map Prod.snd)) =
      sumSignals (qs.map (fun t => scaled t.1 t.2)) := by
  induction qs with
  | nil => funext x; simp [sumSignals,mul]
  | cons t ts ih =>
    simp only [List.map_cons,sumSignals]
    rw [distribute,h t (List.mem_cons_self)]
    rw [ih (fun z hz => h z (List.mem_cons_of_mem t hz))]

/-- If the two oracle coefficient vectors agree, one operand becomes raw
under rebasing. The residual oracle contribution is the separate premise h. -/
theorem shared_oracle_normal_form {X : Type} (a b q r : Signal X)
    (h : mul (plus a b) q = r) :
    mul (plus a q) (plus b q) =
      plus (mul (plus a b) b) (plus r (plus b q)) := by
  rw [← h]
  funext x
  cases ha : a x <;> cases hb : b x <;> cases hq : q x <;>
    simp [mul,plus,ha,hb,hq]

#print axioms strip_constants
#print axioms operand_plane_rebase
#print axioms dependent_oracle_vectors
#print axioms diagonal_oracle_absorption
#print axioms absorb_oracle_sum
#print axioms shared_oracle_normal_form
end BeyondStrassen.PairInteractingSuffixNormalization
