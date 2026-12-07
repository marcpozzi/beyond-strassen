import Std

/-! Exact identities used by the one-hidden-product promise normal form.
The polynomial coefficient-space lemma is not asserted in this file. -/
namespace BeyondStrassen.PairPromiseSingleHiddenIdentity

structure Gate where
  p : Bool
  r : Bool
  alpha : Bool
  beta : Bool

def value (h : Bool) (g : Gate) : Bool :=
  xor g.p (g.alpha && h) && xor g.r (g.beta && h)

def correction (g : Gate) : Bool :=
  xor (g.alpha && g.r) (xor (g.beta && g.p) (g.alpha && g.beta))

def total (f : Gate → Bool) : List Gate → Bool
  | [] => false
  | g :: gs => xor (f g) (total f gs)

theorem gate_swap (h d : Bool) (g : Gate) :
    xor (value h g) (value d g) = (xor h d && correction g) := by
  rcases g with ⟨p,r,a,b⟩
  cases h <;> cases d <;> cases p <;> cases r <;> cases a <;> cases b <;> rfl

private theorem xor_shuffle (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem sum_swap (h d : Bool) (gs : List Gate) :
    xor (total (value h) gs) (total (value d) gs) =
      (xor h d && total correction gs) := by
  induction gs with
  | nil => cases h <;> cases d <;> rfl
  | cons g gs ih =>
    simp only [total]
    rw [xor_shuffle, gate_swap, ih, Bool.and_xor_distrib_left]

theorem readout_replace (h d epsilon free : Bool) (gs : List Gate)
    (hc : (xor h d && total correction gs) = xor (epsilon && h) free) :
    total (value h) gs = xor (total (value d) gs) (xor (epsilon && h) free) := by
  have hs := sum_swap h d gs
  rw [hc] at hs
  generalize total (value h) gs = a at hs ⊢
  generalize total (value d) gs = b at hs ⊢
  generalize xor (epsilon && h) free = c at hs ⊢
  cases a <;> cases b <;> cases c <;> first | rfl | cases hs

#print axioms gate_swap
#print axioms sum_swap
#print axioms readout_replace
end BeyondStrassen.PairPromiseSingleHiddenIdentity
