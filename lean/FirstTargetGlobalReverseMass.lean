import Std.Tactic

/-! Exact formal reverse phase-expansion mass. This module proves its maximum
and the equality case. It does not assert a circuit-to-phase bridge or a new
18-gate lower bound. -/
namespace BeyondStrassen.FirstTargetGlobalReverseMass

def Mask : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Mask n

def zero : (n : Nat) → Mask n
  | 0 => ()
  | n+1 => (false, zero n)

def ones : (n : Nat) → Mask n
  | 0 => ()
  | n+1 => (true, ones n)

def add : (n : Nat) → Mask n → Mask n → Mask n
  | 0, _, _ => ()
  | n+1, (a,as), (b,bs) => (Bool.xor a b, add n as bs)

theorem add_zero (n : Nat) (m : Mask n) : add n m (zero n) = m := by
  induction n with
  | zero => cases m; rfl
  | succ n ih =>
    rcases m with ⟨b,m⟩
    simp only [add,zero,Bool.xor_false,ih]
    rfl

theorem add_eq_left_iff (n : Nat) (m u : Mask n) :
    add n m u = m ↔ u = zero n := by
  induction n with
  | zero => cases m; cases u; simp [add,zero]
  | succ n ih =>
    rcases m with ⟨b,m⟩
    rcases u with ⟨c,u⟩
    change ((Bool.xor b c, add n m u) : Bool × Mask n) = (b,m) ↔
      ((c,u) : Bool × Mask n) = (false,zero n)
    cases b <;> cases c <;> simp [Prod.mk.injEq,ih]

inductive Shape : Nat → Type
  | nil : Shape 0
  | snoc {n : Nat} : Shape n → Mask n → Mask n → Shape (n+1)

def NoFeedback : {n : Nat} → Shape n → Prop
  | _, .nil => True
  | n+1, .snoc old u v => NoFeedback old ∧ u = zero n ∧ v = zero n

/-- This integer is `2^n` times the absolute mass of the unmerged expansion.
The head bit is the coefficient of the latest paid wire. -/
def mass : {n : Nat} → Shape n → Mask n → Nat
  | _, .nil, _ => 1
  | n+1, .snoc old u v, (c,m) =>
    if c then
      mass old m + mass old (add n m u) + mass old (add n m v) +
        mass old (add n (add n m u) v)
    else 2 * mass old m

theorem mass_le {n : Nat} (s : Shape n) (m : Mask n) :
    mass s m ≤ 4^n := by
  induction s with
  | nil => simp [mass]
  | @snoc n old u v ih =>
    rcases m with ⟨c,m⟩
    have h0 := ih m
    have h1 := ih (add n m u)
    have h2 := ih (add n m v)
    have h3 := ih (add n (add n m u) v)
    cases c with
    | false =>
      change 2 * mass old m ≤ 4^(n+1)
      rw [Nat.pow_succ]
      omega
    | true =>
      change mass old m + mass old (add n m u) + mass old (add n m v) +
        mass old (add n (add n m u) v) ≤ 4^(n+1)
      rw [Nat.pow_succ]
      omega

theorem mass_eq_max_iff {n : Nat} (s : Shape n) (m : Mask n) :
    mass s m = 4^n ↔ NoFeedback s ∧ m = ones n := by
  induction s with
  | nil => cases m; constructor <;> intro h
           · exact ⟨True.intro,rfl⟩
           · rfl
  | @snoc n old u v ih =>
    rcases m with ⟨c,m⟩
    have h0 := mass_le old m
    have h1 := mass_le old (add n m u)
    have h2 := mass_le old (add n m v)
    have h3 := mass_le old (add n (add n m u) v)
    have hp : 0 < 4^n := Nat.pow_pos (by decide)
    cases c with
    | false =>
      change 2 * mass old m = 4^(n+1) ↔ _
      rw [Nat.pow_succ]
      constructor
      · intro h
        omega
      · rintro ⟨_,h⟩
        have hh := congrArg Prod.fst h
        cases hh
    | true =>
      constructor
      · intro h
        change mass old m + mass old (add n m u) + mass old (add n m v) +
          mass old (add n (add n m u) v) = 4^(n+1) at h
        rw [Nat.pow_succ] at h
        have e0 : mass old m = 4^n := by omega
        have e1 : mass old (add n m u) = 4^n := by omega
        have e2 : mass old (add n m v) = 4^n := by omega
        obtain ⟨hn,hm⟩ := (ih m).mp e0
        have hu := (ih (add n m u)).mp e1
        have hv := (ih (add n m v)).mp e2
        have eu : u = zero n := (add_eq_left_iff n m u).mp (hu.2.trans hm.symm)
        have ev : v = zero n := (add_eq_left_iff n m v).mp (hv.2.trans hm.symm)
        exact ⟨⟨hn,eu,ev⟩,congrArg (fun x => (true,x)) hm⟩
      · rintro ⟨⟨hn,hu,hv⟩,hm⟩
        have em : m = ones n := congrArg Prod.snd hm
        have e0 := (ih m).mpr ⟨hn,em⟩
        subst u
        subst v
        change mass old m + mass old (add n m (zero n)) + mass old (add n m (zero n)) +
          mass old (add n (add n m (zero n)) (zero n)) = 4^(n+1)
        simp only [add_zero,Nat.pow_succ,e0]
        omega

#print axioms mass_le
#print axioms mass_eq_max_iff
end BeyondStrassen.FirstTargetGlobalReverseMass
