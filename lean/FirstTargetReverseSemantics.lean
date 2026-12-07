import FirstTargetGlobalReverseMass
import CompatibleGlobalDualNorm
import BooleanPolynomialNormalize

/-! Actual Boolean realizations of the reverse-expansion shape, with free
initial affine offsets. The expansion mass bounds every GateFunctional.
The equality case is semantic and forces no paid-wire feedback.

Every Restriction.Program is mapped into this indexed representation without
changing its gate count. No gate lower bound is claimed.
-/
set_option maxHeartbeats 5000000
namespace BeyondStrassen.FirstTargetReverseSemantics
open Restriction CompatibleGlobalDualNorm FirstTargetGlobalReverseMass
open BooleanPolynomialNormalize

local instance : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

inductive Realization {X : Type} (B : Family X) : {n : Nat} → Shape n → Type where
  | nil : Realization B .nil
  | snoc {n : Nat} {s : Shape n} (u v : Mask n) (old : Realization B s)
      (a b : Signal X) (ha : Aff B a) (hb : Aff B b) :
      Realization B (.snoc s u v)

def eval {X : Type} {B : Family X} : {n : Nat} → {s : Shape n} →
    Realization B s → Mask n → Signal X
  | _, _, .nil, _ => fun _ => false
  | _, _, .snoc u v old a b _ _, (c,m) =>
    plus (scale c (mul (plus a (eval old u)) (plus b (eval old v)))) (eval old m)

theorem eval_add {X : Type} {B : Family X} {n : Nat} {s : Shape n}
    (r : Realization B s) (m w : Mask n) :
    eval r (add n m w) = plus (eval r m) (eval r w) := by
  induction r with
  | nil => cases m; cases w; rfl
  | @snoc n s u v old a b ha hb ih =>
    rcases m with ⟨c,m⟩
    rcases w with ⟨d,w⟩
    funext x
    simp only [add, eval, ih, plus, scale, Bool.and_xor_distrib_right]
    ac_rfl

private theorem decoder_add {X : Type} {B : Family X} {n : Nat} {s : Shape n}
    (r : Realization B s) (a b : Signal X) (m u : Mask n) :
    plus (plus a (eval r m)) (plus b (eval r u)) =
      plus (plus a b) (eval r (add n m u)) := by
  rw [eval_add]
  funext x
  simp only [plus]
  ac_rfl

theorem eval_zero {X : Type} {B : Family X} {n : Nat} {s : Shape n}
    (r : Realization B s) : eval r (zero n) = (fun _ => false) := by
  induction r with
  | nil => rfl
  | @snoc n s u v old a b ha hb ih =>
    funext x
    simp [zero, eval, ih, plus, scale]

def Represents {X : Type} {B : Family X} {n : Nat} {s : Shape n}
    (r : Realization B s) (C : Family X) : Prop :=
  ∀ f, C f → ∃ a m, Aff B a ∧ f = plus a (eval r m)

theorem represents_aff {X : Type} {B C : Family X} {n : Nat} {s : Shape n}
    (r : Realization B s) (hC : Represents r C)
    {f : Signal X} (hf : Aff C f) : ∃ a m, Aff B a ∧ f = plus a (eval r m) := by
  induction hf with
  | base f h => exact hC f h
  | konst c =>
    refine ⟨fun _ => c, zero n, .konst c, ?_⟩
    rw [eval_zero]
    funext x
    simp [plus]
  | @add u v _ _ ihu ihv =>
    obtain ⟨a,m,ha,rfl⟩ := ihu
    obtain ⟨b,w,hb,rfl⟩ := ihv
    exact ⟨plus a b, add n m w, .add ha hb, decoder_add r a b m w⟩

private theorem program_realization_from {X : Type} {B C T : Family X} {k : Nat}
    (prog : Program k C T) :
    ∀ {n : Nat} {s : Shape n} (r : Realization B s), Represents r C →
      ∃ (N : Nat) (s' : Shape N) (r' : Realization B s'),
        N = n+k ∧ Represents r' T := by
  induction prog with
  | done dec =>
    intro n s r hC
    exact ⟨n,s,r,by omega,fun f hf => represents_aff r hC (dec f hf)⟩
  | @gate k C T U V hu hv tail ih =>
    intro n s r hC
    obtain ⟨a,mu,ha,eU⟩ := represents_aff r hC hu
    obtain ⟨b,mv,hb,eV⟩ := represents_aff r hC hv
    let rnext := Realization.snoc mu mv r a b ha hb
    have hnext : Represents rnext (addWire C (mul U V)) := by
      rintro f (hf | rfl)
      · obtain ⟨c,m,hc,ef⟩ := hC f hf
        refine ⟨c,(false,m),hc,?_⟩
        rw [ef]
        funext x
        simp [rnext, eval, plus, scale]
      · refine ⟨fun _ => false,(true,zero n),.konst false,?_⟩
        rw [eU,eV]
        funext x
        simp [rnext, eval, eval_zero, plus, scale]
    obtain ⟨N,s',r',hN,hT⟩ := ih rnext hnext
    exact ⟨N,s',r',by omega,hT⟩

/-- Every unrestricted Program has an actual indexed realization of exactly
the same length, with all its output decoders represented. -/
theorem program_has_realization {X : Type} {B T : Family X} {k : Nat}
    (prog : Program k B T) :
    ∃ (s : Shape k) (r : Realization B s), Represents r T := by
  have hB : Represents (Realization.nil : Realization B .nil) B := by
    intro f hf
    refine ⟨f,(),.base f hf,?_⟩
    funext x
    simp [eval,plus]
  obtain ⟨N,s,r,hN,hT⟩ := program_realization_from prog .nil hB
  simp only [Nat.zero_add] at hN
  subst N
  exact ⟨s,r,hT⟩

/-- The mass counts unmerged reverse paths, so cancellation between paths is
allowed and can only strengthen this upper bound. -/
theorem realization_bound {X : Type} {B : Family X} {n : Nat} {s : Shape n}
    (r : Realization B s) {phi : Signal X → Int} (hphi : GateFunctional phi)
    (M : Int) (hbound : ∀ f, Aff B f → -M ≤ phi f ∧ phi f ≤ M)
    (base : Signal X) (hbase : Aff B base) (m : Mask n) :
    -((mass s m : Int)*M) ≤ (2^n : Int)*phi (plus base (eval r m)) ∧
    (2^n : Int)*phi (plus base (eval r m)) ≤ (mass s m : Int)*M := by
  induction r generalizing base with
  | nil =>
    cases m
    have he : plus base (fun _ => false) = base := by funext x; simp [plus]
    simpa only [eval, mass, Int.natCast_one, Int.pow_zero, Int.one_mul, he]
      using hbound base hbase
  | @snoc n s u v old a b ha hb ih =>
    rcases m with ⟨c,m⟩
    have h0 := ih base hbase m
    cases c with
    | false =>
      have he : plus base (eval (.snoc u v old a b ha hb) (false,m)) =
          plus base (eval old m) := by funext x; simp [eval, plus, scale]
      rw [he]
      change -(((2 * mass s m : Nat) : Int)*M) ≤ _ ∧
        _ ≤ ((2 * mass s m : Nat) : Int)*M
      simp only [Int.natCast_mul, Int.pow_succ, Int.mul_assoc] at ⊢
      have he2 : (2^n : Int) * (2 * phi (plus base (eval old m))) =
          2 * ((2^n : Int) * phi (plus base (eval old m))) := by
        simp only [Int.mul_left_comm]
      rw [he2]
      omega
    | true =>
      let lhs := plus a (eval old u)
      let rhs := plus b (eval old v)
      let before := plus base (eval old m)
      have h1 := ih (plus base a) (.add hbase ha) (add n m u)
      have h2 := ih (plus base b) (.add hbase hb) (add n m v)
      have h3 := ih (plus (plus base a) b) (.add (.add hbase ha) hb)
        (add n (add n m u) v)
      have e1 : plus before lhs = plus (plus base a) (eval old (add n m u)) :=
        decoder_add old base a m u
      have e2 : plus before rhs = plus (plus base b) (eval old (add n m v)) :=
        decoder_add old base b m v
      have e3 : plus before (plus lhs rhs) =
          plus (plus (plus base a) b) (eval old (add n (add n m u) v)) := by
        rw [eval_add, eval_add]
        funext x
        simp only [before, lhs, rhs, plus]
        ac_rfl
      have he : plus base (eval (.snoc u v old a b ha hb) (true,m)) =
          plus before (mul lhs rhs) := by
        funext x
        simp only [eval, scale, Bool.true_and, before, lhs, rhs, plus]
        ac_rfl
      have hid := congrArg (fun z : Int => (2^n : Int)*z) (hphi before lhs rhs)
      rw [e1, e2, e3] at hid
      simp only [Int.mul_add, Int.mul_sub] at hid
      rw [he]
      change -(((mass s m + mass s (add n m u) + mass s (add n m v) +
          mass s (add n (add n m u) v) : Nat) : Int)*M) ≤ _ ∧
        _ ≤ ((mass s m + mass s (add n m u) + mass s (add n m v) +
          mass s (add n (add n m u) v) : Nat) : Int)*M
      simp only [Int.natCast_add, Int.add_mul, Int.pow_succ,
        Int.mul_assoc]
      change -((mass s m : Int)*M + (mass s (add n m u) : Int)*M +
          (mass s (add n m v) : Int)*M + (mass s (add n (add n m u) v) : Int)*M) ≤
          (2^n : Int)*(2*phi (plus before (mul lhs rhs))) ∧
        (2^n : Int)*(2*phi (plus before (mul lhs rhs))) ≤
          (mass s m : Int)*M + (mass s (add n m u) : Int)*M +
          (mass s (add n m v) : Int)*M + (mass s (add n (add n m u) v) : Int)*M
      change -((mass s m : Int)*M) ≤ (2^n : Int)*phi before ∧
        (2^n : Int)*phi before ≤ (mass s m : Int)*M at h0
      omega

/-- Reaching the universal scalar correlation bound forces both maximal
reverse mass and the rigid no-feedback/all-paid-wires shape. -/
theorem saturation_no_feedback {X : Type} {B : Family X} {n : Nat} {s : Shape n}
    (r : Realization B s) {phi : Signal X → Int} (hphi : GateFunctional phi)
    (M : Int) (hM : 0 < M)
    (hbound : ∀ f, Aff B f → -M ≤ phi f ∧ phi f ≤ M)
    (base : Signal X) (hbase : Aff B base) (m : Mask n)
    (hsat : phi (plus base (eval r m)) = (2^n : Int)*M) :
    NoFeedback s ∧ m = ones n := by
  have hb := (realization_bound r hphi M hbound base hbase m).2
  have hp : (2^n : Int)*(2^n : Int) = ((4^n : Nat) : Int) := by
    rw [← Int.mul_pow]
    simp
  rw [hsat, ← Int.mul_assoc, hp] at hb
  have hm := Int.le_of_mul_le_mul_right hb hM
  have hm' : 4^n ≤ mass s m := by omega
  exact (mass_eq_max_iff s m).mp (Nat.le_antisymm (mass_le s m) hm')

/-- Saturation in the original unrestricted Program model yields a
no-feedback realization, not merely a statement about abstract shapes. -/
theorem program_saturation_no_feedback {X : Type} {B T : Family X} {k : Nat}
    (prog : Program k B T) {phi : Signal X → Int} (hphi : GateFunctional phi)
    (M : Int) (hM : 0 < M)
    (hbound : ∀ a, Aff B a → -M ≤ phi a ∧ phi a ≤ M)
    (f : Signal X) (hf : T f) (hsat : phi f = (2^k : Int)*M) :
    ∃ (s : Shape k) (r : Realization B s) (base : Signal X) (m : Mask k),
      Aff B base ∧ f = plus base (eval r m) ∧ NoFeedback s ∧ m = ones k := by
  obtain ⟨s,r,hT⟩ := program_has_realization prog
  obtain ⟨base,m,hbase,he⟩ := hT f hf
  have hs := saturation_no_feedback r hphi M hM hbound base hbase m (by rw [← he]; exact hsat)
  exact ⟨s,r,base,m,hbase,he,hs⟩

/-- The same no-feedback realization retains every original output decoder,
which matters when this saturated circuit is used as a later prefix. -/
theorem program_saturation_preserves_decoders {X : Type} {B T : Family X} {k : Nat}
    (prog : Program k B T) {phi : Signal X → Int} (hphi : GateFunctional phi)
    (M : Int) (hM : 0 < M)
    (hbound : ∀ a, Aff B a → -M ≤ phi a ∧ phi a ≤ M)
    (f : Signal X) (hf : T f) (hsat : phi f = (2^k : Int)*M) :
    ∃ (s : Shape k) (r : Realization B s), NoFeedback s ∧ Represents r T := by
  obtain ⟨s,r,hT⟩ := program_has_realization prog
  obtain ⟨base,m,hbase,he⟩ := hT f hf
  have hs := saturation_no_feedback r hphi M hM hbound base hbase m (by rw [← he]; exact hsat)
  exact ⟨s,r,hs.1,hT⟩

#print axioms eval_add
#print axioms program_has_realization
#print axioms realization_bound
#print axioms saturation_no_feedback
#print axioms program_saturation_no_feedback
#print axioms program_saturation_preserves_decoders
end BeyondStrassen.FirstTargetReverseSemantics
