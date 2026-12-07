import FirstTargetReverseSemantics
import FirstTargetFullCubeLattice
import CompatibleFixedPrefixLower
import ZeroProductCompletion

/-! Direct eight-gate promise saturation. A target with full-cube affine
correlation bounded by512 forces a no-feedback realization whenever eight
gates compute it on any nonaffine first-product zero set. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
namespace BeyondStrassen.FirstTargetEightSaturation
open Restriction CompatibleGlobalDualNorm CompatibleBilinearCorrelation
open FirstTargetFullCubeLattice FirstTargetReverseSemantics FirstTargetGlobalReverseMass
open BooleanPolynomialNormalize

local instance : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

private theorem affine_constant_or_zero_sum (f : Signal X) (hf : Aff inputs f) :
    (∃ c, f = (fun _ => c)) ∨ fullSum pairs9 f = 0 := by
  obtain ⟨a,b,c,rfl⟩ := affine_input_representation hf
  by_cases ha : a = 0#9
  · by_cases hb : b = 0#9
    · left
      refine ⟨c,?_⟩
      funext x
      simp [affineValue,frequency,ha,hb,dot9_zero]
    · right; simp [affine_full_sum,ha,hb]
  · right; simp [affine_full_sum,ha]

private theorem product_nonconstant {u v : Signal X}
    (hu : Aff inputs u) (hv : Aff inputs v) (hn : ¬ Aff inputs (mul u v)) :
    (¬ ∃ c, u = (fun _ => c)) ∧ (¬ ∃ c, v = (fun _ => c)) ∧
      (¬ ∃ c, plus u v = (fun _ => c)) := by
  constructor
  · rintro ⟨c,rfl⟩
    cases c with
    | false =>
      apply hn
      have he : mul (fun _ => false) v = (fun _ => false) := by funext x; rfl
      rw [he]
      exact .konst false
    | true =>
      apply hn
      have he : mul (fun _ => true) v = v := by funext x; rfl
      rw [he]
      exact hv
  constructor
  · rintro ⟨c,rfl⟩
    cases c with
    | false =>
      apply hn
      have he : mul u (fun _ => false) = (fun _ => false) := by funext x; simp [Restriction.mul]
      rw [he]
      exact .konst false
    | true =>
      apply hn
      have he : mul u (fun _ => true) = u := by funext x; simp [Restriction.mul]
      rw [he]
      exact hu
  · rintro ⟨c,he⟩
    have hp : mul u v = (if c then (fun _ => false) else u) := by
      funext x
      have hx := congrFun he x
      change xor (u x) (v x) = c at hx
      cases c <;> cases hu' : u x <;> cases hv' : v x <;>
        simp [mul,hu',hv'] at *
    apply hn
    rw [hp]
    cases c
    · exact hu
    · exact .konst false

theorem promise_full_sum {u v : Signal X}
    (hu : Aff inputs u) (hv : Aff inputs v) (hn : ¬ Aff inputs (mul u v)) :
    fullSum pairs9 (mul u v) = 131072 := by
  obtain ⟨hnu,hnv,hnuv⟩ := product_nonconstant hu hv hn
  have su := (affine_constant_or_zero_sum u hu).resolve_left hnu
  have sv := (affine_constant_or_zero_sum v hv).resolve_left hnv
  have suv := (affine_constant_or_zero_sum (plus u v) (.add hu hv)).resolve_left hnuv
  have h := correlation_gate pairs9 (fun _ => false) (fun _ => false) u v
  have hs0 : fullSum pairs9 (fun _ => false) = (pairs9.length : Int) := by
    exact correlation_self pairs9 (fun _ => false)
  simp only [correlation,plus,mul,Bool.false_xor] at h
  change 2 * fullSum pairs9 (mul u v) = fullSum pairs9 (fun _ => false) +
    fullSum pairs9 u + fullSum pairs9 v - fullSum pairs9 (plus u v) at h
  rw [hs0,CompatibleFixedPrefixLower.pairs9_length,su,sv,suv] at h
  omega

def weighted (q p f : Signal X) : Int :=
  correlation pairs9 q f + correlation pairs9 (plus q p) f

theorem weighted_gate (q p : Signal X) : GateFunctional (weighted q p) := by
  intro b u v
  have h1 := correlation_gate pairs9 q b u v
  have h2 := correlation_gate pairs9 (plus q p) b u v
  simp only [weighted]
  omega

theorem weighted_initial_bound (q u v : Signal X)
    (hu : Aff inputs u) (hv : Aff inputs v)
    (hq : ∀ f, Aff inputs f → -512 ≤ correlation pairs9 q f ∧
      correlation pairs9 q f ≤ 512) :
    ∀ f, Aff inputs f → -1536 ≤ weighted q (mul u v) f ∧
      weighted q (mul u v) f ≤ 1536 := by
  intro f hf
  have h0 := hq f hf
  have hh := add_wire_bound (correlation_gate pairs9 q) hu hv 512 hq
  have h1 := hh (plus f (mul u v)) (.add (weaken hf) (.base _ (Or.inr rfl)))
  have he : correlation pairs9 q (plus f (mul u v)) =
      correlation pairs9 (plus q (mul u v)) f := by
    unfold correlation
    congr 2
    funext x
    congr 1
    simp only [plus]
    ac_rfl
  rw [he] at h1
  change -1024 ≤ correlation pairs9 (plus q (mul u v)) f ∧
    correlation pairs9 (plus q (mul u v)) f ≤ 1024 at h1
  simp only [weighted]
  omega

private theorem agreement_sum (xs : List X) (q p f : Signal X)
    (hf : ∀ x, p x = false → f x = q x) :
    correlation xs q f + correlation xs (plus q p) f =
      (xs.length : Int) + fullSum xs p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : character (xor (q x) (f x)) +
        character (xor (xor (q x) (p x)) (f x)) = 1 + character (p x) := by
      cases hp : p x with
      | false => rw [hf x hp]; cases q x <;> rfl
      | true => cases q x <;> cases f x <;> rfl
    simp only [correlation,fullSum,List.map_cons,List.sum_cons,
      List.length_cons,Int.natCast_add,Int.natCast_one,plus] at ih ⊢
    omega

/-- The full-cube circuit may have arbitrary off-promise output values.
Its no-feedback realization still retains all original output decoders. -/
theorem eight_gate_agreement_no_feedback (q u v : Signal X)
    (hu : Aff inputs u) (hv : Aff inputs v) (hn : ¬ Aff inputs (mul u v))
    (hq : ∀ f, Aff inputs f → -512 ≤ correlation pairs9 q f ∧
      correlation pairs9 q f ≤ 512)
    {T : Family X} (prog : Program 8 inputs T) (f : Signal X) (hf : T f)
    (hagrees : ∀ x, mul u v x = false → f x = q x) :
    ∃ (s : Shape 8) (r : Realization inputs s), NoFeedback s ∧ Represents r T := by
  apply program_saturation_preserves_decoders prog (weighted_gate q (mul u v))
    1536 (by decide) (weighted_initial_bound q u v hu hv hq) f hf
  change weighted q (mul u v) f = 393216
  have h := agreement_sum pairs9 q (mul u v) f hagrees
  rw [CompatibleFixedPrefixLower.pairs9_length,promise_full_sum hu hv hn] at h
  exact h

/-- An actual circuit on the full zero-product promise has a no-feedback
realization on the full cube, preserving every promised output decoder. -/
theorem eight_gate_promise_no_feedback (q u v : Signal X)
    (hu : Aff inputs u) (hv : Aff inputs v) (hn : ¬ Aff inputs (mul u v))
    (hq : ∀ f, Aff inputs f → -512 ≤ correlation pairs9 q f ∧
      correlation pairs9 q f ≤ 512)
    {T : Family (ZeroProduct u v)}
    (prog : Program 8 (image (Subtype.val : ZeroProduct u v → X) inputs) T)
    (htarget : T (pull Subtype.val q)) :
    ∃ (s : Shape 8) (r : Realization inputs s), NoFeedback s ∧
      ∀ g, T g → ∃ base m, Aff inputs base ∧ pull Subtype.val (plus base (eval r m)) = g := by
  obtain ⟨D,pD,dec⟩ := programLift prog (B := inputs)
    (i := (Subtype.val : ZeroProduct u v → X)) (by
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨a,.base a ha,rfl⟩)
  obtain ⟨f,hf,ef⟩ := dec (pull Subtype.val q) htarget
  have pp : Program 8 inputs (Aff D) := decode pD (fun _ h => h)
  obtain ⟨s,r,hs,hr⟩ := eight_gate_agreement_no_feedback q u v hu hv hn hq pp f hf (by
    intro x hx
    exact congrFun ef (⟨x,hx⟩ : ZeroProduct u v))
  refine ⟨s,r,hs,?_⟩
  intro g hg
  obtain ⟨F,hF,eF⟩ := dec g hg
  obtain ⟨base,m,hbase,he⟩ := hr F hF
  exact ⟨base,m,hbase,by rw [← he]; exact eF⟩

def scalarRows (i : Fin 3) : List V :=
  if i.val = 0 then [3,24,192,7,56,448,1,8,64]
  else if i.val = 1 then [6,48,384,5,40,320,2,16,128]
  else [5,40,320,2,16,128,3,24,192]

def scalarTarget (i : Fin 3) (x : X) : Bool :=
  dot9 (matApply (scalarRows i) x.1) x.2

def scalarMask (i : Fin 3) : BitVec 9 :=
  if i.val = 0 then 123 else if i.val = 1 then 174 else 213

def join (x : X) : BitVec 18 := x.2 ++ x.1
private theorem join_bit (x : X) (i : Nat) :
    (join x).getLsbD i = if i < 9 then x.1.getLsbD i else x.2.getLsbD (i-9) :=
  BitVec.getLsbD_append

private theorem dot_choose (c : Bool) (a b : V) :
    dot9 (if c then a else 0) b = (c && dot9 a b) := by
  cases c <;> simp [dot9_zero]

private theorem bx_comm (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl
local instance : Std.Associative (fun a b : Bool => a != b) := ⟨Bool.bne_assoc⟩
local instance : Std.Commutative (fun a b : Bool => a != b) := ⟨bx_comm⟩

theorem scalar_target_model (i : Fin 3) (x : X) :
    scalarTarget i x = ThreeByThreeLower.q (scalarMask i) (join x) := by
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi with rfl | rfl | rfl
  all_goals
    simp only [scalarTarget]
    simp [scalarRows,scalarMask]
    simp only [matApply,matApplyFrom,dot9_xor_left,dot_choose]
    simp only [ThreeByThreeLower.q,ThreeByThreeLower.qAux,ThreeByThreeLower.port,
      join_bit]
    simp [dot9,dotAux,Bool.and_xor_distrib_left,Bool.xor]
    <;> ac_rfl

theorem scalar_kernel_one : ∀ i : Fin 3, kernelSize (scalarRows i) ≤ 1 := by decide

private theorem weighted_count_bound {Y : Type} (xs : List Y) (p o : Y → Bool) :
    -(512 * (xs.countP p : Int)) ≤
        (xs.map (fun x => if p x then character (o x) * 512 else 0)).sum ∧
      (xs.map (fun x => if p x then character (o x) * 512 else 0)).sum ≤
        512 * (xs.countP p : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases ho : o x <;>
      simp [hp,ho,character] at * <;> omega

private theorem sum_flatMap_int {Y Z : Type} (xs : List Y) (ys : Y → List Z)
    (f : Z → Int) :
    ((xs.flatMap ys).map f).sum = (xs.map (fun x => ((ys x).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

private theorem full_bilinear_bound_one (rows : List V) (offset : V → Bool) (beta : V)
    (hker : kernelSize rows ≤ 1) :
    -512 ≤ fullSum pairs9 (fun x => xor (offset x.1)
      (dot9 (matApply rows x.1 ^^^ beta) x.2)) ∧
    fullSum pairs9 (fun x => xor (offset x.1)
      (dot9 (matApply rows x.1 ^^^ beta) x.2)) ≤ 512 := by
  have he : (fun a => (enum9.map (fun b => character (xor (offset a)
        (dot9 (matApply rows a ^^^ beta) b)))).sum) =
      (fun a => if matApply rows a == beta then character (offset a) * 512 else 0) := by
    funext a
    rw [affine_walsh]
    by_cases h : matApply rows a = beta
    · simp [h]
    · have hz : matApply rows a ^^^ beta ≠ 0#9 := by
        intro e; exact h (BitVec.xor_eq_zero_iff.mp e)
      simp [h,hz]
  have hb := weighted_count_bound enum9 (fun a => matApply rows a == beta) offset
  have hf := fiber_size_le_kernel rows beta
  simp only [fullSum,pairs9,sum_flatMap_int,List.map_map,Function.comp_def]
  rw [he]
  omega

/-- Checked affine-correlation bound for the three actual scalar pencil
matrices, uniformly over all eighteen-coordinate affine shifts. -/
theorem scalar_initial_bound (i : Fin 3) (f : Signal X) (hf : Aff inputs f) :
    -512 ≤ correlation pairs9 (scalarTarget i) f ∧
      correlation pairs9 (scalarTarget i) f ≤ 512 := by
  obtain ⟨a,b,c,rfl⟩ := affine_input_representation hf
  have h := full_bilinear_bound_one (scalarRows i) (fun A => xor c (dot9 a A)) b
    (scalar_kernel_one i)
  have he : (fun x : X => xor (scalarTarget i x) (affineValue a b c x)) =
      (fun x : X => xor (xor c (dot9 a x.1))
        (dot9 (matApply (scalarRows i) x.1 ^^^ b) x.2)) := by
    funext x
    simp only [scalarTarget,affineValue,frequency,dot9_xor_left]
    ac_rfl
  change -512 ≤ fullSum pairs9 (fun x => xor (scalarTarget i x) (affineValue a b c x)) ∧
    fullSum pairs9 (fun x => xor (scalarTarget i x) (affineValue a b c x)) ≤ 512
  rw [he]
  exact h

/-- No analytic correlation or rank premise remains: any eight-gate circuit
for one of the actual three scalar matrices on any nonaffine first-product
promise admits a no-feedback realization preserving every promised output. -/
theorem scalar_eight_gate_promise_no_feedback (i : Fin 3) (u v : Signal X)
    (hu : Aff inputs u) (hv : Aff inputs v) (hn : ¬ Aff inputs (mul u v))
    {T : Family (ZeroProduct u v)}
    (prog : Program 8 (image (Subtype.val : ZeroProduct u v → X) inputs) T)
    (htarget : T (pull Subtype.val (scalarTarget i))) :
    ∃ (s : Shape 8) (r : Realization inputs s), NoFeedback s ∧
      ∀ g, T g → ∃ base m, Aff inputs base ∧ pull Subtype.val (plus base (eval r m)) = g :=
  eight_gate_promise_no_feedback (scalarTarget i) u v hu hv hn (scalar_initial_bound i) prog htarget

/-- The same endpoint using the existing q123/q174/q213 definitions, under
the explicit low-nine/high-nine coordinate identification. -/
theorem q_eight_gate_promise_no_feedback (i : Fin 3) (u v : Signal X)
    (hu : Aff inputs u) (hv : Aff inputs v) (hn : ¬ Aff inputs (mul u v))
    {T : Family (ZeroProduct u v)}
    (prog : Program 8 (image (Subtype.val : ZeroProduct u v → X) inputs) T)
    (htarget : T (pull Subtype.val
      (fun x : X => ThreeByThreeLower.q (scalarMask i) (x.2 ++ x.1)))) :
    ∃ (s : Shape 8) (r : Realization inputs s), NoFeedback s ∧
      ∀ g, T g → ∃ base m, Aff inputs base ∧ pull Subtype.val (plus base (eval r m)) = g := by
  have he : scalarTarget i =
      (fun x : X => ThreeByThreeLower.q (scalarMask i) (x.2 ++ x.1)) := funext (scalar_target_model i)
  apply scalar_eight_gate_promise_no_feedback i u v hu hv hn prog
  rw [he]
  exact htarget

#print axioms promise_full_sum
#print axioms eight_gate_agreement_no_feedback
#print axioms eight_gate_promise_no_feedback
#print axioms scalar_kernel_one
#print axioms scalar_target_model
#print axioms scalar_initial_bound
#print axioms scalar_eight_gate_promise_no_feedback
#print axioms q_eight_gate_promise_no_feedback
end BeyondStrassen.FirstTargetEightSaturation
