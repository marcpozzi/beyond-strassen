import O05AuxCheck
import SingleColOracleLower

/-! Pure-kernel Lean 4 lower bounds for the 4 auxiliary systems of `O05`:
    - `aux06_lower`: `MC(O05|_{0x6, 0x111}) ≥ 6` (8 vars, 4 outs)
    - `b0_lower`:    `MC(B0) ≥ 5` (7 vars, 3 outs)
    - `leaf1_lower`: `MC(Leaf1) ≥ 4` (5 vars, 3 outs)
    - `s7_lower`:    `MC(S7) ≥ 6` (7 vars, 4 outs)
    - `s8_lower`:    `MC(S8) ≥ 6` (8 vars, 3 outs)

    Also provides the universal algebraic engines `peel_first_gate_norm`,
    `drop_oracle_output`, `collapse_second_gate`, `two_gates_kill_all_but_mc2`,
    `one_gate_mod_quad_degree2`, `three_outs_three_gates`, and `checkPureProof_sound`.
    Zero `sorry`, zero `native_decide`, standard axioms only. -/
namespace BeyondStrassen.O05AuxLower

open BeyondStrassen.SharedTraceColCert
open BeyondStrassen.SharedTraceColCheck
open BeyondStrassen.PolarOracleEngine
open BeyondStrassen.O05ColCheck
open BeyondStrassen.O05AuxCert
open BeyondStrassen.O05AuxCheck
open BeyondStrassen.SingleColOracleLower
open BeyondStrassen.Restriction
open BeyondStrassen
open PrivateVariables

/-! ### 1. Basic Utilities & `Program` Helpers -/

private theorem program_image_id {X : Type} {k : Nat} {C T : Family X}
    (p : Restriction.Program k C (image id T)) : Restriction.Program k C T :=
  decode p (fun f hf => .base f ⟨f, hf, rfl⟩)

private theorem affPull' {X Y : Type} {B : Family X} {C : Family Y} {f : Signal X}
    (hf : Restriction.Aff B f) (i : Y → X)
    (hB : ∀ g, B g → Restriction.Aff C (Restriction.pull i g)) :
    Restriction.Aff C (Restriction.pull i f) :=
  affPull (i := i) hB hf

private theorem lastCoeff {X : Type} {B : Family X} {g f : Signal X}
    (hf : Restriction.Aff (addWire B g) f) :
    ∃ (a : Bool) (b : Signal X), Restriction.Aff B b ∧ f = fun x => xor (if a then g x else false) (b x) := by
  obtain ⟨a, b, hb, heq⟩ := lastCoefficient hf
  refine ⟨a, b, hb, funext fun x => ?_⟩
  have h := congrFun heq x
  simp only [plus, scale] at h
  rw [h]; cases a <;> cases g x <;> cases b x <;> rfl

theorem zero_polar_aff (n : Nat) (h : Signal (Vec n))
    (hz : ∀ x y : Vec n, xor (xor (h (xorVec x y)) (h x)) (xor (h y) (h (zeroVec n))) = false) :
    Restriction.Aff (rawInputs n) h := by
  have hstep : ∀ x y : Vec n,
      h (xorVec x y) = xor (xor (h x) (h y)) (h (zeroVec n)) := fun x y => by
    have h0 := hz x y
    revert h0
    generalize h (xorVec x y) = a; generalize h x = b; generalize h y = c; generalize h (zeroVec n) = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have hfold : ∀ (x : Vec n) (L : List (Fin n)),
      h (L.foldr (fun j acc => if x j then xorVec (basisVec n j) acc else acc) (zeroVec n)) =
      xor (h (zeroVec n))
        (L.foldr (fun j acc => xor (x j && xor (h (basisVec n j)) (h (zeroVec n))) acc) false) := by
    intro x L; induction L with
    | nil => simp
    | cons a as ih =>
      rw [List.foldr_cons, List.foldr_cons]
      cases hxa : x a with
      | false => simpa using ih
      | true =>
        simp only [↓reduceIte, Bool.true_and]
        rw [hstep, ih]
        generalize h (basisVec n a) = hb; generalize h (zeroVec n) = h0
        generalize as.foldr (fun j acc => xor (x j && xor (h (basisVec n j)) h0) acc) false = r
        cases hb <;> cases h0 <;> cases r <;> decide
  have heq : h = fun x => xor (h (zeroVec n))
      ((List.finRange n).foldr (fun j acc => xor (x j && xor (h (basisVec n j)) (h (zeroVec n))) acc) false) := by
    funext x
    have hx := vec_eq_fold_basis n x
    have hf := hfold x (List.finRange n)
    rw [← hx] at hf
    exact hf
  rw [heq]
  have hlin : ∀ (L : List (Fin n)),
      Restriction.Aff (rawInputs n)
        (fun x => L.foldr (fun j acc => xor (x j && xor (h (basisVec n j)) (h (zeroVec n))) acc) false) := by
    intro L; induction L with
    | nil => exact .konst false
    | cons a as ih =>
      cases hc : xor (h (basisVec n a)) (h (zeroVec n)) with
      | false =>
        have hstep' : (fun x : Vec n => (a :: as).foldr
            (fun j acc => xor (x j && xor (h (basisVec n j)) (h (zeroVec n))) acc) false) =
            (fun x : Vec n => as.foldr
            (fun j acc => xor (x j && xor (h (basisVec n j)) (h (zeroVec n))) acc) false) :=
          funext (fun x => by simp [List.foldr_cons, hc])
        rw [hstep']; exact ih
      | true =>
        have hstep' : (fun x : Vec n => (a :: as).foldr
            (fun j acc => xor (x j && xor (h (basisVec n j)) (h (zeroVec n))) acc) false) =
            plus (fun x => x a) (fun x : Vec n => as.foldr
            (fun j acc => xor (x j && xor (h (basisVec n j)) (h (zeroVec n))) acc) false) :=
          funext (fun x => by simp [List.foldr_cons, hc, plus])
        rw [hstep']; exact .add (.base _ ⟨a, rfl⟩) ih
  exact .add (.konst (h (zeroVec n))) (hlin (List.finRange n))

theorem aff_of_same_polar {n : Nat} {P : Pol4Data} {F G : Fin 4 → Signal (Vec n)}
    (hF : HasPolar4 n P F) (hG : HasPolar4 n P G) (o : Fin 4) :
    Restriction.Aff (rawInputs n) (plus (F o) (G o)) := by
  apply zero_polar_aff
  intro x y
  have h1 := hF o x y
  have h2 := hG o x y
  simp only [plus]
  have hcomm : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
      xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
      xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
  rw [hcomm, h1, h2, Bool.xor_self]

theorem program_replace_same_polar {n k : Nat} {P : Pol4Data} {C : Family (Vec n)}
    {F G : Fin 4 → Signal (Vec n)} {gens : List Nat}
    (hF : HasPolar4 n P F) (hG : HasPolar4 n P G)
    (hraw : ∀ f, rawInputs n f → Restriction.Aff C f)
    (p : Restriction.Program k C (outFam F gens)) :
    Restriction.Program k C (outFam G gens) := by
  apply decodeWithInputs p
  rintro _ ⟨g, hg, rfl⟩
  have hdiff : plus (comb4 G g) (comb4 F g) =
      fun x => xor (xor (b0 g && plus (F 0) (G 0) x) (b1 g && plus (F 1) (G 1) x))
                   (xor (b2 g && plus (F 2) (G 2) x) (b3 g && plus (F 3) (G 3) x)) := by
    funext x; simp only [plus, comb4]
    cases b0 g <;> cases b1 g <;> cases b2 g <;> cases b3 g <;>
    cases F 0 x <;> cases G 0 x <;> cases F 1 x <;> cases G 1 x <;>
    cases F 2 x <;> cases G 2 x <;> cases F 3 x <;> cases G 3 x <;> rfl
  have haffDiff : Restriction.Aff C (plus (comb4 G g) (comb4 F g)) := by
    rw [hdiff]
    have hbit : ∀ (b : Bool) (o : Fin 4), Restriction.Aff C (fun x => b && plus (F o) (G o) x) := fun b o => by
      cases b
      · exact .konst false
      · have : (fun x => true && plus (F o) (G o) x) = plus (F o) (G o) := by funext x; simp
        rw [this]; exact affPull' (B := rawInputs n) (aff_of_same_polar hF hG o) id hraw
    exact .add (.add (hbit (b0 g) 0) (hbit (b1 g) 1)) (.add (hbit (b2 g) 2) (hbit (b3 g) 3))
  have heq : comb4 G g = plus (plus (comb4 G g) (comb4 F g)) (comb4 F g) := by
    funext x; simp only [plus]; cases comb4 G g x <;> cases comb4 F g x <;> rfl
  rw [heq]
  exact .add
    (affPull' (B := C) haffDiff id (fun f hf => .base f (Or.inl hf)))
    (.base _ (Or.inr ⟨g, hg, rfl⟩))

theorem dotVec_zero (n : Nat) (x : Vec n) : dotVec n 0 x = false := by
  unfold dotVec
  have haux : ∀ L : List (Fin n),
      L.foldr (fun i acc => xor (bit11 0 i.val && x i) acc) false = false := by
    intro L; induction L with
    | nil => rfl
    | cons i is ih =>
      have hb0 : bit11 0 i.val = false := by
        match i.val with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _ + 11 => rfl
      rw [List.foldr_cons, hb0, Bool.false_and, Bool.false_xor, ih]
  exact haux _

theorem xor11_pos_of_ne (u v : Nat) (hu : u < 2048) (hv : v < 2048) (hne : u ≠ v) :
    0 < xor11 u v := by
  apply Nat.pos_of_ne_zero; intro h0; apply hne
  apply eq_of_bit11_eq u v hu hv
  intro i hi
  have hb := bit11_xor11 u v i hi
  rw [h0] at hb
  have hz : bit11 0 i = false := by
    match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _ + 11 => omega
  rw [hz] at hb
  cases h1 : bit11 u i <;> cases h2 : bit11 v i <;> simp [h1, h2] at hb ⊢

theorem xor11_comm (a b : Nat) : xor11 a b = xor11 b a := by
  unfold xor11; simp only [Bool.xor_comm]

theorem xor11_cancel_left (a b : Nat) (ha : a < 2048) (hb : b < 2048) :
    xor11 a (xor11 a b) = b := by
  have hxlt : xor11 a b < 2048 := xor11_lt_pow2 11 a b (by omega) ha hb
  apply eq_of_bit11_eq _ _ (xor11_lt_pow2 11 a (xor11 a b) (by omega) ha hxlt) hb
  intro i hi
  rw [bit11_xor11 a (xor11 a b) i hi, bit11_xor11 a b i hi]
  cases bit11 a i <;> cases bit11 b i <;> rfl

theorem xor11_self_zero (a : Nat) (ha : a < 2048) : xor11 a a = 0 := by
  apply eq_of_bit11_eq _ _ (xor11_lt_pow2 11 a a (by omega) ha ha) (by omega)
  intro i hi
  rw [bit11_xor11 a a i hi, Bool.xor_self]
  match i with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _ + 11 => omega

theorem inSpan2_mem {a b x : Nat} (h : inSpan2 a b x = true) :
    x = a ∨ x = b ∨ x = xor11 a b := by
  simp only [inSpan2, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem normalize_plane_pair (n u v : Nat) (hn : n ≤ 11) (hu0 : 0 < u) (hu : u < pow2 n)
    (hv0 : 0 < v) (hv : v < pow2 n) (hne : u ≠ v) :
    ∃ a b : Nat, 0 < a ∧ a < b ∧ b < xor11 a b ∧ xor11 a b < pow2 n ∧
      (a = u ∨ a = v ∨ a = xor11 u v) ∧
      (b = u ∨ b = v ∨ b = xor11 u v) ∧
      (xor11 a b = u ∨ xor11 a b = v ∨ xor11 a b = xor11 u v) ∧
      (u = a ∨ u = b ∨ u = xor11 a b) ∧
      (v = a ∨ v = b ∨ v = xor11 a b) ∧
      (xor11 u v = a ∨ xor11 u v = b ∨ xor11 u v = xor11 a b) := by
  have hp2 : pow2 n ≤ 2048 := by rw [PolarOracleEngine.pow2_eq]; exact Nat.pow_le_pow_right (by omega) hn
  have hu2 : u < 2048 := by omega
  have hv2 : v < 2048 := by omega
  let w := xor11 u v
  have hw0 : 0 < w := xor11_pos_of_ne u v hu2 hv2 hne
  have hw : w < pow2 n := xor11_lt_pow2 n u v hn hu hv
  have hvu : xor11 v u = w := xor11_comm v u
  have huw : xor11 u w = v := xor11_cancel_left u v hu2 hv2
  have hwu : xor11 w u = v := by rw [xor11_comm]; exact huw
  have hvw : xor11 v w = u := by dsimp [w]; rw [xor11_comm u v]; exact xor11_cancel_left v u hv2 hu2
  have hwv : xor11 w v = u := by rw [xor11_comm]; exact hvw
  have hne_uw : u ≠ w := fun heq => by
    have h1 := xor11_cancel_left u v hu2 hv2
    change xor11 u w = v at h1
    rw [← heq, xor11_self_zero u hu2] at h1; omega
  have hne_vw : v ≠ w := fun heq => by
    have h1 := hvw; rw [← heq, xor11_self_zero v hv2] at h1; omega
  by_cases h1 : u < v
  · by_cases h2 : v < w
    · exact ⟨u, v, hu0, h1, h2, hw, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
        Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · by_cases h3 : u < w
      · exact ⟨u, w, hu0, h3, by rw [huw]; omega, by rw [huw]; exact hv,
          Or.inl rfl, Or.inr (Or.inr rfl), by rw [huw]; exact Or.inr (Or.inl rfl),
          Or.inl rfl, Or.inr (Or.inr huw.symm), Or.inr (Or.inl rfl)⟩
      · exact ⟨w, u, hw0, by omega, by rw [hwu]; omega, by rw [hwu]; exact hv,
          Or.inr (Or.inr rfl), Or.inl rfl, by rw [hwu]; exact Or.inr (Or.inl rfl),
          Or.inr (Or.inl rfl), Or.inr (Or.inr hwu.symm), Or.inl rfl⟩
  · by_cases h2 : u < w
    · exact ⟨v, u, hv0, by omega, by rw [hvu]; exact h2, by rw [hvu]; exact hw,
        Or.inr (Or.inl rfl), Or.inl rfl, by rw [hvu]; exact Or.inr (Or.inr rfl),
        Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr hvu.symm)⟩
    · by_cases h3 : v < w
      · exact ⟨v, w, hv0, h3, by rw [hvw]; omega, by rw [hvw]; exact hu,
          Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by rw [hvw]; exact Or.inl rfl,
          Or.inr (Or.inr hvw.symm), Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨w, v, hw0, by omega, by rw [hwv]; omega, by rw [hwv]; exact hu,
          Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by rw [hwv]; exact Or.inl rfl,
          Or.inr (Or.inr hwv.symm), Or.inr (Or.inl rfl), Or.inl rfl⟩

theorem oracleInputs_span2_le (n : Nat) (hn : n ≤ 11) (u1 u2 v1 v2 : Nat)
    (hv1 : v1 = u1 ∨ v1 = u2 ∨ v1 = xor11 u1 u2)
    (hv2 : v2 = u1 ∨ v2 = u2 ∨ v2 = xor11 u1 u2) :
    ∀ f, oracleInputs n [v1, v2] f → oracleInputs n [u1, u2] f := by
  rintro f (hf | hinv)
  · exact Or.inl hf
  · right; intro x d hd
    have hd1 : dotVec n u1 d = false := hd u1 (.head _)
    have hd2 : dotVec n u2 d = false := hd u2 (.tail _ (.head _))
    have hdx : dotVec n (xor11 u1 u2) d = false := by
      rw [dotVec_xor11_left n hn u1 u2 d, hd1, hd2]; rfl
    apply hinv x d
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rcases hv1 with rfl | rfl | rfl <;> assumption
    · rcases hv2 with rfl | rfl | rfl <;> assumption

theorem program_raw_to_oracle0 {n k : Nat} {T : Family (Vec n)}
    (p : Restriction.Program k (rawInputs n) T) :
    Restriction.Program k (oracleInputs n []) T :=
  program_image_id (programPull p id (C := oracleInputs n []) (fun f hf => .base f (Or.inl hf)))

theorem program_oracle_rank1_to_raw {n k : Nat} (hn : n ≤ 11) (r1 r2 : Nat) {T : Family (Vec n)}
    (hr1 : r1 < pow2 n) (hr2 : r2 < pow2 n) (hdeg : r1 = 0 ∨ r2 = 0 ∨ r1 = r2)
    (p : Restriction.Program k (oracleInputs n [r1, r2]) T) :
    Restriction.Program k (rawInputs n) T := by
  apply program_image_id
  apply programPull p id (C := rawInputs n)
  intro f hf
  rcases hdeg with rfl | rfl | rfl
  · exact oracleInputs_rank1_aff n hn r2 [0, r2] hr2
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl) f hf
  · exact oracleInputs_rank1_aff n hn r1 [r1, 0] hr1
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl) f hf
  · exact oracleInputs_rank1_aff n hn r1 [r1, r1] hr1
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> exact Or.inr rfl) f hf

theorem program_weaken {X : Type} {C T : Family X} {k1 k2 : Nat} (hle : k1 ≤ k2)
    (p : Restriction.Program k1 C T) : Restriction.Program k2 C T := by
  induction hle with
  | refl => exact p
  | @step m _ ih =>
    exact .gate (u := fun _ => false) (v := fun _ => false) (.konst false) (.konst false)
      (program_image_id (programPull ih id (fun f hf => .base f (Or.inl hf))))

theorem program_outFam_upgrade3 {X : Type} {k : Nat} {C : Family X} {F : Fin 4 → Signal X}
    (hF3 : F 3 = fun _ => false)
    (p : Restriction.Program k C (outFam F [1, 2, 4])) :
    Restriction.Program k C (outFam F [1, 2, 4, 8]) := by
  apply decode p
  rintro _ ⟨g, hg, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact .base _ ⟨1, .head _, rfl⟩
  · exact .base _ ⟨2, .tail _ (.head _), rfl⟩
  · exact .base _ ⟨4, .tail _ (.tail _ (.head _)), rfl⟩
  · have h8 : comb4 F 8 = fun _ => false := by
      funext x; simp [comb4, b0, b1, b2, b3, hF3]
    rw [h8]; exact .konst false

theorem program_outFam_sub {X : Type} {k : Nat} {C : Family X} {F : Fin 4 → Signal X}
    {g1 g2 : List Nat} (hsub : ∀ g ∈ g1, g ∈ g2)
    (p : Restriction.Program k C (outFam F g2)) :
    Restriction.Program k C (outFam F g1) :=
  decode p (by rintro _ ⟨g, hg, rfl⟩; exact .base _ ⟨g, hsub g hg, rfl⟩)

theorem aff_comb4_outFam {X : Type} (F : Fin 4 → Signal X) (m : Nat) :
    Restriction.Aff (outFam F [1, 2, 4, 8]) (comb4 F m) := by
  have hbit : ∀ (b : Bool) (idx : Fin 4) (g : Nat), g ∈ ([1, 2, 4, 8] : List Nat) →
      comb4 F g = F idx → Restriction.Aff (outFam F [1, 2, 4, 8]) (fun x => b && F idx x) := by
    intro b idx g hg heq; cases b
    · exact .konst false
    · have : (fun x => true && F idx x) = comb4 F g := by funext x; rw [heq]; simp
      rw [this]; exact .base _ ⟨g, hg, rfl⟩
  have h0 := hbit (b0 m) 0 1 (.head _) (funext fun x => by simp [comb4, b0, b1, b2, b3])
  have h1 := hbit (b1 m) 1 2 (.tail _ (.head _)) (funext fun x => by simp [comb4, b0, b1, b2, b3])
  have h2 := hbit (b2 m) 2 4 (.tail _ (.tail _ (.head _))) (funext fun x => by simp [comb4, b0, b1, b2, b3])
  have h3 := hbit (b3 m) 3 8 (.tail _ (.tail _ (.tail _ (.head _)))) (funext fun x => by simp [comb4, b0, b1, b2, b3])
  exact .add (.add h0 h1) (.add h2 h3)

theorem aff_comb4_outFam3 {X : Type} (F : Fin 4 → Signal X) (hF3 : F 3 = fun _ => false) (m : Nat) :
    Restriction.Aff (outFam F [1, 2, 4]) (comb4 F m) := by
  have hbit : ∀ (b : Bool) (idx : Fin 4) (g : Nat), g ∈ ([1, 2, 4] : List Nat) →
      comb4 F g = F idx → Restriction.Aff (outFam F [1, 2, 4]) (fun x => b && F idx x) := by
    intro b idx g hg heq; cases b
    · exact .konst false
    · have : (fun x => true && F idx x) = comb4 F g := by funext x; rw [heq]; simp
      rw [this]; exact .base _ ⟨g, hg, rfl⟩
  have h0 := hbit (b0 m) 0 1 (.head _) (funext fun x => by simp [comb4, b0, b1, b2, b3])
  have h1 := hbit (b1 m) 1 2 (.tail _ (.head _)) (funext fun x => by simp [comb4, b0, b1, b2, b3])
  have h2 := hbit (b2 m) 2 4 (.tail _ (.tail _ (.head _))) (funext fun x => by simp [comb4, b0, b1, b2, b3])
  have h3 : Restriction.Aff (outFam F [1, 2, 4]) (fun x => b3 m && F 3 x) := by
    have : (fun x => b3 m && F 3 x) = fun _ => false := funext fun x => by simp [hF3]
    rw [this]; exact .konst false
  exact .add (.add h0 h1) (.add h2 h3)

theorem checkPeelRestrict_elim {n nouts b k : Nat} (hn : n ≤ 11) (P Q : Pol4Data)
    (F : Fin 4 → Signal (Vec n)) (hpol : HasPolar4 n P F) (hwf : Pol4WF n P)
    (hnouts : nouts = 3 ∨ nouts = 4) (h3 : nouts = 3 → F 3 = fun _ => false)
    (u v d w cm : Nat) (cert : Cert4O)
    (hu : u < pow2 n) (hv : v < pow2 n) (hw0 : 0 < w) (hw : w < pow2 n)
    (hin : inSpan2 u v w = true) (hcm0 : 0 < cm) (hcm : cm < 16)
    (hpr : checkPeelRestrict n P u v d w cm = true)
    (hres : checkRestrictPol n P Q w = true)
    (hbnd : certOBound cert = b)
    (hcert : checkCert4O (n - 1) Q [] nouts (outBasisOf nouts) cert = true)
    (prog : Restriction.Program k (oracleInputs n [u, v]) (outFam F (outBasisOf nouts))) :
    b + 1 ≤ k := by
  simp only [checkPeelRestrict, Bool.and_eq_true, Bool.not_eq_true'] at hpr
  rcases hpr with ⟨⟨⟨⟨⟨hdu, hdv⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩
  have hany : b0 cm = true ∨ b1 cm = true ∨ b2 cm = true ∨ b3 cm = true := by
    have h : ∀ x : Fin 16, 0 < x.val →
        b0 x.val = true ∨ b1 x.val = true ∨ b2 x.val = true ∨ b3 x.val = true := by decide
    exact h ⟨cm, hcm⟩ hcm0
  have prog4 : Restriction.Program k (oracleInputs n [u, v]) (outFam F [1, 2, 4, 8]) := by
    rcases hnouts with rfl | rfl
    · exact program_outFam_upgrade3 (h3 rfl) prog
    · exact prog
  obtain ⟨r, hkr, pr⟩ := peel_restrict_oracle_sound n hn P F hpol hwf u v w d hu hv hw0 hw
    (inSpan2_mem hin) hdu hdv (b0 cm) (b1 cm) (b2 cm) (b3 cm) hc0 hc1 hc2 hc3 hany prog4
  obtain ⟨hpolQ, hwfQ⟩ := checkRestrictPol_sound n hn P Q w hw0 hw hwf hres F hpol false
  have pr_sub : Restriction.Program r (rawInputs (n - 1))
      (outFam (fun o => Restriction.pull (restrictVecEmb n w false) (F o)) (outBasisOf nouts)) := by
    rcases hnouts with rfl | rfl
    · exact program_outFam_sub (fun g hg => by
        change g ∈ ([1, 2, 4] : List Nat) at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> simp) pr
    · exact pr
  have hlb := checkCert4O_sound (n - 1) (by omega) Q [] (fun _ h => by cases h) _ hpolQ hwfQ
    nouts (outBasisOf nouts) cert hcert (program_raw_to_oracle0 pr_sub)
  rw [hbnd] at hlb; omega

/-- **Normalized First-Gate Peeling (`peel_first_gate_norm`):**
    Peels the first gate of `Program (k + 1) (rawInputs n) T` into either a `k`-gate program
    over `rawInputs n`, OR a normalized plane `0 < a < b < xor11 a b < pow2 n` with exact
    wire `addWire`, `oracleInputs`, and all 3 hyperplane restrictions! -/
theorem peel_first_gate_norm (n : Nat) (hn : n ≤ 11) {k : Nat} {T : Family (Vec n)}
    (p : Restriction.Program (k + 1) (rawInputs n) T) :
    (Restriction.Program k (rawInputs n) T) ∨
    ∃ (a b : Nat) (ca cb : Bool),
      0 < a ∧ a < b ∧ b < xor11 a b ∧ xor11 a b < pow2 n ∧
      Restriction.Program k
        (addWire (rawInputs n) (mul (fun x => xor ca (dotVec n a x)) (fun x => xor cb (dotVec n b x)))) T ∧
      Restriction.Program k (oracleInputs n [a, b]) T ∧
      Restriction.Program k (rawInputs (n - 1)) (image (restrictVecEmb n a ca) T) ∧
      Restriction.Program k (rawInputs (n - 1)) (image (restrictVecEmb n b cb) T) ∧
      Restriction.Program k (rawInputs (n - 1)) (image (restrictVecEmb n (xor11 a b) (xor ca (xor cb true))) T) := by
  cases p with
  | @gate _ _ _ u v hu hv tail =>
    obtain ⟨w1, c1, hw1, rfl⟩ := aff_rawInputs_form n hn hu
    obtain ⟨w2, c2, hw2, rfl⟩ := aff_rawInputs_form n hn hv
    by_cases h10 : w1 = 0
    · left; subst h10
      apply program_image_id
      apply Restriction.discard tail id (fun f hf => .base f hf)
      have heq : Restriction.pull id (mul (fun x => xor c1 (dotVec n 0 x)) (fun x => xor c2 (dotVec n w2 x))) =
          if c1 then (fun x => xor c2 (dotVec n w2 x)) else (fun _ => false) := by
        funext x; simp only [Restriction.pull, mul, id, dotVec_zero]; cases c1 <;> simp
      rw [heq]; cases c1
      · exact .konst false
      · exact .add (.konst c2) (dotVec_aff n w2)
    · by_cases h20 : w2 = 0
      · left; subst h20
        apply program_image_id
        apply Restriction.discard tail id (fun f hf => .base f hf)
        have heq : Restriction.pull id (mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n 0 x))) =
            if c2 then (fun x => xor c1 (dotVec n w1 x)) else (fun _ => false) := by
          funext x; simp only [Restriction.pull, mul, id, dotVec_zero]; cases c2 <;> simp
        rw [heq]; cases c2
        · exact .konst false
        · exact .add (.konst c1) (dotVec_aff n w1)
      · by_cases heq12 : w1 = w2
        · left; subst heq12
          apply program_image_id
          apply Restriction.discard tail id (fun f hf => .base f hf)
          have heq : Restriction.pull id (mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n w1 x))) =
              if c1 == c2 then (fun x => xor c1 (dotVec n w1 x)) else (fun _ => false) := by
            funext x; simp only [Restriction.pull, mul, id]
            cases c1 <;> cases c2 <;> simp <;> cases dotVec n w1 x <;> rfl
          rw [heq]; cases (c1 == c2)
          · exact .konst false
          · exact .add (.konst c1) (dotVec_aff n w1)
        · right
          have hw10 : 0 < w1 := Nat.pos_of_ne_zero h10
          have hw20 : 0 < w2 := Nat.pos_of_ne_zero h20
          have hp2 : pow2 n ≤ 2048 := by rw [PolarOracleEngine.pow2_eq]; exact Nat.pow_le_pow_right (by omega) hn
          obtain ⟨a, b, ha0, hab, hbab, hltab, ha_in, hb_in, _, _, _, _⟩ :=
            normalize_plane_pair n w1 w2 hn hw10 hw1 hw20 hw2 heq12
          -- Pick ca, cb corresponding to a, b among {(w1, c1), (w2, c2), (w1^w2, c1^c2^1)}
          let c3 := xor c1 (xor c2 true)
          have hchoose : ∃ ca cb : Bool,
              mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n w2 x)) =
              mul (fun x => xor ca (dotVec n a x)) (fun x => xor cb (dotVec n b x)) := by
            have hne_ab : a ≠ b := by omega
            rcases ha_in with rfl | rfl | rfl <;> rcases hb_in with hb' | hb' | hb'
            · exact absurd hb'.symm hne_ab
            · subst hb'; exact ⟨c1, c2, rfl⟩
            · subst hb'; refine ⟨c1, c3, funext fun x => ?_⟩
              simp only [mul, c3, dotVec_xor11_left n hn]
              cases c1 <;> cases c2 <;> cases dotVec n a x <;> cases dotVec n w2 x <;> rfl
            · subst hb'; refine ⟨c2, c1, funext fun x => ?_⟩
              simp only [mul]; exact Bool.and_comm _ _
            · exact absurd hb'.symm hne_ab
            · subst hb'; refine ⟨c2, c3, funext fun x => ?_⟩
              simp only [mul, c3, dotVec_xor11_left n hn]
              cases c1 <;> cases c2 <;> cases dotVec n w1 x <;> cases dotVec n a x <;> rfl
            · subst hb'; refine ⟨c3, c1, funext fun x => ?_⟩
              simp only [mul, c3, dotVec_xor11_left n hn]
              cases c1 <;> cases c2 <;> cases dotVec n b x <;> cases dotVec n w2 x <;> rfl
            · subst hb'; refine ⟨c3, c2, funext fun x => ?_⟩
              simp only [mul, c3, dotVec_xor11_left n hn]
              cases c1 <;> cases c2 <;> cases dotVec n w1 x <;> cases dotVec n b x <;> rfl
            · exact absurd hb'.symm hne_ab
          obtain ⟨ca, cb, hmul_eq⟩ := hchoose
          have tailAB : Restriction.Program k
              (addWire (rawInputs n) (mul (fun x => xor ca (dotVec n a x)) (fun x => xor cb (dotVec n b x)))) T := by
            rw [← hmul_eq]; exact tail
          have ha_lt : a < pow2 n := by omega
          have hb_lt : b < pow2 n := by omega
          have hab0 : 0 < xor11 a b := by omega
          refine ⟨a, b, ca, cb, ha0, hab, hbab, hltab, tailAB, ?_, ?_, ?_, ?_⟩
          · apply program_image_id
            apply programPull tailAB id (C := oracleInputs n [a, b])
            rintro f (hf | rfl)
            · exact .base f (Or.inl hf)
            · refine .base _ (Or.inr fun x d hd => ?_)
              have hd1 := hd a (.head _)
              have hd2 := hd b (.tail _ (.head _))
              simp only [Restriction.pull, id, mul, dotVec_xor_right, hd1, hd2, Bool.xor_false]
          · apply Restriction.discard tailAB (restrictVecEmb n a ca)
              (by rintro f ⟨i, rfl⟩; exact restrictVecEmb_aff n a ca i)
            have hz : Restriction.pull (restrictVecEmb n a ca)
                (mul (fun x => xor ca (dotVec n a x)) (fun x => xor cb (dotVec n b x))) = fun _ => false := by
              funext y; simp only [Restriction.pull, mul, dotVec_restrictVecEmb n a hn ha0 ha_lt ca y]
              cases ca <;> simp
            rw [hz]; exact .konst false
          · apply Restriction.discard tailAB (restrictVecEmb n b cb)
              (by rintro f ⟨i, rfl⟩; exact restrictVecEmb_aff n b cb i)
            have hz : Restriction.pull (restrictVecEmb n b cb)
                (mul (fun x => xor ca (dotVec n a x)) (fun x => xor cb (dotVec n b x))) = fun _ => false := by
              funext y; simp only [Restriction.pull, mul, dotVec_restrictVecEmb n b hn (by omega) hb_lt cb y]
              cases cb <;> simp
            rw [hz]; exact .konst false
          · let w3 := xor11 a b
            let cw3 := xor ca (xor cb true)
            apply Restriction.discard tailAB (restrictVecEmb n w3 cw3)
              (by rintro f ⟨i, rfl⟩; exact restrictVecEmb_aff n w3 cw3 i)
            have hz : Restriction.pull (restrictVecEmb n w3 cw3)
                (mul (fun x => xor ca (dotVec n a x)) (fun x => xor cb (dotVec n b x))) = fun _ => false := by
              funext y; simp only [Restriction.pull, mul]
              have hd := dotVec_restrictVecEmb n w3 hn hab0 hltab cw3 y
              rw [dotVec_xor11_left n hn a b] at hd
              dsimp only [cw3] at hd
              revert hd
              generalize dotVec n a (restrictVecEmb n w3 cw3 y) = d1
              generalize dotVec n b (restrictVecEmb n w3 cw3 y) = d2
              cases ca <;> cases cb <;> cases d1 <;> cases d2 <;> decide
            rw [hz]; exact .konst false

/-! ### 2. Universal Algebraic Engines -/

/-- **Drop Oracle Output Lemma (`drop_oracle_output`):**
    If an output `h ∈ T` is NOT already affine over the initial basis `C`,
    then giving `h` as a free oracle wire saves at least `1` multiplication gate. -/
theorem drop_oracle_output {X : Type} {k : Nat} {C T : Family X}
    (h : Signal X) (hTh : T h) (hnotAff : ¬ Restriction.Aff C h)
    (p : Restriction.Program k C T) :
    ∃ r, k = r + 1 ∧ Restriction.Program r (addWire C h) T := by
  induction p with
  | done hT => exact absurd (hT h hTh) hnotAff
  | @gate m B _ u v hu hv tail ih =>
    by_cases hIn : Restriction.Aff (addWire B (mul u v)) h
    · obtain ⟨a, b, hb, heq⟩ := lastCoeff hIn
      cases a with
      | false =>
        have hbh : h = b := by funext x; have := congrFun heq x; simpa using this
        rw [hbh] at hnotAff; exact absurd hb hnotAff
      | true =>
        have hmul : mul u v = plus h b := by
          funext x; have := congrFun heq x
          simp only [plus] at this ⊢
          rw [this]; cases mul u v x <;> cases b x <;> rfl
        have hp := Restriction.discard tail id
          (fun f hf => .base f (Or.inl hf))
          (show Restriction.Aff (addWire B h) (Restriction.pull id (mul u v)) by
            change Restriction.Aff (addWire B h) (mul u v)
            rw [hmul]
            exact .add (.base h (Or.inr rfl)) (affPull' (B := B) hb id (fun f hf => .base f (Or.inl hf))))
        exact ⟨m, rfl, program_image_id hp⟩
    · obtain ⟨r, hmr, pr⟩ := ih hTh hIn
      have pr' : Restriction.Program r (addWire (addWire B h) (mul u v)) _ :=
        program_image_id (programPull pr id (C := addWire (addWire B h) (mul u v)) (by
          rintro f ((hf | rfl) | rfl)
          · exact .base f (Or.inl (Or.inl hf))
          · exact .base _ (Or.inr rfl)
          · exact .base _ (Or.inl (Or.inr rfl))))
      have hu' : Restriction.Aff (addWire B h) u :=
        affPull' (B := B) hu id (fun f hf => .base f (Or.inl hf))
      have hv' : Restriction.Aff (addWire B h) v :=
        affPull' (B := B) hv id (fun f hf => .base f (Or.inl hf))
      exact ⟨r + 1, by omega, .gate hu' hv' pr'⟩

/-- **Collapse Second Gate Lemma (`collapse_second_gate`):**
    Given `Program (k + 1) (addWire (rawInputs n) g1) T` where `g1` is a product of two
    affine forms `(w1, w2)`:
    - Either the next gate `G2` is redundant, leaving `Program k (oracleInputs n [w1, w2]) T`,
    - Or there is a nonzero hyperplane `⟨w, z⟩ = cw` killing `G2`, leaving
      `Program k (addWire (rawInputs (n - 1)) (pull emb g1)) (image emb T)`. -/
theorem collapse_second_gate (n : Nat) (hn : n ≤ 11) {k : Nat} {T : Family (Vec n)}
    (w1 w2 : Nat) (c1 c2 : Bool)
    (tail1 : Restriction.Program (k + 1)
      (addWire (rawInputs n) (mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n w2 x)))) T) :
    (Restriction.Program k (oracleInputs n [w1, w2]) T) ∨
    (∃ (w : Nat) (cw : Bool), 0 < w ∧ w < pow2 n ∧
      Restriction.Program k
        (addWire (rawInputs (n - 1))
          (Restriction.pull (restrictVecEmb n w cw)
            (mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n w2 x)))))
        (image (restrictVecEmb n w cw) T)) := by
  let g1 : Signal (Vec n) :=
    mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n w2 x))
  have hg1_oracle : ∀ f, addWire (rawInputs n) g1 f → Restriction.Aff (oracleInputs n [w1, w2]) f := by
    rintro f (hf | rfl)
    · exact .base f (Or.inl hf)
    · refine .base g1 (Or.inr fun x d hd => ?_)
      have hd1 := hd w1 (.head _)
      have hd2 := hd w2 (.tail _ (.head _))
      simp only [g1, mul, dotVec_xor_right, hd1, hd2, Bool.xor_false]
  cases tail1 with
  | @gate _ _ _ f1 f2 hf1 hf2 tail2 =>
    obtain ⟨a1, b1, hb1, hfe1⟩ := lastCoeff hf1
    obtain ⟨a2, b2, hb2, hfe2⟩ := lastCoeff hf2
    obtain ⟨u1, d1, hu1, hb1_eq⟩ := aff_rawInputs_form n hn hb1
    obtain ⟨u2, d2, hu2, hb2_eq⟩ := aff_rawInputs_form n hn hb2
    have hRed : Restriction.Aff (addWire (rawInputs n) g1) (mul f1 f2) →
        Restriction.Program k (oracleInputs n [w1, w2]) T := fun haff => by
      have hp := Restriction.discard tail2 id (fun f hf => .base f hf)
        (show Restriction.Aff (addWire (rawInputs n) g1) (Restriction.pull id (mul f1 f2)) from haff)
      exact program_image_id (programPull (program_image_id hp) id hg1_oracle)
    have hKill : ∀ (w : Nat) (cw : Bool), 0 < w → w < pow2 n →
        Restriction.pull (restrictVecEmb n w cw) (mul f1 f2) = (fun _ => false) →
        Restriction.Program k
          (addWire (rawInputs (n - 1)) (Restriction.pull (restrictVecEmb n w cw) g1))
          (image (restrictVecEmb n w cw) T) := fun w cw hw0 hw hzero => by
      apply Restriction.discard tail2 (restrictVecEmb n w cw) (by
        rintro f (⟨i, rfl⟩ | rfl)
        · exact affPull' (B := rawInputs (n - 1)) (restrictVecEmb_aff n w cw i) id
            (fun g hg => .base g (Or.inl hg))
        · exact .base _ (Or.inr rfl))
      rw [hzero]; exact .konst false
    have hf1_eq : ∀ x, f1 x = xor (if a1 then g1 x else false) (xor d1 (dotVec n u1 x)) := fun x => by
      have := congrFun hfe1 x; rw [hb1_eq] at this; exact this
    have hf2_eq : ∀ x, f2 x = xor (if a2 then g1 x else false) (xor d2 (dotVec n u2 x)) := fun x => by
      have := congrFun hfe2 x; rw [hb2_eq] at this; exact this
    cases a1 <;> cases a2
    · by_cases hu10 : u1 = 0
      · left; apply hRed; subst hu10
        have heq : mul f1 f2 = if d1 then f2 else fun _ => false := by
          funext x; simp only [mul, hf1_eq, dotVec_zero]; cases d1 <;> simp
        rw [heq]; cases d1; exact .konst false; exact hf2
      · right; refine ⟨u1, d1, Nat.pos_of_ne_zero hu10, hu1, hKill u1 d1 (Nat.pos_of_ne_zero hu10) hu1 ?_⟩
        funext y; simp only [Restriction.pull, mul, hf1_eq, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
        rw [dotVec_restrictVecEmb n u1 hn (Nat.pos_of_ne_zero hu10) hu1 d1 y]
        cases d1 <;> simp
    · by_cases hu10 : u1 = 0
      · left; apply hRed; subst hu10
        have heq : mul f1 f2 = if d1 then f2 else fun _ => false := by
          funext x; simp only [mul, hf1_eq, dotVec_zero]; cases d1 <;> simp
        rw [heq]; cases d1; exact .konst false; exact hf2
      · right; refine ⟨u1, d1, Nat.pos_of_ne_zero hu10, hu1, hKill u1 d1 (Nat.pos_of_ne_zero hu10) hu1 ?_⟩
        funext y; simp only [Restriction.pull, mul, hf1_eq, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
        rw [dotVec_restrictVecEmb n u1 hn (Nat.pos_of_ne_zero hu10) hu1 d1 y]
        cases d1 <;> simp
    · by_cases hu20 : u2 = 0
      · left; apply hRed; subst hu20
        have heq : mul f1 f2 = if d2 then f1 else fun _ => false := by
          funext x; simp only [mul, hf2_eq, dotVec_zero]; cases d2 <;> simp
        rw [heq]; cases d2; exact .konst false; exact hf1
      · right; refine ⟨u2, d2, Nat.pos_of_ne_zero hu20, hu2, hKill u2 d2 (Nat.pos_of_ne_zero hu20) hu2 ?_⟩
        funext y; simp only [Restriction.pull, mul, hf2_eq, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
        rw [dotVec_restrictVecEmb n u2 hn (Nat.pos_of_ne_zero hu20) hu2 d2 y]
        cases d2 <;> simp
    · by_cases heq12 : u1 = u2
      · left; apply hRed; subst heq12
        by_cases hd : d1 = d2
        · subst hd
          have heq : mul f1 f2 = f1 := funext fun x => by
            simp only [mul, hf1_eq, hf2_eq, ↓reduceIte]
            cases g1 x <;> cases d1 <;> cases dotVec n u1 x <;> rfl
          rw [heq]; exact hf1
        · have heq : mul f1 f2 = fun _ => false := funext fun x => by
            simp only [mul, hf1_eq, hf2_eq, ↓reduceIte]
            cases d1 <;> cases d2 <;> try exact absurd rfl hd
            all_goals cases g1 x <;> cases dotVec n u1 x <;> rfl
          rw [heq]; exact .konst false
      · right
        let w := xor11 u1 u2
        let cw := xor d1 (xor d2 true)
        have hp2 : pow2 n ≤ 2048 := by rw [PolarOracleEngine.pow2_eq]; exact Nat.pow_le_pow_right (by omega) hn
        have hw0 : 0 < w := xor11_pos_of_ne u1 u2 (by omega) (by omega) heq12
        have hw : w < pow2 n := xor11_lt_pow2 n u1 u2 hn hu1 hu2
        refine ⟨w, cw, hw0, hw, hKill w cw hw0 hw ?_⟩
        funext y; simp only [Restriction.pull, mul, hf1_eq, hf2_eq, ↓reduceIte]
        have hd := dotVec_restrictVecEmb n w hn hw0 hw cw y
        rw [dotVec_xor11_left n hn u1 u2] at hd
        dsimp only [cw] at hd
        revert hd
        generalize g1 (restrictVecEmb n w cw y) = gv
        generalize dotVec n u1 (restrictVecEmb n w cw y) = v1
        generalize dotVec n u2 (restrictVecEmb n w cw y) = v2
        cases gv <;> cases d1 <;> cases d2 <;> cases v1 <;> cases v2 <;> decide

theorem addWire_pull_gate_to_oracle (n : Nat) (hn : n ≤ 11) {k : Nat} {T : Family (Vec (n - 1))}
    (w1 w2 w : Nat) (c1 c2 cw : Bool) (_hw1 : w1 < pow2 n) (_hw2 : w2 < pow2 n)
    (hw0 : 0 < w) (hw : w < pow2 n)
    (p : Restriction.Program k
      (addWire (rawInputs (n - 1))
        (Restriction.pull (restrictVecEmb n w cw)
          (mul (fun x => xor c1 (dotVec n w1 x)) (fun x => xor c2 (dotVec n w2 x))))) T) :
    Restriction.Program k
      (oracleInputs (n - 1)
        (let ru := restrictForm n w w1; let rv := restrictForm n w w2
         if (ru != 0) && (rv != 0) && (ru != rv) then [ru, rv] else [])) T := by
  let ru := restrictForm n w w1
  let rv := restrictForm n w w2
  have hru : ru < pow2 (n - 1) := restrictForm_lt n w w1 hn hw0 hw
  have hrv : rv < pow2 (n - 1) := restrictForm_lt n w w2 hn hw0 hw
  have hp_or : Restriction.Program k (oracleInputs (n - 1) [ru, rv]) T := by
    apply program_image_id
    apply programPull p id (C := oracleInputs (n - 1) [ru, rv])
    rintro f (hf | rfl)
    · exact .base f (Or.inl hf)
    · refine .base _ (Or.inr fun y d hd => ?_)
      have hd1 := hd ru (.head _)
      have hd2 := hd rv (.tail _ (.head _))
      simp only [Restriction.pull, id, mul,
        dotVec_pull_restrictVecEmb n w w1 hn hw0 hw cw,
        dotVec_pull_restrictVecEmb n w w2 hn hw0 hw cw,
        dotVec_xor_right]
      change ((c1 ^^ (bit11 w1 (ctz11 w) && cw ^^ (dotVec (n - 1) ru y ^^ dotVec (n - 1) ru d))) &&
              (c2 ^^ (bit11 w2 (ctz11 w) && cw ^^ (dotVec (n - 1) rv y ^^ dotVec (n - 1) rv d)))) =
             ((c1 ^^ (bit11 w1 (ctz11 w) && cw ^^ dotVec (n - 1) ru y)) &&
              (c2 ^^ (bit11 w2 (ctz11 w) && cw ^^ dotVec (n - 1) rv y)))
      rw [hd1, hd2, Bool.xor_false, Bool.xor_false]
  by_cases hnd : ((ru != 0) && (rv != 0) && (ru != rv)) = true
  · change Restriction.Program k (oracleInputs (n - 1) (if (ru != 0) && (rv != 0) && (ru != rv) then [ru, rv] else [])) T
    rw [hnd]; exact hp_or
  · change Restriction.Program k (oracleInputs (n - 1) (if (ru != 0) && (rv != 0) && (ru != rv) then [ru, rv] else [])) T
    have hndf : ((ru != 0) && (rv != 0) && (ru != rv)) = false := by
      cases h : ((ru != 0) && (rv != 0) && (ru != rv)) <;> simp_all
    rw [hndf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hdeg : ru = 0 ∨ rv = 0 ∨ ru = rv := by
      by_cases h1 : ru = 0
      · exact Or.inl h1
      · by_cases h2 : rv = 0
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : ru = rv
          · exact Or.inr (Or.inr h3)
          · exfalso
            have : ((ru != 0) && (rv != 0) && (ru != rv)) = true := by
              simp [bne_iff_ne, h1, h2, h3]
            exact hnd this
    exact program_raw_to_oracle0 (program_oracle_rank1_to_raw (by omega) ru rv hru hrv hdeg hp_or)

/-- **Two-Gate Kill-All-But-MC2 Lemma (`two_gates_kill_all_but_mc2`):**
    If 2 gates over `C0` compute `{fA, fB}`, and an embedding `emb : Vec m → Vec n`
    makes every wire in `C0` and `fA` affine over `rawInputs m`, while `fA ∉ Aff C0`
    and `pull emb fB` cannot be computed in 1 gate over `rawInputs m`, then `False`. -/
theorem two_gates_kill_all_but_mc2 {n m : Nat} {C0 : Family (Vec n)}
    (fA fB : Signal (Vec n)) (emb : Vec m → Vec n)
    (hC0 : ∀ g, C0 g → Restriction.Aff (rawInputs m) (Restriction.pull emb g))
    (hA_emb : Restriction.Aff (rawInputs m) (Restriction.pull emb fA))
    (hA_not : ¬ Restriction.Aff C0 fA)
    (hB_mc2 : ¬ Restriction.Program 1 (rawInputs m) (fun f => f = Restriction.pull emb fB))
    (p : Restriction.Program 2 C0 (fun f => f = fA ∨ f = fB)) : False := by
  cases p with
  | @gate _ _ _ u1 v1 hu1 hv1 tail1 =>
    let G1 := mul u1 v1
    let C1 := addWire C0 G1
    cases tail1 with
    | @gate _ _ _ u2 v2 hu2 hv2 tail2 =>
      let G2 := mul u2 v2
      cases tail2 with
      | done hT =>
        have hTA : Restriction.Aff (addWire C1 G2) fA := hT fA (Or.inl rfl)
        have hTB : Restriction.Aff (addWire C1 G2) fB := hT fB (Or.inr rfl)
        obtain ⟨aA, bA, hbA, heqA⟩ := lastCoeff hTA
        obtain ⟨aB, bB, hbB, heqB⟩ := lastCoeff hTB
        cases aB with
        | false =>
          have hB1 : Restriction.Aff C1 fB := by
            have : fB = bB := funext fun x => by simpa using congrFun heqB x
            rw [this]; exact hbB
          have p1 : Restriction.Program 1 C0 (fun f => f = fB) :=
            .gate hu1 hv1 (.done (by rintro _ rfl; exact hB1))
          have p1m : Restriction.Program 1 (rawInputs m) (fun f => f = Restriction.pull emb fB) :=
            decode (programPull p1 emb hC0) (by rintro _ rfl; exact .base _ ⟨fB, rfl, rfl⟩)
          exact hB_mc2 p1m
        | true =>
          cases aA with
          | true =>
            have hAB1 : Restriction.Aff C1 (plus fA fB) := by
              have : plus fA fB = plus bA bB := funext fun x => by
                simp only [plus]; rw [congrFun heqA x, congrFun heqB x]
                cases G2 x <;> cases bA x <;> cases bB x <;> rfl
              rw [this]; exact .add hbA hbB
            have p1 : Restriction.Program 1 C0 (fun f => f = plus fA fB) :=
              .gate hu1 hv1 (.done (by rintro _ rfl; exact hAB1))
            exact hB_mc2 (decodeWithInputs (programPull p1 emb hC0) (by
              rintro _ rfl
              have : Restriction.pull emb fB = plus (Restriction.pull emb fA) (Restriction.pull emb (plus fA fB)) := by
                funext y; simp only [Restriction.pull, plus]; cases fA (emb y) <;> cases fB (emb y) <;> rfl
              rw [this]
              exact .add
                (affPull' (B := rawInputs m) hA_emb id (fun f hf => .base f (Or.inl hf)))
                (.base _ (Or.inr ⟨plus fA fB, rfl, rfl⟩))))
          | false =>
            have hA1 : Restriction.Aff C1 fA := by
              have : fA = bA := funext fun x => by simpa using congrFun heqA x
              rw [this]; exact hbA
            obtain ⟨c1, d0, hd0, heq1⟩ := lastCoeff hA1
            cases c1 with
            | false =>
              have : fA = d0 := funext fun x => by simpa using congrFun heq1 x
              rw [this] at hA_not; exact hA_not hd0
            | true =>
              have hG1_eq : G1 = plus fA d0 := funext fun x => by
                simp only [plus]; rw [congrFun heq1 x]; cases G1 x <;> cases d0 x <;> rfl
              have hC1_emb : ∀ g, C1 g → Restriction.Aff (rawInputs m) (Restriction.pull emb g) := by
                rintro g (hg | rfl)
                · exact hC0 g hg
                · change Restriction.Aff (rawInputs m) (Restriction.pull emb G1)
                  rw [hG1_eq]
                  exact .add hA_emb (affPull' (B := C0) hd0 emb hC0)
              have p1 : Restriction.Program 1 C1 (fun f => f = fB) :=
                .gate hu2 hv2 (.done (by rintro _ rfl; exact hTB))
              have p1m : Restriction.Program 1 (rawInputs m) (fun f => f = Restriction.pull emb fB) :=
                decode (programPull p1 emb hC1_emb) (by rintro _ rfl; exact .base _ ⟨fB, rfl, rfl⟩)
              exact hB_mc2 p1m

/-! ### 3. Pure-Proof Tree Soundness (`checkPureProof_sound`) -/

theorem checkPureProof_sound :
    ∀ (fuel n nouts target : Nat) (P : Pol4Data)
      (skipP : List (Nat × Nat)) (pr : PureProof)
      (F : Fin 4 → Signal (Vec n)),
      n ≤ 11 →
      2 + fuel ≤ n →
      1 + fuel ≤ target →
      (nouts = 3 ∨ nouts = 4) →
      (nouts = 3 → F 3 = fun _ => false) →
      HasPolar4 n P F →
      Pol4WF n P →
      checkPureProof fuel n nouts target P [] skipP pr = true →
      (∀ (u v : Nat) (c1 c2 : Bool) (r : Nat),
        (u, v) ∈ skipP → 0 < u → u < v → v < xor11 u v → xor11 u v < pow2 n →
        Restriction.Program r
          (addWire (rawInputs n) (mul (fun x => xor c1 (dotVec n u x)) (fun x => xor c2 (dotVec n v x))))
          (outFam F (outBasisOf nouts)) →
        Restriction.Program r (oracleInputs n [u, v]) (outFam F (outBasisOf nouts)) →
        Restriction.Program r (rawInputs (n - 1))
          (image (restrictVecEmb n u c1) (outFam F (outBasisOf nouts))) →
        Restriction.Program r (rawInputs (n - 1))
          (image (restrictVecEmb n v c2) (outFam F (outBasisOf nouts))) →
        Restriction.Program r (rawInputs (n - 1))
          (image (restrictVecEmb n (xor11 u v) (xor c1 (xor c2 true))) (outFam F (outBasisOf nouts))) →
        target - 1 ≤ r) →
      ∀ {k : Nat}, Restriction.Program k (rawInputs n) (outFam F (outBasisOf nouts)) →
      target ≤ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro n nouts target P skipP pr F hn _ _ _ _ hpol hwf hchk _ k prog
    cases pr with
    | dp c =>
      simp only [checkPureProof, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hlb := checkCert4O_sound n hn P [] (fun _ h => by cases h) F hpol hwf
        nouts (outBasisOf nouts) c hchk.2 (program_raw_to_oracle0 prog)
      exact Nat.le_trans hchk.1 hlb
    | d1 _ _ => cases hchk
  | succ f ih =>
    intro n nouts target P skipP pr F hn hn_min ht_min hnouts h3 hpol hwf hchk hskip
    cases pr with
    | dp c =>
      intro k prog
      simp only [checkPureProof, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hlb := checkCert4O_sound n hn P [] (fun _ h => by cases h) F hpol hwf
        nouts (outBasisOf nouts) c hchk.2 (program_raw_to_oracle0 prog)
      exact Nat.le_trans hchk.1 hlb
    | d1 wCerts pCerts =>
      simp only [checkPureProof, Bool.and_eq_true, List.all_eq_true] at hchk
      rcases hchk with ⟨⟨hwAll, hPlaneCov⟩, hpAll⟩
      have hKilledSound : ∀ (w : Nat) (cw : Bool) {r : Nat},
          hasPureW wCerts w = true →
          Restriction.Program r (rawInputs (n - 1))
            (image (restrictVecEmb n w cw) (outFam F (outBasisOf nouts))) →
          target - 1 ≤ r := by
        intro w cw r hhas prW
        simp only [hasPureW, List.any_eq_true, beq_iff_eq] at hhas
        obtain ⟨⟨w', Q, sub⟩, hmem, rfl⟩ := hhas
        have he := hwAll (w', Q, sub) hmem
        simp only [decide_eq_true_eq] at he
        rcases he with ⟨⟨⟨hw0, hwlt⟩, hres⟩, hsub⟩
        obtain ⟨hpolQ, hwfQ⟩ := checkRestrictPol_sound n hn P Q w' hw0 hwlt hwf hres F hpol cw
        have h3' : nouts = 3 → Restriction.pull (restrictVecEmb n w' cw) (F 3) = fun _ => false := fun hn3 => by
          funext y; simp [Restriction.pull, h3 hn3]
        have prW' : Restriction.Program r (rawInputs (n - 1))
            (outFam (fun b => Restriction.pull (restrictVecEmb n w' cw) (F b)) (outBasisOf nouts)) := by
          apply decode prW
          rintro _ ⟨g, hg, rfl⟩
          refine .base _ ⟨comb4 F g, ⟨g, hg, rfl⟩, funext fun y => by simp [Restriction.pull, comb4]⟩
        exact ih (n - 1) nouts (target - 1) Q [] sub
          (fun b => Restriction.pull (restrictVecEmb n w' cw) (F b))
          (by omega) (by omega) (by omega) hnouts h3' hpolQ hwfQ hsub
          (fun _ _ _ _ _ h => by cases h) prW'
      have hPlaneSound : ∀ (u v : Nat) (c1 c2 : Bool) {r : Nat},
          hasPureP pCerts u v = true →
          Restriction.Program r (oracleInputs n [u, v]) (outFam F (outBasisOf nouts)) →
          Restriction.Program r (rawInputs (n - 1))
            (image (restrictVecEmb n u c1) (outFam F (outBasisOf nouts))) →
          Restriction.Program r (rawInputs (n - 1))
            (image (restrictVecEmb n v c2) (outFam F (outBasisOf nouts))) →
          Restriction.Program r (rawInputs (n - 1))
            (image (restrictVecEmb n (xor11 u v) (xor c1 (xor c2 true))) (outFam F (outBasisOf nouts))) →
          target - 1 ≤ r := by
        intro u v c1 c2 r hhas pOr pU pV pUV
        simp only [hasPureP, List.any_eq_true] at hhas
        obtain ⟨pl, hmem, hmatch⟩ := hhas
        have hpl := hpAll pl hmem
        cases pl with
        | dp a b cert =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          rcases hmatch with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hpl
          rcases hpl with ⟨⟨⟨⟨⟨⟨_, ha⟩, _⟩, hb⟩, _⟩, hbnd⟩, hcert⟩
          have hlb := checkCert4O_sound n hn P [a, b]
            (fun wf hwf' => by simp at hwf'; rcases hwf' with rfl | rfl <;> assumption)
            F hpol hwf nouts (outBasisOf nouts) cert hcert pOr
          exact Nat.le_trans hbnd hlb
        | pr a b d w cm prQ cert =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          rcases hmatch with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hpl
          rcases hpl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ha⟩, _⟩, hb⟩, _⟩, hw0⟩, hw⟩, hin⟩, _⟩, _⟩, hcm0⟩, hcm⟩, hpr⟩, hres⟩, hbnd⟩, hcert⟩
          have hlb := checkPeelRestrict_elim hn P prQ F hpol hwf hnouts h3 a b d w cm cert
            ha hb hw0 hw hin hcm0 hcm hpr hres rfl hcert pOr
          omega
        | col a b colW colQ sub =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          rcases hmatch with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hpl
          rcases hpl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hw0⟩, hw⟩, hin⟩, hres⟩, hsub⟩
          have hchoose : ∃ cw : Bool, Restriction.Program r (rawInputs (n - 1))
              (image (restrictVecEmb n colW cw) (outFam F (outBasisOf nouts))) := by
            rcases inSpan2_mem hin with rfl | rfl | rfl
            · exact ⟨c1, pU⟩
            · exact ⟨c2, pV⟩
            · exact ⟨xor c1 (xor c2 true), pUV⟩
          obtain ⟨cw, prW⟩ := hchoose
          obtain ⟨hpolQ, hwfQ⟩ := checkRestrictPol_sound n hn P colQ colW hw0 hw hwf hres F hpol cw
          have h3' : nouts = 3 → Restriction.pull (restrictVecEmb n colW cw) (F 3) = fun _ => false := fun hn3 => by
            funext y; simp [Restriction.pull, h3 hn3]
          have prW' : Restriction.Program r (rawInputs (n - 1))
              (outFam (fun b => Restriction.pull (restrictVecEmb n colW cw) (F b)) (outBasisOf nouts)) := by
            apply decode prW
            rintro _ ⟨g, hg, rfl⟩
            refine .base _ ⟨comb4 F g, ⟨g, hg, rfl⟩, funext fun y => by simp [Restriction.pull, comb4]⟩
          exact ih (n - 1) nouts (target - 1) colQ [] sub
            (fun b => Restriction.pull (restrictVecEmb n colW cw) (F b))
            (by omega) (by omega) (by omega) hnouts h3' hpolQ hwfQ hsub
            (fun _ _ _ _ _ h => by cases h) prW'
      have hCaseAB : ∀ (a b : Nat) (ca cb : Bool) {r : Nat},
          0 < a → a < b → b < xor11 a b → xor11 a b < pow2 n →
          Restriction.Program r
            (addWire (rawInputs n) (mul (fun x => xor ca (dotVec n a x)) (fun x => xor cb (dotVec n b x))))
            (outFam F (outBasisOf nouts)) →
          Restriction.Program r (oracleInputs n [a, b]) (outFam F (outBasisOf nouts)) →
          Restriction.Program r (rawInputs (n - 1))
            (image (restrictVecEmb n a ca) (outFam F (outBasisOf nouts))) →
          Restriction.Program r (rawInputs (n - 1))
            (image (restrictVecEmb n b cb) (outFam F (outBasisOf nouts))) →
          Restriction.Program r (rawInputs (n - 1))
            (image (restrictVecEmb n (xor11 a b) (xor ca (xor cb true))) (outFam F (outBasisOf nouts))) →
          target - 1 ≤ r := by
        intro a b ca cb r ha0 hab hbab hltab pAW pOr pA pB pAB
        by_cases hka : hasPureW wCerts a = true
        · exact hKilledSound a ca hka pA
        · by_cases hkb : hasPureW wCerts b = true
          · exact hKilledSound b cb hkb pB
          · by_cases hkab : hasPureW wCerts (xor11 a b) = true
            · exact hKilledSound (xor11 a b) (xor ca (xor cb true)) hkab pAB
            · have hkaf : hasPureW wCerts a = false := by cases h : hasPureW wCerts a with | false => rfl | true => exact absurd h hka
              have hkbf : hasPureW wCerts b = false := by cases h : hasPureW wCerts b with | false => rfl | true => exact absurd h hkb
              have hkabf : hasPureW wCerts (xor11 a b) = false := by cases h : hasPureW wCerts (xor11 a b) with | false => rfl | true => exact absurd h hkab
              have hrow := checkRangeBin_sound
                (checkPurePlaneRow (pow2 n) n (fun w => ([] : List Nat).contains w || hasPureW wCerts w) pCerts skipP)
                n 1 (pow2 n) a (by omega) hPlaneCov ha0 (by omega)
              simp only [checkPurePlaneRow, List.contains_nil, Bool.false_or, hkaf, Bool.false_eq_true, ↓reduceIte] at hrow
              have hcell := checkRangeBin_sound _ n (a + 1) (pow2 n) b (by omega) hrow (by omega) (by omega)
              simp only [show decide (b < xor11 a b) = true from decide_eq_true hbab,
                hkbf, hkabf, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.or_eq_true] at hcell
              rcases hcell with hsk | hhp
              · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hsk
                obtain ⟨⟨a', b'⟩, hmem, ha', hb'⟩ := hsk
                dsimp only at ha' hb'
                rw [ha', hb'] at hmem
                exact hskip a b ca cb r hmem ha0 hab hbab hltab pAW pOr pA pB pAB
              · exact hPlaneSound a b ca cb hhp pOr pA pB pAB
      intro k
      induction k with
      | zero =>
        intro prog0
        have hp2_ge4 : 4 ≤ pow2 n := by
          rw [PolarOracleEngine.pow2_eq]; exact Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
        have h0res : ∀ (w : Nat) (cw : Bool),
            Restriction.Program 0 (rawInputs (n - 1))
              (image (restrictVecEmb n w cw) (outFam F (outBasisOf nouts))) := fun w cw =>
          programPull prog0 (restrictVecEmb n w cw) (by rintro _ ⟨i, rfl⟩; exact restrictVecEmb_aff n w cw i)
        have h0or : Restriction.Program 0 (oracleInputs n [1, 2]) (outFam F (outBasisOf nouts)) :=
          program_image_id (programPull prog0 id (fun f hf => .base f (Or.inl hf)))
        have h0aw : Restriction.Program 0
            (addWire (rawInputs n) (mul (fun x => xor false (dotVec n 1 x)) (fun x => xor false (dotVec n 2 x))))
            (outFam F (outBasisOf nouts)) :=
          program_image_id (programPull prog0 id (fun f hf => .base f (Or.inl hf)))
        have hlt := hCaseAB 1 2 false false (by omega) (by omega) (by decide) (by change 3 < pow2 n; omega)
          h0aw h0or (h0res 1 false) (h0res 2 false) (h0res 3 true)
        omega
      | succ k' ihk =>
        intro prog
        rcases peel_first_gate_norm n hn prog with hsmall |
          ⟨a, b, ca, cb, ha0, hab, hbab, hltab, pAW, pOr, pA, pB, pAB⟩
        · exact Nat.le_trans (ihk hsmall) (Nat.le_succ k')
        · have hlb := hCaseAB a b ca cb ha0 hab hbab hltab pAW pOr pA pB pAB
          omega

/-! ### 4. Degree-3 Finite Difference, Rank-≤-2 Polar, and 3-Outs-in-3-Gates -/

def finDiff3 {n : Nat} (f : Signal (Vec n)) (x y z : Vec n) : Bool :=
  xor (xor (xor (f (xorVec x (xorVec y z))) (f (xorVec x y)))
           (xor (f (xorVec x z)) (f (xorVec y z))))
      (xor (xor (f x) (f y)) (xor (f z) (f (zeroVec n))))

theorem finDiff3_xor {n : Nat} (f g : Signal (Vec n)) (x y z : Vec n) :
    finDiff3 (fun u => xor (f u) (g u)) x y z = xor (finDiff3 f x y z) (finDiff3 g x y z) := by
  simp only [finDiff3]
  generalize f (xorVec x (xorVec y z)) = a0; generalize g (xorVec x (xorVec y z)) = b0
  generalize f (xorVec x y) = a1; generalize g (xorVec x y) = b1
  generalize f (xorVec x z) = a2; generalize g (xorVec x z) = b2
  generalize f (xorVec y z) = a3; generalize g (xorVec y z) = b3
  generalize f x = a4; generalize g x = b4
  generalize f y = a5; generalize g y = b5
  generalize f z = a6; generalize g z = b6
  generalize f (zeroVec n) = a7; generalize g (zeroVec n) = b7
  have h8 : ∀ p0 p1 p2 p3 q0 q1 q2 q3 : Bool,
      xor (xor (xor p0 q0) (xor p1 q1)) (xor (xor p2 q2) (xor p3 q3)) =
      xor (xor (xor p0 p1) (xor p2 p3)) (xor (xor q0 q1) (xor q2 q3)) := by decide
  rw [h8 a0 a1 a2 a3 b0 b1 b2 b3, h8 a4 a5 a6 a7 b4 b5 b6 b7]
  have h4 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor p r) (xor q s) := by decide
  exact h4 _ _ _ _

theorem finDiff3_of_quad {n : Nat} (f : Signal (Vec n))
    (B : Vec n → Vec n → Bool)
    (hpol : ∀ u v : Vec n, xor (xor (f (xorVec u v)) (f u)) (xor (f v) (f (zeroVec n))) = B u v)
    (hBlin : ∀ u1 u2 v : Vec n, B (xorVec u1 u2) v = xor (B u1 v) (B u2 v))
    (x y z : Vec n) : finDiff3 f x y z = false := by
  have h1 := hpol (xorVec x y) z
  have h2 := hpol x z
  have h3 := hpol y z
  have hl := hBlin x y z
  have hassoc : xorVec (xorVec x y) z = xorVec x (xorVec y z) := by
    funext i; simp only [xorVec, Bool.xor_assoc]
  rw [hassoc] at h1
  simp only [finDiff3]
  have hcomb : xor (xor (B (xorVec x y) z) (B x z)) (B y z) = false := by
    rw [hl]; cases B x z <;> cases B y z <;> rfl
  rw [← h1, ← h2, ← h3] at hcomb
  revert hcomb
  generalize f (xorVec x (xorVec y z)) = a0; generalize f (xorVec x y) = a1
  generalize f (xorVec x z) = a2; generalize f (xorVec y z) = a3
  generalize f x = a4; generalize f y = a5; generalize f z = a6; generalize f (zeroVec n) = a7
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
  cases a4 <;> cases a5 <;> cases a6 <;> cases a7 <;> decide

theorem finDiff3_aff {n : Nat} (f : Signal (Vec n)) (haff : Restriction.Aff (rawInputs n) f)
    (x y z : Vec n) : finDiff3 f x y z = false := by
  have hpol : ∀ u v : Vec n, xor (xor (f (xorVec u v)) (f u)) (xor (f v) (f (zeroVec n))) = false := by
    induction haff with
    | konst c => intro _ _; cases c <;> rfl
    | base g hg =>
      rcases hg with ⟨i, rfl⟩
      intro u v; simp only [xorVec, zeroVec]; cases u i <;> cases v i <;> rfl
    | add _ _ ih1 ih2 =>
      intro u v; simp only [plus]
      have hcomm : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
          xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
          xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
      rw [hcomm, ih1 u v, ih2 u v]; rfl
  exact finDiff3_of_quad f (fun _ _ => false) hpol (fun _ _ _ => rfl) x y z

theorem finDiff3_mul_aff {n : Nat} (hn : n ≤ 11) (u v : Signal (Vec n))
    (hu : Restriction.Aff (rawInputs n) u) (hv : Restriction.Aff (rawInputs n) v)
    (x y z : Vec n) : finDiff3 (mul u v) x y z = false := by
  obtain ⟨wu, cu, _, rfl⟩ := aff_rawInputs_form n hn hu
  obtain ⟨wv, cv, _, rfl⟩ := aff_rawInputs_form n hn hv
  apply finDiff3_of_quad (mul _ _)
    (fun a b => xor (dotVec n wu a && dotVec n wv b) (dotVec n wv a && dotVec n wu b))
  · intro a b; simp only [mul, dotVec_xor_right, dotVec_zero_right]
    generalize dotVec n wu a = u1; generalize dotVec n wu b = u2
    generalize dotVec n wv a = v1; generalize dotVec n wv b = v2
    cases cu <;> cases cv <;> cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> decide
  · intro a1 a2 b; simp only [dotVec_xor_right]
    cases dotVec n wu a1 <;> cases dotVec n wu a2 <;> cases dotVec n wu b <;>
    cases dotVec n wv a1 <;> cases dotVec n wv a2 <;> cases dotVec n wv b <;> decide

theorem finDiff3_comb4 {n : Nat} {P : Pol4Data} {F : Fin 4 → Signal (Vec n)}
    (hpol : HasPolar4 n P F) (m : Nat) (x y z : Vec n) :
    finDiff3 (comb4 F m) x y z = false := by
  apply finDiff3_of_quad (comb4 F m) (fun a b => polEval n P m a b)
  · intro a b; exact hasPolar4_comb hpol m a b
  · intro a1 a2 b; exact polEval_add_left n P m a1 a2 b

theorem finDiff3_mul3_dot (n : Nat) (w1 w2 w3 : Nat) (c1 c2 c3 : Bool) (x y z : Vec n) :
    finDiff3 (fun u => ((xor c1 (dotVec n w1 u)) && (xor c2 (dotVec n w2 u))) && (xor c3 (dotVec n w3 u))) x y z =
    xor (xor (xor (dotVec n w1 x && dotVec n w2 y && dotVec n w3 z)
                  (dotVec n w1 x && dotVec n w2 z && dotVec n w3 y))
             (xor (dotVec n w1 y && dotVec n w2 x && dotVec n w3 z)
                  (dotVec n w1 y && dotVec n w2 z && dotVec n w3 x)))
        (xor (dotVec n w1 z && dotVec n w2 x && dotVec n w3 y)
             (dotVec n w1 z && dotVec n w2 y && dotVec n w3 x)) := by
  simp only [finDiff3, dotVec_xor_right, dotVec_zero_right]
  generalize dotVec n w1 x = a1; generalize dotVec n w1 y = a2; generalize dotVec n w1 z = a3
  generalize dotVec n w2 x = b1; generalize dotVec n w2 y = b2; generalize dotVec n w2 z = b3
  generalize dotVec n w3 x = d1; generalize dotVec n w3 y = d2; generalize dotVec n w3 z = d3
  have h : ∀ c1 c2 c3 a1 a2 a3 b1 b2 b3 d1 d2 d3 : Bool,
      xor (xor (xor (((xor c1 (xor a1 (xor a2 a3)) && xor c2 (xor b1 (xor b2 b3))) && xor c3 (xor d1 (xor d2 d3))))
                    (((xor c1 (xor a1 a2) && xor c2 (xor b1 b2)) && xor c3 (xor d1 d2))))
               (xor (((xor c1 (xor a1 a3) && xor c2 (xor b1 b3)) && xor c3 (xor d1 d3)))
                    (((xor c1 (xor a2 a3) && xor c2 (xor b2 b3)) && xor c3 (xor d2 d3)))))
          (xor (xor (((xor c1 a1 && xor c2 b1) && xor c3 d1))
                    (((xor c1 a2 && xor c2 b2) && xor c3 d2)))
               (xor (((xor c1 a3 && xor c2 b3) && xor c3 d3))
                    (((xor c1 false && xor c2 false) && xor c3 false)))) =
      xor (xor (xor (a1 && b2 && d3) (a1 && b3 && d2))
               (xor (a2 && b1 && d3) (a2 && b3 && d1)))
          (xor (a3 && b1 && d2) (a3 && b2 && d1)) := by decide
  exact h c1 c2 c3 a1 a2 a3 b1 b2 b3 d1 d2 d3

private theorem exists_bit_true_of_pos (n w : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n) :
    ∃ i : Fin n, bit11 w i.val = true := by
  have ⟨hlt, hbit⟩ := bit11_ctz11 n w hn h0 hw
  exact ⟨⟨ctz11 w, hlt⟩, hbit⟩

theorem dual_basis_2 (n w1 w2 : Nat) (hn : n ≤ 11)
    (h10 : 0 < w1) (hw1 : w1 < pow2 n) (h20 : 0 < w2) (hw2 : w2 < pow2 n) (hne : w1 ≠ w2) :
    ∃ x y : Vec n,
      dotVec n w1 x = true ∧ dotVec n w2 x = false ∧
      dotVec n w1 y = false ∧ dotVec n w2 y = true := by
  obtain ⟨i, hi1⟩ := exists_bit_true_of_pos n w1 hn h10 hw1
  cases hi2 : bit11 w2 i.val with
  | false =>
    obtain ⟨j, hj2⟩ := exists_bit_true_of_pos n w2 hn h20 hw2
    cases hj1 : bit11 w1 j.val with
    | false =>
      refine ⟨basisVec n i, basisVec n j, ?_, ?_, ?_, ?_⟩ <;>
        simp [dotVec_basisVec, hi1, hi2, hj1, hj2]
    | true =>
      refine ⟨basisVec n i, xorVec (basisVec n i) (basisVec n j), ?_, ?_, ?_, ?_⟩ <;>
        simp [dotVec_xor_right, dotVec_basisVec, hi1, hi2, hj1, hj2]
  | true =>
    have hp2 : pow2 n ≤ 2048 := by rw [PolarOracleEngine.pow2_eq]; exact Nat.pow_le_pow_right (by omega) hn
    have hdiff0 : 0 < xor11 w1 w2 := xor11_pos_of_ne w1 w2 (by omega) (by omega) hne
    have hdifflt : xor11 w1 w2 < pow2 n := xor11_lt_pow2 n w1 w2 hn hw1 hw2
    obtain ⟨j, hj⟩ := exists_bit_true_of_pos n (xor11 w1 w2) hn hdiff0 hdifflt
    rw [bit11_xor11 w1 w2 j.val (by omega)] at hj
    cases hj1 : bit11 w1 j.val <;> cases hj2 : bit11 w2 j.val
    · rw [hj1, hj2] at hj; cases hj
    · refine ⟨xorVec (basisVec n i) (basisVec n j), basisVec n j, ?_, ?_, ?_, ?_⟩ <;>
        simp [dotVec_xor_right, dotVec_basisVec, hi1, hi2, hj1, hj2]
    · refine ⟨basisVec n j, xorVec (basisVec n i) (basisVec n j), ?_, ?_, ?_, ?_⟩ <;>
        simp [dotVec_xor_right, dotVec_basisVec, hi1, hi2, hj1, hj2]
    · rw [hj1, hj2] at hj; cases hj

theorem dual_basis_3 (n w1 w2 w3 : Nat) (hn : n ≤ 11)
    (h10 : 0 < w1) (hw1 : w1 < pow2 n) (h20 : 0 < w2) (hw2 : w2 < pow2 n) (hne12 : w1 ≠ w2)
    (h30 : 0 < w3) (hw3 : w3 < pow2 n) (hne31 : w3 ≠ w1) (hne32 : w3 ≠ w2) (hne312 : w3 ≠ xor11 w1 w2) :
    ∃ x y z : Vec n,
      dotVec n w1 x = true ∧ dotVec n w2 x = false ∧ dotVec n w3 x = false ∧
      dotVec n w1 y = false ∧ dotVec n w2 y = true ∧ dotVec n w3 y = false ∧
      dotVec n w1 z = false ∧ dotVec n w2 z = false ∧ dotVec n w3 z = true := by
  obtain ⟨e1, e2, d11, d21, d12, d22⟩ := dual_basis_2 n w1 w2 hn h10 hw1 h20 hw2 hne12
  let a := dotVec n w3 e1
  let b := dotVec n w3 e2
  let w3' := xor11 w3 (xor11 (if a then w1 else 0) (if b then w2 else 0))
  have hp2 : pow2 n ≤ 2048 := by rw [PolarOracleEngine.pow2_eq]; exact Nat.pow_le_pow_right (by omega) hn
  have ha_lt : (if a then w1 else 0) < pow2 n := by cases a <;> simp [hw1]; rw [PolarOracleEngine.pow2_eq]; exact Nat.two_pow_pos n
  have hb_lt : (if b then w2 else 0) < pow2 n := by cases b <;> simp [hw2]; rw [PolarOracleEngine.pow2_eq]; exact Nat.two_pow_pos n
  have hab_lt : xor11 (if a then w1 else 0) (if b then w2 else 0) < pow2 n :=
    xor11_lt_pow2 n _ _ hn ha_lt hb_lt
  have hw3'_lt : w3' < pow2 n := xor11_lt_pow2 n w3 _ hn hw3 hab_lt
  have hw3'_pos : 0 < w3' := by
    apply xor11_pos_of_ne w3 _ (by omega) (by omega)
    cases a <;> cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hz : xor11 0 0 = 0 := rfl
      rw [hz]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hz : xor11 0 w2 = w2 := eq_of_bit11_eq _ _
        (xor11_lt_pow2 11 0 w2 (by omega) (by decide) (by change w2 < 2048; omega)) (by omega)
        (fun i hi => by
          rw [bit11_xor11 0 w2 i hi]; match i with | 0|1|2|3|4|5|6|7|8|9|10 => simp [bit11, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] | _+11 => omega)
      rw [hz]; exact hne32
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hz : xor11 w1 0 = w1 := eq_of_bit11_eq _ _
        (xor11_lt_pow2 11 w1 0 (by omega) (by change w1 < 2048; omega) (by decide)) (by omega)
        (fun i hi => by
          rw [bit11_xor11 w1 0 i hi]; match i with | 0|1|2|3|4|5|6|7|8|9|10 => simp [bit11, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] | _+11 => omega)
      rw [hz]; exact hne31
    · simp only [↓reduceIte]; exact hne312
  obtain ⟨k, hk⟩ := exists_bit_true_of_pos n w3' hn hw3'_pos hw3'_lt
  let e3 : Vec n := xorVec (basisVec n k)
    (xorVec (if bit11 w1 k.val then e1 else zeroVec n)
            (if bit11 w2 k.val then e2 else zeroVec n))
  have hdot_ite : ∀ (w : Nat) (cond : Bool) (v : Vec n),
      dotVec n w (if cond then v else zeroVec n) = (cond && dotVec n w v) := fun w cond v => by
    cases cond <;> simp [dotVec_zero_right]
  have hd13 : dotVec n w1 e3 = false := by
    simp only [e3, dotVec_xor_right, dotVec_basisVec, hdot_ite, d11, d12]
    cases bit11 w1 k.val <;> cases bit11 w2 k.val <;> rfl
  have hd23 : dotVec n w2 e3 = false := by
    simp only [e3, dotVec_xor_right, dotVec_basisVec, hdot_ite, d21, d22]
    cases bit11 w1 k.val <;> cases bit11 w2 k.val <;> rfl
  have hd33 : dotVec n w3 e3 = true := by
    simp only [e3, dotVec_xor_right, dotVec_basisVec, hdot_ite]
    change xor (bit11 w3 k.val) (xor (bit11 w1 k.val && a) (bit11 w2 k.val && b)) = true
    have hk' := hk
    dsimp only [w3'] at hk'
    rw [bit11_xor11 w3 _ k.val (by omega), bit11_xor11 _ _ k.val (by omega)] at hk'
    have hite_bit : ∀ (cond : Bool) (w : Nat), bit11 (if cond then w else 0) k.val = (cond && bit11 w k.val) := by
      intro cond w; cases cond
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        match k.val with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => rfl
      · simp
    rw [hite_bit a w1, hite_bit b w2] at hk'
    rw [Bool.and_comm a (bit11 w1 k.val), Bool.and_comm b (bit11 w2 k.val)] at hk'
    exact hk'
  let x := xorVec e1 (if a then e3 else zeroVec n)
  let y := xorVec e2 (if b then e3 else zeroVec n)
  refine ⟨x, y, e3, ?_, ?_, ?_, ?_, ?_, ?_, hd13, hd23, hd33⟩
  · simp [x, dotVec_xor_right, hdot_ite, d11, hd13]
  · simp [x, dotVec_xor_right, hdot_ite, d21, hd23]
  · simp only [x, dotVec_xor_right, hdot_ite, hd33, Bool.and_true]; exact Bool.xor_self a
  · simp [y, dotVec_xor_right, hdot_ite, d12, hd13]
  · simp [y, dotVec_xor_right, hdot_ite, d22, hd23]
  · simp only [y, dotVec_xor_right, hdot_ite, hd33, Bool.and_true]; exact Bool.xor_self b

theorem deg3_vanish_in_span2 (n w1 w2 w3 : Nat) (hn : n ≤ 11) (c1 c2 c3 : Bool)
    (h10 : 0 < w1) (hw1 : w1 < pow2 n) (h20 : 0 < w2) (hw2 : w2 < pow2 n) (hne12 : w1 ≠ w2)
    (hw3 : w3 < pow2 n)
    (hvan : ∀ x y z : Vec n,
      finDiff3 (fun u => ((xor c1 (dotVec n w1 u)) && (xor c2 (dotVec n w2 u))) && (xor c3 (dotVec n w3 u))) x y z = false) :
    w3 = 0 ∨ w3 = w1 ∨ w3 = w2 ∨ w3 = xor11 w1 w2 := by
  by_cases h0 : w3 = 0
  · exact Or.inl h0
  · by_cases h1 : w3 = w1
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : w3 = w2
      · exact Or.inr (Or.inr (Or.inl h2))
      · by_cases h12 : w3 = xor11 w1 w2
        · exact Or.inr (Or.inr (Or.inr h12))
        · exfalso
          obtain ⟨x, y, z, d1x, d2x, d3x, d1y, d2y, d3y, d1z, d2z, d3z⟩ :=
            dual_basis_3 n w1 w2 w3 hn h10 hw1 h20 hw2 hne12 (Nat.pos_of_ne_zero h0) hw3 h1 h2 h12
          have hv := hvan x y z
          rw [finDiff3_mul3_dot n w1 w2 w3 c1 c2 c3 x y z,
              d1x, d2x, d3x, d1y, d2y, d3y, d1z, d2z, d3z] at hv
          cases hv

/-- **One-Gate Mod-Quad Degree-2 Reduction (`one_gate_mod_quad_degree2`):**
    If `g = (ca ⊕ ⟨ru, x⟩) && (cb ⊕ ⟨rv, x⟩)` with `ru, rv` independent, `G1 = mul f1 f2`
    with `f1, f2 ∈ Aff (addWire (rawInputs n) g)`, and `h` has degree ≤ 2 (`finDiff3 h ≡ 0`)
    and `h ∈ Aff (addWire (addWire (rawInputs n) g) G1)`, then either:
    - `∃ useG, Aff (rawInputs n) (fun x => xor (h x) (if useG then g x else false))`, OR
    - `∃ useG L1 L2, Aff (rawInputs n) L1 ∧ Aff (rawInputs n) L2 ∧
        Aff (rawInputs n) (fun x => xor (xor (h x) (if useG then g x else false)) (mul L1 L2 x)) ∧
        Aff (addWire (addWire (rawInputs n) g) (mul L1 L2)) G1`. -/
theorem one_gate_mod_quad_degree2 (n : Nat) (hn : n ≤ 11) (ru rv : Nat) (ca cb : Bool)
    (hru0 : 0 < ru) (hru : ru < pow2 n) (hrv0 : 0 < rv) (hrv : rv < pow2 n) (hne : ru ≠ rv)
    (f1 f2 h : Signal (Vec n))
    (hf1 : Restriction.Aff (addWire (rawInputs n) (mul (fun x => xor ca (dotVec n ru x)) (fun x => xor cb (dotVec n rv x)))) f1)
    (hf2 : Restriction.Aff (addWire (rawInputs n) (mul (fun x => xor ca (dotVec n ru x)) (fun x => xor cb (dotVec n rv x)))) f2)
    (hdeg2 : ∀ x y z : Vec n, finDiff3 h x y z = false)
    (hh : Restriction.Aff
      (addWire (addWire (rawInputs n) (mul (fun x => xor ca (dotVec n ru x)) (fun x => xor cb (dotVec n rv x))))
        (mul f1 f2)) h) :
    (∃ useG : Bool, Restriction.Aff (rawInputs n)
      (fun x => xor (h x) (if useG then mul (fun x => xor ca (dotVec n ru x)) (fun x => xor cb (dotVec n rv x)) x else false))) ∨
    (∃ (useG : Bool) (L1 L2 : Signal (Vec n)),
      Restriction.Aff (rawInputs n) L1 ∧ Restriction.Aff (rawInputs n) L2 ∧
      Restriction.Aff (rawInputs n)
        (fun x => xor (xor (h x) (if useG then mul (fun x => xor ca (dotVec n ru x)) (fun x => xor cb (dotVec n rv x)) x else false))
                      (mul L1 L2 x)) ∧
      Restriction.Aff
        (addWire (addWire (rawInputs n) (mul (fun x => xor ca (dotVec n ru x)) (fun x => xor cb (dotVec n rv x)))) (mul L1 L2))
        (mul f1 f2)) := by
  let g : Signal (Vec n) := mul (fun x => xor ca (dotVec n ru x)) (fun x => xor cb (dotVec n rv x))
  have hg_deg2 : ∀ x y z : Vec n, finDiff3 g x y z = false := fun x y z =>
    finDiff3_mul_aff hn _ _ (.add (.konst ca) (dotVec_aff n ru)) (.add (.konst cb) (dotVec_aff n rv)) x y z
  obtain ⟨cG1, r0, hr0, hh_eq⟩ := lastCoeff hh
  obtain ⟨cG0, b0, hb0, hr0_eq⟩ := lastCoeff hr0
  cases cG1 with
  | false =>
    left; refine ⟨cG0, ?_⟩
    have heq : (fun x => xor (h x) (if cG0 then g x else false)) = b0 := by
      funext x; rw [congrFun hh_eq x, congrFun hr0_eq x]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      change xor (xor (if cG0 then g x else false) (b0 x)) (if cG0 then g x else false) = b0 x
      cases cG0 <;> cases g x <;> cases b0 x <;> rfl
    rw [heq]; exact hb0
  | true =>
    right
    have hG1_eq : ∀ x, mul f1 f2 x = xor (xor (h x) (if cG0 then g x else false)) (b0 x) := fun x => by
      have h1 := congrFun hh_eq x; have h2 := congrFun hr0_eq x
      rw [h2] at h1
      revert h1
      generalize h x = hx; generalize mul f1 f2 x = mg; generalize (if cG0 then g x else false) = gv; generalize b0 x = bv
      cases hx <;> cases mg <;> cases gv <;> cases bv <;> decide
    have hG1_deg2 : ∀ x y z : Vec n, finDiff3 (mul f1 f2) x y z = false := fun x y z => by
      have heq : mul f1 f2 = fun x => xor (xor (h x) (if cG0 then g x else false)) (b0 x) := funext hG1_eq
      rw [heq, finDiff3_xor, finDiff3_xor, hdeg2 x y z, finDiff3_aff b0 hb0 x y z]
      cases cG0
      · simp [finDiff3]
      · simp [hg_deg2 x y z]
    -- Helper: if g * L has degree <= 2, then g * L is either 0 or g!
    have hg_mul_lin : ∀ (L : Signal (Vec n)), Restriction.Aff (rawInputs n) L →
        (∀ x y z : Vec n, finDiff3 (fun u => g u && L u) x y z = false) →
        ∃ e : Bool, ∀ x, (g x && L x) = if e then g x else false := by
      intro L hL hvan
      obtain ⟨wL, cL, hwL, rfl⟩ := aff_rawInputs_form n hn hL
      have hspan := deg3_vanish_in_span2 n ru rv wL hn ca cb cL hru0 hru hrv0 hrv hne hwL hvan
      rcases hspan with h0 | h1 | h2 | h3
      · subst h0; refine ⟨cL, fun x => ?_⟩; simp only [dotVec_zero]; cases cL <;> simp
      · refine ⟨xor cL (xor ca true), fun x => ?_⟩
        rw [h1]; simp only [g, mul]; cases ca <;> cases cb <;> cases cL <;> cases dotVec n ru x <;> cases dotVec n rv x <;> rfl
      · refine ⟨xor cL (xor cb true), fun x => ?_⟩
        rw [h2]; simp only [g, mul]; cases ca <;> cases cb <;> cases cL <;> cases dotVec n ru x <;> cases dotVec n rv x <;> rfl
      · refine ⟨xor cL (xor ca cb), fun x => ?_⟩
        rw [h3]; simp only [g, mul, dotVec_xor11_left n hn]
        cases ca <;> cases cb <;> cases cL <;> cases dotVec n ru x <;> cases dotVec n rv x <;> rfl
    obtain ⟨a1, b1, hb1, hf1_eq⟩ := lastCoeff hf1
    obtain ⟨a2, b2, hb2, hf2_eq⟩ := lastCoeff hf2
    have hG1_split : ∃ (e : Bool), ∀ x, mul f1 f2 x = xor (if e then g x else false) (mul b1 b2 x) := by
      cases a1 <;> cases a2
      · refine ⟨false, fun x => ?_⟩
        simp only [mul, congrFun hf1_eq x, congrFun hf2_eq x, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      · have hprod : (fun x => g x && b1 x) = fun x => xor (mul f1 f2 x) (mul b1 b2 x) := funext fun x => by
          simp only [mul, congrFun hf1_eq x, congrFun hf2_eq x, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
          change (g x && b1 x) = xor (b1 x && xor (g x) (b2 x)) (b1 x && b2 x)
          cases g x <;> cases b1 x <;> cases b2 x <;> rfl
        have hvan : ∀ x y z, finDiff3 (fun u => g u && b1 u) x y z = false := fun x y z => by
          rw [hprod, finDiff3_xor, hG1_deg2 x y z, finDiff3_mul_aff hn b1 b2 hb1 hb2 x y z]; rfl
        obtain ⟨e, he⟩ := hg_mul_lin b1 hb1 hvan
        refine ⟨e, fun x => ?_⟩
        have hpx := congrFun hprod x
        rw [he x] at hpx
        revert hpx
        generalize (if e then g x else false) = ev; generalize mul f1 f2 x = m1; generalize mul b1 b2 x = m2
        cases ev <;> cases m1 <;> cases m2 <;> decide
      · have hprod : (fun x => g x && b2 x) = fun x => xor (mul f1 f2 x) (mul b1 b2 x) := funext fun x => by
          simp only [mul, congrFun hf1_eq x, congrFun hf2_eq x, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
          change (g x && b2 x) = xor (xor (g x) (b1 x) && b2 x) (b1 x && b2 x)
          cases g x <;> cases b1 x <;> cases b2 x <;> rfl
        have hvan : ∀ x y z, finDiff3 (fun u => g u && b2 u) x y z = false := fun x y z => by
          rw [hprod, finDiff3_xor, hG1_deg2 x y z, finDiff3_mul_aff hn b1 b2 hb1 hb2 x y z]; rfl
        obtain ⟨e, he⟩ := hg_mul_lin b2 hb2 hvan
        refine ⟨e, fun x => ?_⟩
        have hpx := congrFun hprod x
        rw [he x] at hpx
        revert hpx
        generalize (if e then g x else false) = ev; generalize mul f1 f2 x = m1; generalize mul b1 b2 x = m2
        cases ev <;> cases m1 <;> cases m2 <;> decide
      · have hprod : (fun x => g x && plus b1 b2 x) = fun x => xor (xor (mul f1 f2 x) (mul b1 b2 x)) (g x) := funext fun x => by
          simp only [mul, plus, congrFun hf1_eq x, congrFun hf2_eq x, ↓reduceIte]
          change (g x && xor (b1 x) (b2 x)) = xor (xor (xor (g x) (b1 x) && xor (g x) (b2 x)) (b1 x && b2 x)) (g x)
          cases g x <;> cases b1 x <;> cases b2 x <;> rfl
        have hvan : ∀ x y z, finDiff3 (fun u => g u && plus b1 b2 u) x y z = false := fun x y z => by
          rw [hprod, finDiff3_xor, finDiff3_xor, hG1_deg2 x y z, finDiff3_mul_aff hn b1 b2 hb1 hb2 x y z, hg_deg2 x y z]; rfl
        obtain ⟨e, he⟩ := hg_mul_lin (plus b1 b2) (.add hb1 hb2) hvan
        refine ⟨xor e true, fun x => ?_⟩
        have hpx := congrFun hprod x
        rw [he x] at hpx
        revert hpx
        generalize g x = gv; generalize mul f1 f2 x = m1; generalize mul b1 b2 x = m2
        cases e <;> cases gv <;> cases m1 <;> cases m2 <;> decide
    obtain ⟨e, he⟩ := hG1_split
    refine ⟨xor cG0 e, b1, b2, hb1, hb2, ?_, ?_⟩
    · have hfin : (fun x => xor (xor (h x) (if xor cG0 e then g x else false)) (mul b1 b2 x)) = b0 := by
        funext x
        have h1 := hG1_eq x; have h2 := he x
        rw [h2] at h1
        revert h1
        generalize h x = hx; generalize g x = gv; generalize mul b1 b2 x = mb; generalize b0 x = b0v
        cases cG0 <;> cases e <;> cases hx <;> cases gv <;> cases mb <;> cases b0v <;> decide
      rw [hfin]; exact hb0
    · have hfin : mul f1 f2 = plus (if e then g else fun _ => false) (mul b1 b2) := funext fun x => by
        simp only [plus]; rw [he x]; cases e <;> simp
      rw [hfin]
      refine .add ?_ (.base _ (Or.inr rfl))
      cases e
      · exact .konst false
      · exact .base g (Or.inl (Or.inr rfl))

/-- **3-Outs-in-3-Gates Pigeonhole (`three_outs_three_gates`):**
    If 3 gates over `C0` compute `{F 0, F 1, F 2}`, then there exists a nonzero mask
    `m ∈ {1..7}` such that `comb4 F m` does NOT use the last two gates `G2, G3`! -/
theorem three_outs_three_gates {X : Type} {C0 : Family X} {F : Fin 4 → Signal X}
    (p : Restriction.Program 3 C0 (outFam F [1, 2, 4])) :
    ∃ (u1 v1 : Signal X), Restriction.Aff C0 u1 ∧ Restriction.Aff C0 v1 ∧
      Restriction.Program 2 (addWire C0 (mul u1 v1)) (outFam F [1, 2, 4]) ∧
      ∃ m : Nat, m ∈ ([1, 2, 3, 4, 5, 6, 7] : List Nat) ∧
        Restriction.Aff (addWire C0 (mul u1 v1)) (comb4 F m) := by
  cases p with
  | @gate _ _ _ u1 v1 hu1 hv1 tail1 =>
    let C1 := addWire C0 (mul u1 v1)
    refine ⟨u1, v1, hu1, hv1, tail1, ?_⟩
    cases tail1 with
    | @gate _ _ _ u2 v2 _ _ tail2 =>
      let G2 := mul u2 v2
      let C2 := addWire C1 G2
      cases tail2 with
      | @gate _ _ _ u3 v3 _ _ tail3 =>
        let G3 := mul u3 v3
        cases tail3 with
        | done hT =>
          have hF0 : Restriction.Aff (addWire C2 G3) (F 0) := by
            have := hT (comb4 F 1) ⟨1, .head _, rfl⟩
            have heq : comb4 F 1 = F 0 := funext fun x => by simp [comb4, b0, b1, b2, b3]
            rw [heq] at this; exact this
          have hF1 : Restriction.Aff (addWire C2 G3) (F 1) := by
            have := hT (comb4 F 2) ⟨2, .tail _ (.head _), rfl⟩
            have heq : comb4 F 2 = F 1 := funext fun x => by simp [comb4, b0, b1, b2, b3]
            rw [heq] at this; exact this
          have hF2 : Restriction.Aff (addWire C2 G3) (F 2) := by
            have := hT (comb4 F 4) ⟨4, .tail _ (.tail _ (.head _)), rfl⟩
            have heq : comb4 F 4 = F 2 := funext fun x => by simp [comb4, b0, b1, b2, b3]
            rw [heq] at this; exact this
          obtain ⟨gb0, r0, hr0, e0⟩ := lastCoeff hF0
          obtain ⟨a0, d0, hd0, e0'⟩ := lastCoeff hr0
          obtain ⟨gb1, r1, hr1, e1⟩ := lastCoeff hF1
          obtain ⟨a1, d1, hd1, e1'⟩ := lastCoeff hr1
          obtain ⟨gb2, r2, hr2, e2⟩ := lastCoeff hF2
          obtain ⟨a2, d2, hd2, e2'⟩ := lastCoeff hr2
          have hpig : ∀ a0 gb0 a1 gb1 a2 gb2 : Bool,
              ∃ c0 c1 c2 : Bool, (c0 || c1 || c2) = true ∧
                xor (xor (c0 && a0) (c1 && a1)) (c2 && a2) = false ∧
                xor (xor (c0 && gb0) (c1 && gb1)) (c2 && gb2) = false := by decide
          obtain ⟨c0, c1, c2, hne, ha, hb⟩ := hpig a0 gb0 a1 gb1 a2 gb2
          let m := (if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0)
          have hm_mem : m ∈ ([1, 2, 3, 4, 5, 6, 7] : List Nat) := by
            dsimp only [m]; cases c0 <;> cases c1 <;> cases c2 <;> simp_all
          have hm_bits : b0 m = c0 ∧ b1 m = c1 ∧ b2 m = c2 ∧ b3 m = false := by
            dsimp only [m]; cases c0 <;> cases c1 <;> cases c2 <;> decide
          refine ⟨m, hm_mem, ?_⟩
          have hcomb : comb4 F m = fun x =>
              xor (xor (if c0 then d0 x else false) (if c1 then d1 x else false))
                  (if c2 then d2 x else false) := by
            funext x
            simp only [comb4, hm_bits.1, hm_bits.2.1, hm_bits.2.2.1, hm_bits.2.2.2,
              Bool.false_and, Bool.xor_false]
            rw [congrFun e0 x, congrFun e0' x, congrFun e1 x, congrFun e1' x, congrFun e2 x, congrFun e2' x]
            have hstep : ∀ c a gb g2 g3 d : Bool,
                (c && xor (if gb then g3 else false) (xor (if a then g2 else false) d)) =
                xor (xor ((c && gb) && g3) ((c && a) && g2)) (if c then d else false) := by decide
            rw [hstep, hstep, hstep]
            have hrearr : ∀ p0 q0 r0 p1 q1 r1 p2 q2 r2 g3 g2 : Bool,
                xor (xor (xor (xor (p0 && g3) (q0 && g2)) r0) (xor (xor (p1 && g3) (q1 && g2)) r1))
                    (xor (xor (p2 && g3) (q2 && g2)) r2) =
                xor (xor ((xor (xor p0 p1) p2) && g3) ((xor (xor q0 q1) q2) && g2)) (xor (xor r0 r1) r2) := by decide
            rw [hrearr, hb, ha]; simp
          rw [hcomb]
          have hi : ∀ (c : Bool) (d : Signal X), Restriction.Aff C1 d →
              Restriction.Aff C1 (fun x => if c then d x else false) := fun c d hd => by
            cases c
            · exact .konst false
            · exact hd
          exact .add (.add (hi c0 d0 hd0) (hi c1 d1 hd1)) (hi c2 d2 hd2)

/-! ### 5. Polar Rank-≥-4 & Wedge-Row Soundness for 7-Variable Systems -/

private theorem bit11_sum7 (q0 q1 q2 q3 q4 q5 q6 : Bool) (j : Fin 7) :
    let s := (if q0 then 1 else 0) + (if q1 then 2 else 0) + (if q2 then 4 else 0) +
             (if q3 then 8 else 0) + (if q4 then 16 else 0) + (if q5 then 32 else 0) +
             (if q6 then 64 else 0)
    bit11 s j.val =
      match j.val with
      | 0 => q0 | 1 => q1 | 2 => q2 | 3 => q3 | 4 => q4 | 5 => q5 | _ => q6 := by
  revert q0 q1 q2 q3 q4 q5 q6 j
  decide

private theorem sum7_lt (q0 q1 q2 q3 q4 q5 q6 : Bool) :
    (if q0 then 1 else 0) + (if q1 then 2 else 0) + (if q2 then 4 else 0) +
    (if q3 then 8 else 0) + (if q4 then 16 else 0) + (if q5 then 32 else 0) +
    (if q6 then 64 else 0) < 128 := by
  cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> cases q4 <;> cases q5 <;> cases q6 <;> decide

private theorem wedgeRow7_eq_sum7 (u v i : Nat) :
    let ui := bit11 u i; let vi := bit11 v i
    let q (j : Nat) := if j == i then false else xor (ui && bit11 v j) (vi && bit11 u j)
    wedgeRow 7 u v i =
      (if q 0 then 1 else 0) + (if q 1 then 2 else 0) + (if q 2 then 4 else 0) +
      (if q 3 then 8 else 0) + (if q 4 then 16 else 0) + (if q 5 then 32 else 0) +
      (if q 6 then 64 else 0) := by
  dsimp only [wedgeRow]
  have hr7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  rw [hr7]; simp only [List.foldr_cons, List.foldr_nil]
  have h0 : pow2 0 = 1 := rfl; have h1 : pow2 1 = 2 := rfl; have h2 : pow2 2 = 4 := rfl
  have h3 : pow2 3 = 8 := rfl; have h4 : pow2 4 = 16 := rfl; have h5 : pow2 5 = 32 := rfl
  have h6 : pow2 6 = 64 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6]
  have hstep : ∀ (c p : Bool) (a k : Nat),
      (if c then a else if p then a + k else a) = a + (if (if c then false else p) then k else 0) := by
    intro c p a k; cases c <;> cases p <;> simp
  rw [hstep, hstep, hstep, hstep, hstep, hstep, hstep]
  omega

theorem wedgeRow7_lt (u v i : Nat) : wedgeRow 7 u v i < 128 := by
  rw [wedgeRow7_eq_sum7]; exact sum7_lt _ _ _ _ _ _ _

theorem dotVec_wedgeRow7 (u v : Nat) (i : Fin 7) (y : Vec 7) :
    dotVec 7 (wedgeRow 7 u v i.val) y =
    xor (bit11 u i.val && dotVec 7 v y) (bit11 v i.val && dotVec 7 u y) := by
  have hbit : ∀ j : Fin 7, bit11 (wedgeRow 7 u v i.val) j.val =
      xor (bit11 u i.val && bit11 v j.val) (bit11 v i.val && bit11 u j.val) := by
    intro j
    rw [wedgeRow7_eq_sum7, bit11_sum7]
    have hdiag : xor (bit11 u i.val && bit11 v i.val) (bit11 v i.val && bit11 u i.val) = false := by
      cases bit11 u i.val <;> cases bit11 v i.val <;> rfl
    rcases j with ⟨jv, hjv⟩
    have hcase : ∀ k : Nat, (if (k == i.val) then false else xor (bit11 u i.val && bit11 v k) (bit11 v i.val && bit11 u k)) =
        xor (bit11 u i.val && bit11 v k) (bit11 v i.val && bit11 u k) := fun k => by
      by_cases hij : k = i.val
      · subst hij; simp [hdiag]
      · simp [beq_false_of_ne hij]
    match jv with
    | 0 => exact hcase 0 | 1 => exact hcase 1 | 2 => exact hcase 2 | 3 => exact hcase 3
    | 4 => exact hcase 4 | 5 => exact hcase 5 | 6 => exact hcase 6 | _ + 7 => omega
  have hfin : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  unfold dotVec; rw [hfin]
  simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]
  rw [hbit 0, hbit 1, hbit 2, hbit 3, hbit 4, hbit 5, hbit 6]
  have hdist : ∀ (a b : Bool) (u0 u1 u2 u3 u4 u5 u6 v0 v1 v2 v3 v4 v5 v6 : Bool),
      xor (xor (a && v0) (b && u0)) (xor (xor (a && v1) (b && u1)) (xor (xor (a && v2) (b && u2))
        (xor (xor (a && v3) (b && u3)) (xor (xor (a && v4) (b && u4))
          (xor (xor (a && v5) (b && u5)) (xor (a && v6) (b && u6))))))) =
      xor (a && xor v0 (xor v1 (xor v2 (xor v3 (xor v4 (xor v5 v6))))))
          (b && xor u0 (xor u1 (xor u2 (xor u3 (xor u4 (xor u5 u6)))))) := by
    have hstep : ∀ a b u v r1 r2 : Bool,
        xor (xor (a && v) (b && u)) (xor (a && r1) (b && r2)) =
        xor (a && xor v r1) (b && xor u r2) := by decide
    intro a b u0 u1 u2 u3 u4 u5 u6 v0 v1 v2 v3 v4 v5 v6
    rw [hstep, hstep, hstep, hstep, hstep, hstep]
  have hand : ∀ (p q r : Bool), (xor p q && r) = xor (p && r) (q && r) := by decide
  have ha3 : ∀ (a b c : Bool), (a && b && c) = (a && (b && c)) := by decide
  simp only [hand, ha3]
  exact hdist (bit11 u i.val) (bit11 v i.val) _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem combRow7_lt (P : Pol4Data) (hwf : Pol4WF 7 P) (m : Nat) (useG : Bool) (ru rv i : Nat) :
    combRow7 P m useG ru rv i < 128 := by
  have hget : ∀ (L : List Nat), (∀ r ∈ L, r < pow2 7) → L.getD i 0 < 128 := by
    intro L hL
    by_cases hi : i < L.length
    · simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hL _ (List.getElem_mem hi)
    · have hge : L.length ≤ i := by omega
      simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none]; omega
  rcases hwf with ⟨_, hb0, hb1, hb2, _⟩
  have hr0 : (if b0 m then P.p0.getD i 0 else 0) < 128 := by cases b0 m; simp; exact hget P.p0 hb0
  have hr1 : (if b1 m then P.p1.getD i 0 else 0) < 128 := by cases b1 m; simp; exact hget P.p1 hb1
  have hr2 : (if b2 m then P.p2.getD i 0 else 0) < 128 := by cases b2 m; simp; exact hget P.p2 hb2
  have hr : xor11 (if b0 m then P.p0.getD i 0 else 0)
      (xor11 (if b1 m then P.p1.getD i 0 else 0) (if b2 m then P.p2.getD i 0 else 0)) < 128 :=
    xor11_lt_pow2 7 _ _ (by omega) hr0 (xor11_lt_pow2 7 _ _ (by omega) hr1 hr2)
  unfold combRow7
  cases useG
  · exact hr
  · exact xor11_lt_pow2 7 _ _ (by omega) hr (wedgeRow7_lt ru rv i)

theorem dotVec_combRow7 (P : Pol4Data) (hwf : Pol4WF 7 P) (F : Fin 4 → Signal (Vec 7))
    (hpol : HasPolar4 7 P F) (_hF3 : F 3 = fun _ => false)
    (m : Nat) (hm3 : b3 m = false) (useG : Bool) (ru rv : Nat) (ca cb : Bool)
    (i : Fin 7) (y : Vec 7) :
    let g := mul (fun x => xor ca (dotVec 7 ru x)) (fun x => xor cb (dotVec 7 rv x))
    let h := fun x => xor (comb4 F m x) (if useG then g x else false)
    dotVec 7 (combRow7 P m useG ru rv i.val) y =
    xor (xor (h (xorVec (basisVec 7 i) y)) (h (basisVec 7 i))) (xor (h y) (h (zeroVec 7))) := by
  intro g h
  have hpol_comb : xor (xor (comb4 F m (xorVec (basisVec 7 i) y)) (comb4 F m (basisVec 7 i)))
      (xor (comb4 F m y) (comb4 F m (zeroVec 7))) = polEval 7 P m (basisVec 7 i) y :=
    hasPolar4_comb hpol m (basisVec 7 i) y
  have hmat_basis : ∀ (rows : List Nat), rows.length = 7 →
      matEval 7 rows (basisVec 7 i) y = dotVec 7 (rows.getD i.val 0) y := by
    intro rows hlen
    have haux : ∀ (k : Nat) (L : List Nat) (acc : Bool), k + L.length = 7 →
        matEvalAux 7 (basisVec 7 i) y k L acc =
        xor acc (if k ≤ i.val then dotVec 7 (L.getD (i.val - k) 0) y else false) := by
      intro k L; induction L generalizing k with
      | nil => intro acc hk; simp at hk; have : ¬ (k ≤ i.val) := by have := i.isLt; omega
               simp [matEvalAux, this]
      | cons r rs ih =>
        intro acc hk
        simp only [matEvalAux]
        have hklt : k < 7 := by simp at hk; omega
        rw [ih (k + 1) _ (by simp at hk; omega)]
        by_cases hki : k = i.val
        · subst hki
          have hfin : (⟨i.val, hklt⟩ : Fin 7) = i := Fin.ext rfl
          have hnot : ¬ (i.val + 1 ≤ i.val) := by omega
          simp only [hklt, ↓reduceDIte, hfin, basisVec, decide_true, Bool.true_and, hnot,
            ↓reduceIte, Bool.xor_false, Nat.le_refl, Nat.sub_self, List.getD, List.getElem?_cons_zero, Option.getD_some]
        · have hne : (⟨k, hklt⟩ : Fin 7) ≠ i := fun heq => hki (congrArg Fin.val heq)
          simp only [hklt, ↓reduceDIte, basisVec, decide_eq_false hne, Bool.false_and, Bool.xor_false]
          by_cases hlt : k < i.val
          · have h1 : k ≤ i.val := by omega
            have h2 : k + 1 ≤ i.val := by omega
            have hsub : i.val - k = (i.val - (k + 1)) + 1 := by omega
            simp only [h1, h2, ↓reduceIte, hsub, List.getD, List.getElem?_cons_succ]
          · have h1 : ¬ (k ≤ i.val) := by omega
            have h2 : ¬ (k + 1 ≤ i.val) := by omega
            simp only [h1, h2, ↓reduceIte]
    have := haux 0 rows false (by omega)
    simpa [matEval] using this
  have hpol_eval : polEval 7 P m (basisVec 7 i) y =
      dotVec 7 (xor11 (if b0 m then P.p0.getD i.val 0 else 0)
        (xor11 (if b1 m then P.p1.getD i.val 0 else 0) (if b2 m then P.p2.getD i.val 0 else 0))) y := by
    simp only [polEval, hm3, Bool.false_and, Bool.xor_false,
      dotVec_xor11_left 7 (by omega),
      hmat_basis P.p0 hwf.1.1, hmat_basis P.p1 hwf.1.2.1, hmat_basis P.p2 hwf.1.2.2.1]
    have hite : ∀ (c : Bool) (r : Nat), dotVec 7 (if c then r else 0) y = (c && dotVec 7 r y) := by
      intro c r; cases c <;> simp [dotVec_zero]
    rw [hite, hite, hite]
    cases b0 m && dotVec 7 (P.p0.getD i.val 0) y <;>
    cases b1 m && dotVec 7 (P.p1.getD i.val 0) y <;>
    cases b2 m && dotVec 7 (P.p2.getD i.val 0) y <;> rfl
  have hpol_g : xor (xor (g (xorVec (basisVec 7 i) y)) (g (basisVec 7 i))) (xor (g y) (g (zeroVec 7))) =
      dotVec 7 (wedgeRow 7 ru rv i.val) y := by
    rw [dotVec_wedgeRow7 ru rv i y]
    simp only [g, mul, dotVec_xor_right, dotVec_basisVec, dotVec_zero_right]
    generalize bit11 ru i.val = a1; generalize dotVec 7 ru y = a2
    generalize bit11 rv i.val = b1; generalize dotVec 7 rv y = b2
    cases ca <;> cases cb <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide
  have hsplit : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
      xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
      xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
  dsimp only [h]
  rw [hsplit, hpol_comb, hpol_eval]
  unfold combRow7
  cases useG
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
  · simp only [↓reduceIte, dotVec_xor11_left 7 (by omega), hpol_g]

theorem checkRowRankGe4_contradiction (P : Pol4Data) (hwf : Pol4WF 7 P)
    (F : Fin 4 → Signal (Vec 7)) (hpol : HasPolar4 7 P F) (hF3 : F 3 = fun _ => false)
    (m : Nat) (hm3 : b3 m = false) (useG : Bool) (ru rv : Nat) (ca cb : Bool)
    (hrk : checkRowRankGe4 P m useG ru rv = true)
    (L1 L2 : Signal (Vec 7)) (hL1 : Restriction.Aff (rawInputs 7) L1) (hL2 : Restriction.Aff (rawInputs 7) L2)
    (heqAff : Restriction.Aff (rawInputs 7)
      (fun x => xor (xor (comb4 F m x) (if useG then mul (fun z => xor ca (dotVec 7 ru z)) (fun z => xor cb (dotVec 7 rv z)) x else false))
                    (mul L1 L2 x))) : False := by
  obtain ⟨w1, c1, _, rfl⟩ := aff_rawInputs_form 7 (by omega) hL1
  obtain ⟨w2, c2, _, rfl⟩ := aff_rawInputs_form 7 (by omega) hL2
  -- Polar of comb4 F m ^ useG * g equals polar of mul L1 L2 = dotVec (wedgeRow 7 w1 w2 i)!
  have hrow_eq : ∀ (i : Fin 7) (y : Vec 7),
      dotVec 7 (combRow7 P m useG ru rv i.val) y =
      xor (bit11 w1 i.val && dotVec 7 w2 y) (bit11 w2 i.val && dotVec 7 w1 y) := by
    intro i y
    rw [dotVec_combRow7 P hwf F hpol hF3 m hm3 useG ru rv ca cb i y]
    have haff0 : ∀ (f : Signal (Vec 7)), Restriction.Aff (rawInputs 7) f →
        xor (xor (f (xorVec (basisVec 7 i) y)) (f (basisVec 7 i))) (xor (f y) (f (zeroVec 7))) = false := by
      intro f hf; induction hf with
      | konst c => cases c <;> rfl
      | base g hg => rcases hg with ⟨j, rfl⟩; simp only [xorVec, zeroVec]; cases basisVec 7 i j <;> cases y j <;> rfl
      | add _ _ ih1 ih2 =>
        simp only [plus]
        have hs : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
            xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
            xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
        rw [hs, ih1, ih2]; rfl
    have hz := haff0 _ heqAff
    have hs : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
        xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
        xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
    rw [hs] at hz
    have hmul : xor (xor (mul (fun z => xor c1 (dotVec 7 w1 z)) (fun z => xor c2 (dotVec 7 w2 z)) (xorVec (basisVec 7 i) y))
                         (mul (fun z => xor c1 (dotVec 7 w1 z)) (fun z => xor c2 (dotVec 7 w2 z)) (basisVec 7 i)))
                    (xor (mul (fun z => xor c1 (dotVec 7 w1 z)) (fun z => xor c2 (dotVec 7 w2 z)) y)
                         (mul (fun z => xor c1 (dotVec 7 w1 z)) (fun z => xor c2 (dotVec 7 w2 z)) (zeroVec 7))) =
        xor (bit11 w1 i.val && dotVec 7 w2 y) (bit11 w2 i.val && dotVec 7 w1 y) := by
      simp only [mul, dotVec_xor_right, dotVec_basisVec, dotVec_zero_right]
      generalize bit11 w1 i.val = a1; generalize dotVec 7 w1 y = a2
      generalize bit11 w2 i.val = b1; generalize dotVec 7 w2 y = b2
      cases c1 <;> cases c2 <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide
    rw [hmul] at hz
    revert hz
    generalize xor (xor (xor (comb4 F m (xorVec (basisVec 7 i) y)) _) (xor (comb4 F m (basisVec 7 i)) _))
                   (xor (xor (comb4 F m y) _) (xor (comb4 F m (zeroVec 7)) _)) = lhs
    generalize xor (bit11 w1 i.val && dotVec 7 w2 y) (bit11 w2 i.val && dotVec 7 w1 y) = rhs
    cases lhs <;> cases rhs <;> decide
  -- Unpack 4 linearly independent rows from checkRowRankGe4
  unfold checkRowRankGe4 at hrk
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hrk
  obtain ⟨i0, hi0, hr0ne, i1, hi1, _, ⟨hr1ne, hr01ne⟩, i2, hi2, _, ⟨⟨⟨hr2ne, hr02ne⟩, hr12ne⟩, hr012ne⟩,
    i3, hi3, _, ⟨⟨⟨⟨⟨⟨⟨hr3ne, hr03ne⟩, hr13ne⟩, hr23ne⟩, hr013ne⟩, hr023ne⟩, hr123ne⟩, hr0123ne⟩⟩ := hrk
  have hgetR : ∀ k (hk : k < 7), ((List.range 7).map (combRow7 P m useG ru rv)).getD k 0 = combRow7 P m useG ru rv k := by
    intro k hk
    have hlen : k < ((List.range 7).map (combRow7 P m useG ru rv)).length := by simp; omega
    simp only [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_map, List.getElem_range]
  simp only [hgetR i0 hi0, hgetR i1 hi1, hgetR i2 hi2, hgetR i3 hi3] at hr0ne hr1ne hr01ne hr2ne hr02ne hr12ne hr012ne hr3ne hr03ne hr13ne hr23ne hr013ne hr023ne hr123ne hr0123ne
  have hpig : ∀ a0 b0 a1 b1 a2 b2 a3 b3 : Bool,
      ∃ d0 d1 d2 d3 : Bool, (d0 || d1 || d2 || d3) = true ∧
        xor (xor (d0 && a0) (d1 && a1)) (xor (d2 && a2) (d3 && a3)) = false ∧
        xor (xor (d0 && b0) (d1 && b1)) (xor (d2 && b2) (d3 && b3)) = false := by decide
  obtain ⟨d0, d1, d2, d3, hne, ha, hb⟩ :=
    hpig (bit11 w1 i0) (bit11 w2 i0) (bit11 w1 i1) (bit11 w2 i1)
         (bit11 w1 i2) (bit11 w2 i2) (bit11 w1 i3) (bit11 w2 i3)
  let r0 := combRow7 P m useG ru rv i0
  let r1 := combRow7 P m useG ru rv i1
  let r2 := combRow7 P m useG ru rv i2
  let r3 := combRow7 P m useG ru rv i3
  let comb := xor11 (xor11 (if d0 then r0 else 0) (if d1 then r1 else 0))
                    (xor11 (if d2 then r2 else 0) (if d3 then r3 else 0))
  have hcomb_lt : comb < 128 := by
    have hlt0 := combRow7_lt P hwf m useG ru rv i0
    have hlt1 := combRow7_lt P hwf m useG ru rv i1
    have hlt2 := combRow7_lt P hwf m useG ru rv i2
    have hlt3 := combRow7_lt P hwf m useG ru rv i3
    have hite : ∀ (d : Bool) (r : Nat), r < 128 → (if d then r else 0) < 128 := fun d r h => by cases d <;> simp [h]
    exact xor11_lt_pow2 7 _ _ (by omega)
      (xor11_lt_pow2 7 _ _ (by omega) (hite d0 r0 hlt0) (hite d1 r1 hlt1))
      (xor11_lt_pow2 7 _ _ (by omega) (hite d2 r2 hlt2) (hite d3 r3 hlt3))
  have hcomb_zero : comb = 0 := by
    apply eq_of_bit11_eq comb 0 (by omega) (by omega)
    intro j hj
    have hz : bit11 0 j = false := by match j with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
    rw [hz]
    by_cases hj7 : j < 7
    · rw [← dotVec_basisVec 7 comb ⟨j, hj7⟩]
      dsimp only [comb]
      simp only [dotVec_xor11_left 7 (by omega)]
      have hite : ∀ (d : Bool) (r : Nat), dotVec 7 (if d then r else 0) (basisVec 7 ⟨j, hj7⟩) =
          (d && dotVec 7 r (basisVec 7 ⟨j, hj7⟩)) := fun d r => by cases d <;> simp [dotVec_zero]
      rw [hite, hite, hite, hite]
      rw [hrow_eq ⟨i0, hi0⟩ _, hrow_eq ⟨i1, hi1⟩ _, hrow_eq ⟨i2, hi2⟩ _, hrow_eq ⟨i3, hi3⟩ _]
      revert ha hb
      generalize dotVec 7 w2 (basisVec 7 ⟨j, hj7⟩) = y2
      generalize dotVec 7 w1 (basisVec 7 ⟨j, hj7⟩) = y1
      generalize bit11 w1 i0 = a0; generalize bit11 w2 i0 = b0
      generalize bit11 w1 i1 = a1; generalize bit11 w2 i1 = b1
      generalize bit11 w1 i2 = a2; generalize bit11 w2 i2 = b2
      generalize bit11 w1 i3 = a3; generalize bit11 w2 i3 = b3
      have hfin : ∀ d0 d1 d2 d3 a0 b0 a1 b1 a2 b2 a3 b3 y1 y2 : Bool,
          xor (xor (d0 && a0) (d1 && a1)) (xor (d2 && a2) (d3 && a3)) = false →
          xor (xor (d0 && b0) (d1 && b1)) (xor (d2 && b2) (d3 && b3)) = false →
          xor (xor (d0 && xor (a0 && y2) (b0 && y1)) (d1 && xor (a1 && y2) (b1 && y1)))
              (xor (d2 && xor (a2 && y2) (b2 && y1)) (d3 && xor (a3 && y2) (b3 && y1))) = false := by
        intro d0 d1 d2 d3 a0 b0 a1 b1 a2 b2 a3 b3 y1 y2 hA hB
        have hstep : ∀ d a b : Bool, (d && xor (a && y2) (b && y1)) = xor ((d && a) && y2) ((d && b) && y1) := by
          cases y1 <;> cases y2 <;> decide
        rw [hstep, hstep, hstep, hstep]
        have hs4 : ∀ p0 p1 p2 p3 q0 q1 q2 q3 : Bool,
            xor (xor (xor p0 q0) (xor p1 q1)) (xor (xor p2 q2) (xor p3 q3)) =
            xor (xor (xor p0 p1) (xor p2 p3)) (xor (xor q0 q1) (xor q2 q3)) := by decide
        have hd4 : ∀ x0 x1 x2 x3 y : Bool,
            xor (xor (x0 && y) (x1 && y)) (xor (x2 && y) (x3 && y)) =
            (xor (xor x0 x1) (xor x2 x3) && y) := by decide
        rw [hs4, hd4, hd4, hA, hB]; rfl
      exact hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact bit11_eq_false_of_lt_pow2 7 comb j (by omega) hcomb_lt (by omega)
  -- Check all 15 nonzero (d0, d1, d2, d3) against hr*ne!
  have hx00 : xor11 0 0 = 0 := rfl
  have hx0l : ∀ v, v < 128 → xor11 0 v = v := fun v hv =>
    eq_of_bit11_eq _ _ (Nat.lt_trans (xor11_lt_pow2 7 0 v (by omega) (by decide) hv) (by decide)) (by omega)
      (fun k hk => by
        rw [bit11_xor11 0 v k hk]
        have hz : bit11 0 k = false := by match k with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
        rw [hz, Bool.false_xor])
  have hx0r : ∀ v, v < 128 → xor11 v 0 = v := fun v hv => by rw [xor11_comm]; exact hx0l v hv
  have hlt0 := combRow7_lt P hwf m useG ru rv i0
  have hlt1 := combRow7_lt P hwf m useG ru rv i1
  have hlt2 := combRow7_lt P hwf m useG ru rv i2
  have hlt3 := combRow7_lt P hwf m useG ru rv i3
  have hlt01 := xor11_lt_pow2 7 r0 r1 (by omega) hlt0 hlt1
  have hlt02 := xor11_lt_pow2 7 r0 r2 (by omega) hlt0 hlt2
  have hlt12 := xor11_lt_pow2 7 r1 r2 (by omega) hlt1 hlt2
  have hlt012 := xor11_lt_pow2 7 (xor11 r0 r1) r2 (by omega) hlt01 hlt2
  have hassoc : ∀ a b c : Nat, a < 128 → b < 128 → c < 128 → xor11 (xor11 a b) c = xor11 a (xor11 b c) := fun a b c ha' hb' hc' =>
    eq_of_bit11_eq _ _
      (Nat.lt_trans (xor11_lt_pow2 7 _ _ (by omega) (xor11_lt_pow2 7 _ _ (by omega) ha' hb') hc') (by decide))
      (Nat.lt_trans (xor11_lt_pow2 7 _ _ (by omega) ha' (xor11_lt_pow2 7 _ _ (by omega) hb' hc')) (by decide))
      (fun k hk => by rw [bit11_xor11 _ _ k hk, bit11_xor11 _ _ k hk, bit11_xor11 _ _ k hk, bit11_xor11 _ _ k hk, Bool.xor_assoc])
  dsimp only [comb, r0, r1, r2, r3] at hcomb_zero
  cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true] at hne hcomb_zero
  · rw [hx00, hx0l _ hlt3, hx0l _ hlt3] at hcomb_zero; exact hr3ne hcomb_zero
  · rw [hx00, hx0r _ hlt2, hx0l _ hlt2] at hcomb_zero; exact hr2ne hcomb_zero
  · rw [hx00, hx0l _ (xor11_lt_pow2 7 r2 r3 (by omega) hlt2 hlt3)] at hcomb_zero; exact hr23ne hcomb_zero
  · rw [hx00, hx0l _ hlt1, hx0r _ hlt1] at hcomb_zero; exact hr1ne hcomb_zero
  · rw [hx0l _ hlt1, hx0l _ hlt3] at hcomb_zero; exact hr13ne hcomb_zero
  · rw [hx0l _ hlt1, hx0r _ hlt2] at hcomb_zero; exact hr12ne hcomb_zero
  · rw [hx0l _ hlt1, ← hassoc r1 r2 r3 hlt1 hlt2 hlt3] at hcomb_zero; exact hr123ne hcomb_zero
  · rw [hx00, hx0r _ hlt0, hx0r _ hlt0] at hcomb_zero; exact hr0ne hcomb_zero
  · rw [hx0r _ hlt0, hx0l _ hlt3] at hcomb_zero; exact hr03ne hcomb_zero
  · rw [hx0r _ hlt0, hx0r _ hlt2] at hcomb_zero; exact hr02ne hcomb_zero
  · rw [hx0r _ hlt0, ← hassoc r0 r2 r3 hlt0 hlt2 hlt3] at hcomb_zero; exact hr023ne hcomb_zero
  · rw [hx00, hx0r _ hlt01] at hcomb_zero; exact hr01ne hcomb_zero
  · rw [hx0l _ hlt3] at hcomb_zero; exact hr013ne hcomb_zero
  · rw [hx0r _ hlt2] at hcomb_zero; exact hr012ne hcomb_zero
  · rw [← hassoc (xor11 r0 r1) r2 r3 hlt01 hlt2 hlt3] at hcomb_zero; exact hr0123ne hcomb_zero

theorem checkRowEqWedge_sound (P : Pol4Data) (hwf : Pol4WF 7 P)
    (F : Fin 4 → Signal (Vec 7)) (hpol : HasPolar4 7 P F) (hF3 : F 3 = fun _ => false)
    (m : Nat) (hm3 : b3 m = false) (useG : Bool) (ru rv fa fb : Nat) (ca cb : Bool)
    (hweq : checkRowEqWedge P m useG ru rv fa fb = true)
    (L1 L2 : Signal (Vec 7)) (hL1 : Restriction.Aff (rawInputs 7) L1) (hL2 : Restriction.Aff (rawInputs 7) L2)
    (heqAff : Restriction.Aff (rawInputs 7)
      (fun x => xor (xor (comb4 F m x) (if useG then mul (fun z => xor ca (dotVec 7 ru z)) (fun z => xor cb (dotVec 7 rv z)) x else false))
                    (mul L1 L2 x))) :
    Restriction.Aff (rawInputs 7) (plus (mul L1 L2) (mul (dotVec 7 fa) (dotVec 7 fb))) := by
  have hrow : ∀ i : Fin 7, combRow7 P m useG ru rv i.val = wedgeRow 7 fa fb i.val := by
    intro i
    simp only [checkRowEqWedge, List.all_eq_true, List.mem_range, beq_iff_eq] at hweq
    exact hweq i.val i.isLt
  -- Both mul L1 L2 and mul (dotVec fa) (dotVec fb) have the same polar form as comb4 F m ^ useG * g!
  apply zero_polar_aff
  intro x y
  have hpol_aff : ∀ (f : Signal (Vec 7)), Restriction.Aff (rawInputs 7) f →
      ∀ u v : Vec 7, xor (xor (f (xorVec u v)) (f u)) (xor (f v) (f (zeroVec 7))) = false := by
    intro f hf; induction hf with
    | konst c => intro _ _; cases c <;> rfl
    | base g hg => rcases hg with ⟨j, rfl⟩; intro u v; simp only [xorVec, zeroVec]; cases u j <;> cases v j <;> rfl
    | add _ _ ih1 ih2 =>
      intro u v; simp only [plus]
      have hs : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
          xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
          xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
      rw [hs, ih1 u v, ih2 u v]; rfl
  have hpol_bilin : ∀ (f : Signal (Vec 7)) (B : Vec 7 → Vec 7 → Bool),
      (∀ u v, xor (xor (f (xorVec u v)) (f u)) (xor (f v) (f (zeroVec 7))) = B u v) →
      (∀ u1 u2 v, B (xorVec u1 u2) v = xor (B u1 v) (B u2 v)) →
      (∀ v, B (zeroVec 7) v = false) →
      (∀ i : Fin 7, B (basisVec 7 i) y = false) → B x y = false := by
    intro f B _ hlin h0 hbas
    rw [vec_eq_fold_basis 7 x]
    have hfold : ∀ L : List (Fin 7),
        B (L.foldr (fun j acc => if x j then xorVec (basisVec 7 j) acc else acc) (zeroVec 7)) y = false := by
      intro L; induction L with
      | nil => exact h0 y
      | cons a as ih =>
        rw [List.foldr_cons]; cases x a
        · exact ih
        · simp only [↓reduceIte]; rw [hlin, hbas a, ih]; rfl
    exact hfold _
  let g := mul (fun z => xor ca (dotVec 7 ru z)) (fun z => xor cb (dotVec 7 rv z))
  let h := fun z => xor (comb4 F m z) (if useG then g z else false)
  let B := fun u v => xor (xor (plus (mul L1 L2) (mul (dotVec 7 fa) (dotVec 7 fb)) (xorVec u v))
                               (plus (mul L1 L2) (mul (dotVec 7 fa) (dotVec 7 fb)) u))
                          (xor (plus (mul L1 L2) (mul (dotVec 7 fa) (dotVec 7 fb)) v)
                               (plus (mul L1 L2) (mul (dotVec 7 fa) (dotVec 7 fb)) (zeroVec 7)))
  obtain ⟨w1, c1, _, rfl⟩ := aff_rawInputs_form 7 (by omega) hL1
  obtain ⟨w2, c2, _, rfl⟩ := aff_rawInputs_form 7 (by omega) hL2
  have hB_eq : ∀ u v, B u v =
      xor (xor (dotVec 7 w1 u && dotVec 7 w2 v) (dotVec 7 w2 u && dotVec 7 w1 v))
          (xor (dotVec 7 fa u && dotVec 7 fb v) (dotVec 7 fb u && dotVec 7 fa v)) := by
    intro u v; simp only [B, plus, mul, dotVec_xor_right, dotVec_zero_right]
    have hs : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
        xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
        xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
    rw [hs]
    have h1 : ∀ c1 c2 u1 u2 v1 v2 : Bool,
        xor (xor ((xor c1 (xor u1 u2)) && (xor c2 (xor v1 v2))) ((xor c1 u1) && (xor c2 v1)))
            (xor ((xor c1 u2) && (xor c2 v2)) ((xor c1 false) && (xor c2 false))) =
        xor (u1 && v2) (v1 && u2) := by decide
    have h2 : ∀ u1 u2 v1 v2 : Bool,
        xor (xor ((xor u1 u2) && (xor v1 v2)) (u1 && v1))
            (xor (u2 && v2) (false && false)) =
        xor (u1 && v2) (v1 && u2) := by decide
    rw [h1, h2]
  change B x y = false
  apply hpol_bilin (plus (mul _ _) (mul _ _)) B (fun _ _ => rfl)
  · intro u1 u2 v; rw [hB_eq, hB_eq, hB_eq]; simp only [dotVec_xor_right]
    generalize dotVec 7 w1 u1 = a1; generalize dotVec 7 w1 u2 = a2; generalize dotVec 7 w1 v = av
    generalize dotVec 7 w2 u1 = b1; generalize dotVec 7 w2 u2 = b2; generalize dotVec 7 w2 v = bv
    generalize dotVec 7 fa u1 = f1; generalize dotVec 7 fa u2 = f2; generalize dotVec 7 fa v = fv
    generalize dotVec 7 fb u1 = g1; generalize dotVec 7 fb u2 = g2; generalize dotVec 7 fb v = gv
    have h4 : ∀ p1 p2 q1 q2 r1 r2 s1 s2 : Bool,
        xor (xor (xor p1 p2) (xor q1 q2)) (xor (xor r1 r2) (xor s1 s2)) =
        xor (xor (xor p1 q1) (xor r1 s1)) (xor (xor p2 q2) (xor r2 s2)) := by decide
    have hd : ∀ x1 x2 y : Bool, (xor x1 x2 && y) = xor (x1 && y) (x2 && y) := by decide
    simp only [hd]; exact h4 _ _ _ _ _ _ _ _
  · intro v; rw [hB_eq]; simp [dotVec_zero_right]
  · intro i
    have hz := hpol_aff _ heqAff (basisVec 7 i) y
    have hs : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
        xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
        xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
    rw [hs] at hz
    have hh := dotVec_combRow7 P hwf F hpol hF3 m hm3 useG ru rv ca cb i y
    rw [hrow i, dotVec_wedgeRow7 fa fb i y] at hh
    rw [← hh] at hz
    have hmul : xor (xor (mul (fun z => xor c1 (dotVec 7 w1 z)) (fun z => xor c2 (dotVec 7 w2 z)) (xorVec (basisVec 7 i) y))
                         (mul (fun z => xor c1 (dotVec 7 w1 z)) (fun z => xor c2 (dotVec 7 w2 z)) (basisVec 7 i)))
                    (xor (mul (fun z => xor c1 (dotVec 7 w1 z)) (fun z => xor c2 (dotVec 7 w2 z)) y)
                         (mul (fun z => xor c1 (dotVec 7 w1 z)) (fun z => xor c2 (dotVec 7 w2 z)) (zeroVec 7))) =
        xor (bit11 w1 i.val && dotVec 7 w2 y) (bit11 w2 i.val && dotVec 7 w1 y) := by
      simp only [mul, dotVec_xor_right, dotVec_basisVec, dotVec_zero_right]
      generalize bit11 w1 i.val = a1; generalize dotVec 7 w1 y = a2
      generalize bit11 w2 i.val = b1; generalize dotVec 7 w2 y = b2
      cases c1 <;> cases c2 <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide
    rw [hmul] at hz
    rw [hB_eq, dotVec_basisVec, dotVec_basisVec, dotVec_basisVec, dotVec_basisVec]
    rw [Bool.xor_comm]; exact hz

/-! ### 6. Auxiliary Lower Bounds 1, 2, and 3b (`aux06_lower`, `b0_lower`, `leaf1_lower`) -/

theorem aux06Pol_wf : Pol4WF 8 aux06Pol := checkPol4WF_sound 8 aux06Pol rfl
theorem b0Pol_wf : Pol4WF 7 b0Pol := checkPol4WF_sound 7 b0Pol rfl
theorem leaf1Pol_wf : Pol4WF 5 leaf1Pol := checkPol4WF_sound 5 leaf1Pol rfl
theorem s7Pol_wf : Pol4WF 7 s7Pol := checkPol4WF_sound 7 s7Pol rfl
theorem s8Pol_wf : Pol4WF 8 s8Pol := checkPol4WF_sound 8 s8Pol rfl

/-- **Auxiliary Lower Bound 1 (`aux06_lower`):** `MC(O05|_{0x6, 0x111}) ≥ 6`. -/
theorem aux06_lower (F : Fin 4 → Signal (Vec 8)) (hpol : HasPolar4 8 aux06Pol F)
    {k : Nat} (prog : Restriction.Program k (rawInputs 8) (outFam F [1, 2, 4, 8])) : 6 ≤ k := by
  have hPl := aux06Planes_ok
  simp only [checkAux06Planes, Bool.and_eq_true, List.all_eq_true] at hPl
  rcases hPl with ⟨hCov, hpAll⟩
  have hW_sound : ∀ (w : Nat) (cw : Bool) {r : Nat},
      0 < w → w < 256 → aux06IsKilled w = true →
      Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 w cw) (outFam F [1, 2, 4, 8])) →
      5 ≤ r := by
    intro w cw r hw0 hw hkill prW
    have hwok := allAux06W_ok w hw0 hw
    unfold aux06IsKilled at hkill
    unfold checkAux06W at hwok
    cases hget : getAux06W w with
    | none => rw [hget] at hkill; cases hkill
    | some qp =>
      rcases qp with ⟨q, sub⟩
      rw [hget] at hwok
      simp only [Bool.and_eq_true] at hwok
      obtain ⟨hpolQ, hwfQ⟩ := checkRestrictPol_sound 8 (by omega) aux06Pol q w hw0 hw aux06Pol_wf hwok.1 F hpol cw
      have prW' : Restriction.Program r (rawInputs 7)
          (outFam (fun b => Restriction.pull (restrictVecEmb 8 w cw) (F b)) [1, 2, 4, 8]) := by
        apply decode prW
        rintro _ ⟨g, hg, rfl⟩
        exact .base _ ⟨comb4 F g, ⟨g, hg, rfl⟩, funext fun y => by simp [Restriction.pull, comb4]⟩
      exact checkPureProof_sound 2 7 4 5 q [] sub _ (by omega) (by omega) (by omega)
        (Or.inr rfl) (fun h => by cases h) hpolQ hwfQ hwok.2 (fun _ _ _ _ _ h => by cases h) prW'
  have hP_sound : ∀ (u v : Nat) (c1 c2 : Bool) {r : Nat},
      hasPureP aux06Planes u v = true →
      Restriction.Program r (oracleInputs 8 [u, v]) (outFam F [1, 2, 4, 8]) →
      Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 u c1) (outFam F [1, 2, 4, 8])) →
      Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 v c2) (outFam F [1, 2, 4, 8])) →
      Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 (xor11 u v) (xor c1 (xor c2 true))) (outFam F [1, 2, 4, 8])) →
      5 ≤ r := by
    intro u v c1 c2 r hhas pOr pU pV pUV
    simp only [hasPureP, List.any_eq_true] at hhas
    obtain ⟨pl, hmem, hmatch⟩ := hhas
    have hpl := hpAll pl hmem
    cases pl with
    | dp a b cert =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch; rcases hmatch with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hpl
      rcases hpl with ⟨⟨⟨⟨⟨⟨_, ha⟩, _⟩, hb⟩, _⟩, hbnd⟩, hcert⟩
      have hlb := checkCert4O_sound 8 (by omega) aux06Pol [a, b]
        (fun wf hwf' => by simp at hwf'; rcases hwf' with rfl | rfl <;> assumption)
        F hpol aux06Pol_wf 4 [1, 2, 4, 8] cert hcert pOr
      exact Nat.le_trans hbnd hlb
    | pr a b d w cm prQ cert =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch; rcases hmatch with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hpl
      rcases hpl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ha⟩, _⟩, hb⟩, _⟩, hw0⟩, hw⟩, hin⟩, _⟩, _⟩, hcm0⟩, hcm⟩, hpr⟩, hres⟩, hbnd⟩, hcert⟩
      have hlb := checkPeelRestrict_elim (by omega) aux06Pol prQ F hpol aux06Pol_wf (Or.inr rfl)
        (fun h => by cases h) a b d w cm cert ha hb hw0 hw hin hcm0 hcm hpr hres rfl hcert pOr
      omega
    | col a b colW colQ sub =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch; rcases hmatch with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hpl
      rcases hpl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hw0⟩, hw⟩, hin⟩, hres⟩, hsub⟩
      have hchoose : ∃ cw : Bool, Restriction.Program r (rawInputs 7)
          (image (restrictVecEmb 8 colW cw) (outFam F [1, 2, 4, 8])) := by
        rcases inSpan2_mem hin with rfl | rfl | rfl
        · exact ⟨c1, pU⟩
        · exact ⟨c2, pV⟩
        · exact ⟨xor c1 (xor c2 true), pUV⟩
      obtain ⟨cw, prW⟩ := hchoose
      obtain ⟨hpolQ, hwfQ⟩ := checkRestrictPol_sound 8 (by omega) aux06Pol colQ colW hw0 hw aux06Pol_wf hres F hpol cw
      have prW' : Restriction.Program r (rawInputs 7)
          (outFam (fun b => Restriction.pull (restrictVecEmb 8 colW cw) (F b)) [1, 2, 4, 8]) := by
        apply decode prW
        rintro _ ⟨g, hg, rfl⟩
        exact .base _ ⟨comb4 F g, ⟨g, hg, rfl⟩, funext fun y => by simp [Restriction.pull, comb4]⟩
      exact checkPureProof_sound 2 7 4 5 colQ [] sub _ (by omega) (by omega) (by omega)
        (Or.inr rfl) (fun h => by cases h) hpolQ hwfQ hsub (fun _ _ _ _ _ h => by cases h) prW'
  have hCase : ∀ (a b : Nat) (ca cb : Bool) {r : Nat},
      0 < a → a < b → b < xor11 a b → xor11 a b < 256 →
      Restriction.Program r (oracleInputs 8 [a, b]) (outFam F [1, 2, 4, 8]) →
      Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 a ca) (outFam F [1, 2, 4, 8])) →
      Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 b cb) (outFam F [1, 2, 4, 8])) →
      Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 (xor11 a b) (xor ca (xor cb true))) (outFam F [1, 2, 4, 8])) →
      5 ≤ r := by
    intro a b ca cb r ha0 hab hbab hltab pOr pA pB pAB
    by_cases hka : aux06IsKilled a = true
    · exact hW_sound a ca ha0 (by omega) hka pA
    · by_cases hkb : aux06IsKilled b = true
      · exact hW_sound b cb (by omega) (by omega) hkb pB
      · by_cases hkab : aux06IsKilled (xor11 a b) = true
        · exact hW_sound (xor11 a b) (xor ca (xor cb true)) (by omega) hltab hkab pAB
        · have hkaf : aux06IsKilled a = false := by cases h : aux06IsKilled a with | false => rfl | true => exact absurd h hka
          have hkbf : aux06IsKilled b = false := by cases h : aux06IsKilled b with | false => rfl | true => exact absurd h hkb
          have hkabf : aux06IsKilled (xor11 a b) = false := by cases h : aux06IsKilled (xor11 a b) with | false => rfl | true => exact absurd h hkab
          have hrow := checkRangeBin_sound (checkPurePlaneRow 256 8 aux06IsKilled aux06Planes [])
            8 1 256 a (by decide) hCov ha0 (by omega)
          simp only [checkPurePlaneRow, hkaf, Bool.false_eq_true, ↓reduceIte] at hrow
          have hcell := checkRangeBin_sound _ 8 (a + 1) 256 b (by change 256 - (a + 1) ≤ 256; omega) hrow (by omega) (by omega)
          simp only [show decide (b < xor11 a b) = true from decide_eq_true hbab,
            hkbf, hkabf, Bool.not_false, Bool.and_self, ↓reduceIte, List.any_nil, Bool.false_or] at hcell
          exact hP_sound a b ca cb hcell pOr pA pB pAB
  induction k with
  | zero =>
    have h0res : ∀ w cw, Restriction.Program 0 (rawInputs 7) (image (restrictVecEmb 8 w cw) (outFam F [1, 2, 4, 8])) :=
      fun w cw => programPull prog (restrictVecEmb 8 w cw) (by rintro _ ⟨i, rfl⟩; exact restrictVecEmb_aff 8 w cw i)
    have h0or : Restriction.Program 0 (oracleInputs 8 [1, 2]) (outFam F [1, 2, 4, 8]) :=
      program_image_id (programPull prog id (fun f hf => .base f (Or.inl hf)))
    have := hCase 1 2 false false (by omega) (by omega) (by decide) (by decide) h0or (h0res 1 false) (h0res 2 false) (h0res 3 true)
    omega
  | succ k' ihk =>
    rcases peel_first_gate_norm 8 (by omega) prog with hsmall |
      ⟨a, b, ca, cb, ha0, hab, hbab, hltab, _, pOr, pA, pB, pAB⟩
    · exact Nat.le_trans (ihk hsmall) (Nat.le_succ k')
    · have := hCase a b ca cb ha0 hab hbab hltab pOr pA pB pAB; omega

/-- **Auxiliary Lower Bound 2 (`b0_lower`):** `MC(B0) ≥ 5`. -/
theorem b0_lower (F : Fin 4 → Signal (Vec 7)) (hpol : HasPolar4 7 b0Pol F)
    (hF3 : F 3 = fun _ => false)
    {k : Nat} (prog : Restriction.Program k (rawInputs 7) (outFam F [1, 2, 4])) : 5 ≤ k :=
  checkPureProof_sound 3 7 3 5 b0Pol [] b0Proof F (by omega) (by omega) (by omega)
    (Or.inl rfl) (fun _ => hF3) hpol b0Pol_wf b0_ok (fun _ _ _ _ _ h => by cases h) prog

/-- Canonical 5-var target `leaf1F` on `(0:a, 1:c, 2:x0, 3:y0, 4:y1)`:
    `(a x0, c x0, c y0 ⊕ (a ⊕ y0) y1, 0)`. -/
def leaf1F : Fin 4 → Signal (Vec 5)
  | ⟨0, _⟩ => fun z => z 0 && z 2
  | ⟨1, _⟩ => fun z => z 1 && z 2
  | ⟨2, _⟩ => fun z => xor (z 1 && z 3) (xor (z 0) (z 3) && z 4)
  | ⟨3, _⟩ => fun _ => false

theorem leaf1F_hasPolar4 : HasPolar4 5 leaf1Pol leaf1F := by
  intro b x y
  rcases b with ⟨bv, hbv⟩
  have hfin : List.finRange 5 = [0, 1, 2, 3, 4] := rfl
  have hd : ∀ (r : Nat) (z : Vec 5), dotVec 5 r z =
      xor (b0 r && z 0) (xor (b1 r && z 1) (xor (b2 r && z 2) (xor (b3 r && z 3) (b4 r && z 4)))) := fun r z => by
    unfold dotVec; rw [hfin]; simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]; rfl
  match bv with
  | 0 =>
    change xor (xor (leaf1F 0 (xorVec x y)) (leaf1F 0 x)) (xor (leaf1F 0 y) (leaf1F 0 (zeroVec 5))) = polEval 5 leaf1Pol 1 x y
    simp only [leaf1F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, leaf1Pol, b0, b1, b2, b3, b4,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    change xor (xor (xor (x 0) (y 0) && xor (x 2) (y 2)) (x 0 && x 2)) (y 0 && y 2) = xor (x 0 && y 2) (x 2 && y 0)
    cases x 0 <;> cases y 0 <;> cases x 2 <;> cases y 2 <;> rfl
  | 1 =>
    change xor (xor (leaf1F 1 (xorVec x y)) (leaf1F 1 x)) (xor (leaf1F 1 y) (leaf1F 1 (zeroVec 5))) = polEval 5 leaf1Pol 2 x y
    simp only [leaf1F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, leaf1Pol, b0, b1, b2, b3, b4,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    change xor (xor (xor (x 1) (y 1) && xor (x 2) (y 2)) (x 1 && x 2)) (y 1 && y 2) = xor (x 1 && y 2) (x 2 && y 1)
    cases x 1 <;> cases y 1 <;> cases x 2 <;> cases y 2 <;> rfl
  | 2 =>
    change xor (xor (leaf1F 2 (xorVec x y)) (leaf1F 2 x)) (xor (leaf1F 2 y) (leaf1F 2 (zeroVec 5))) = polEval 5 leaf1Pol 4 x y
    simp only [leaf1F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, leaf1Pol, b0, b1, b2, b3, b4,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    change xor (xor (xor (xor (x 1) (y 1) && xor (x 3) (y 3)) (xor (xor (x 0) (y 0)) (xor (x 3) (y 3)) && xor (x 4) (y 4)))
                    (xor (x 1 && x 3) (xor (x 0) (x 3) && x 4)))
               (xor (y 1 && y 3) (xor (y 0) (y 3) && y 4)) =
      xor (xor (xor (x 0 && y 4) (x 1 && y 3)) (x 3 && xor (y 1) (y 4))) (x 4 && xor (y 0) (y 3))
    have h : ∀ x0 y0 x1 y1 x3 y3 x4 y4 : Bool,
        xor (xor (xor (xor x1 y1 && xor x3 y3) (xor (xor x0 y0) (xor x3 y3) && xor x4 y4))
                 (xor (x1 && x3) (xor x0 x3 && x4)))
            (xor (y1 && y3) (xor y0 y3 && y4)) =
        xor (xor (xor (x0 && y4) (x1 && y3)) (x3 && xor y1 y4)) (x4 && xor y0 y3) := by decide
    exact h (x 0) (y 0) (x 1) (y 1) (x 3) (y 3) (x 4) (y 4)
  | 3 =>
    change xor (xor (leaf1F 3 (xorVec x y)) (leaf1F 3 x)) (xor (leaf1F 3 y) (leaf1F 3 (zeroVec 5))) = polEval 5 leaf1Pol 8 x y
    simp only [leaf1F, Bool.false_and, Bool.xor_false, polEval, leaf1Pol, b0, b1, b2, b3, b4,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
  | _ + 4 => omega

private theorem not_prog1_rank4_4 (f : Signal (Vec 4))
    (hpol : ∀ x y : Vec 4, xor (xor (f (xorVec x y)) (f x)) (xor (f y) (f (zeroVec 4))) =
      xor (xor (x 0 && y 3) (x 3 && y 0)) (xor (x 1 && y 2) (x 2 && y 1))) :
    ¬ Restriction.Program 1 (rawInputs 4) (fun g => g = f) := by
  intro p1
  -- Extract f = (L1 * L2) ^ aff and evaluate polar on 4 basis vectors (0,1,2,3): rank 4 vs rank <= 2!
  cases p1 with
  | @gate _ _ _ u v hu hv tail =>
    cases tail with
    | done hT =>
      have hf := hT f rfl
      obtain ⟨a, b, hb, heq⟩ := lastCoeff hf
      obtain ⟨w1, c1, _, rfl⟩ := aff_rawInputs_form 4 (by omega) hu
      obtain ⟨w2, c2, _, rfl⟩ := aff_rawInputs_form 4 (by omega) hv
      have haff_pol : ∀ (f' : Signal (Vec 4)), Restriction.Aff (rawInputs 4) f' →
          ∀ x y : Vec 4, xor (xor (f' (xorVec x y)) (f' x)) (xor (f' y) (f' (zeroVec 4))) = false := by
        intro f' hf'; induction hf' with
        | konst c => intro _ _; cases c <;> rfl
        | base g hg => rcases hg with ⟨j, rfl⟩; intro x y; simp only [xorVec, zeroVec]; cases x j <;> cases y j <;> rfl
        | add _ _ ih1 ih2 =>
          intro x y; simp only [plus]
          have hs : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
              xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
              xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
          rw [hs, ih1 x y, ih2 x y]; rfl
      have hpol_eq : ∀ x y : Vec 4,
          xor (xor (x 0 && y 3) (x 3 && y 0)) (xor (x 1 && y 2) (x 2 && y 1)) =
          (a && xor (dotVec 4 w1 x && dotVec 4 w2 y) (dotVec 4 w2 x && dotVec 4 w1 y)) := by
        intro x y; rw [← hpol x y]
        have hs : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
            xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
            xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
        have h1 := congrFun heq (xorVec x y); have h2 := congrFun heq x
        have h3 := congrFun heq y; have h4 := congrFun heq (zeroVec 4)
        rw [h1, h2, h3, h4, hs, haff_pol b hb x y, Bool.xor_false]
        cases a
        · simp
        · simp only [↓reduceIte, Bool.true_and, mul, dotVec_xor_right, dotVec_zero_right]
          generalize dotVec 4 w1 x = u1; generalize dotVec 4 w1 y = u2
          generalize dotVec 4 w2 x = v1; generalize dotVec 4 w2 y = v2
          cases c1 <;> cases c2 <;> cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> decide
      have e03 := hpol_eq (basisVec 4 0) (basisVec 4 3)
      have e12 := hpol_eq (basisVec 4 1) (basisVec 4 2)
      have e01 := hpol_eq (basisVec 4 0) (basisVec 4 1)
      have e02 := hpol_eq (basisVec 4 0) (basisVec 4 2)
      have e31 := hpol_eq (basisVec 4 3) (basisVec 4 1)
      have e32 := hpol_eq (basisVec 4 3) (basisVec 4 2)
      have hb_eval : ∀ i j : Fin 4, basisVec 4 i j = decide (j = i) := fun _ _ => rfl
      simp only [dotVec_basisVec, hb_eval, decide_true, 
        Bool.true_and] at e03 e12 e01 e02 e31 e32
      have h03 : decide ((0 : Fin 4) = 3) = false := rfl
      have h30 : decide ((3 : Fin 4) = 0) = false := rfl
      have h12 : decide ((1 : Fin 4) = 2) = false := rfl
      have h21 : decide ((2 : Fin 4) = 1) = false := rfl
      have h01 : decide ((0 : Fin 4) = 1) = false := rfl
      have h10 : decide ((1 : Fin 4) = 0) = false := rfl
      have h02 : decide ((0 : Fin 4) = 2) = false := rfl
      have h20 : decide ((2 : Fin 4) = 0) = false := rfl
      have h31 : decide ((3 : Fin 4) = 1) = false := rfl
      have h13 : decide ((1 : Fin 4) = 3) = false := rfl
      have h32 : decide ((3 : Fin 4) = 2) = false := rfl
      have h23 : decide ((2 : Fin 4) = 3) = false := rfl
      have hv0 : (0 : Fin 4).val = 0 := rfl
      have hv1 : (1 : Fin 4).val = 1 := rfl
      have hv2 : (2 : Fin 4).val = 2 := rfl
      have hv3 : (3 : Fin 4).val = 3 := rfl
      simp only [h03, h30, h12, h21, h01, h10, h02, h20, h31, h13, h32, h23, hv0, hv1, hv2, hv3,
        Bool.false_and, Bool.xor_false, Bool.false_xor] at e03 e12 e01 e02 e31 e32
      revert e03 e12 e01 e02 e31 e32
      generalize bit11 w1 0 = p0; generalize bit11 w2 0 = q0
      generalize bit11 w1 1 = p1; generalize bit11 w2 1 = q1
      generalize bit11 w1 2 = p2; generalize bit11 w2 2 = q2
      generalize bit11 w1 3 = p3; generalize bit11 w2 3 = q3
      cases a <;> cases p0 <;> cases q0 <;> cases p1 <;> cases q1 <;>
      cases p2 <;> cases q2 <;> cases p3 <;> cases q3 <;> decide

/-- **Auxiliary Lower Bound 3b (`leaf1_lower`):** `MC(Leaf1) ≥ 4`. -/
theorem leaf1_lower (F : Fin 4 → Signal (Vec 5)) (hpol : HasPolar4 5 leaf1Pol F)
    (_hF3 : F 3 = fun _ => false)
    {k : Nat} (prog : Restriction.Program k (rawInputs 5) (outFam F [1, 2, 4])) : 4 ≤ k := by
  have progL : Restriction.Program k (rawInputs 5) (outFam leaf1F [1, 2, 4]) :=
    program_replace_same_polar hpol leaf1F_hasPolar4 (fun f hf => .base f hf) prog
  apply checkPureProof_sound 3 5 3 4 leaf1Pol [(1, 4), (2, 4), (3, 4)] leaf1Proof leaf1F
    (by omega) (by omega) (by omega) (Or.inl rfl) (fun _ => rfl) leaf1F_hasPolar4 leaf1Pol_wf leaf1_ok _ progL
  intro u v c1 c2 r hmem _ _ _ _ pAW _ _ _ _
  by_cases hr : 3 ≤ r
  · exact hr
  · exfalso
    have pAW2 : Restriction.Program 2
        (addWire (rawInputs 5) (mul (fun x => xor c1 (dotVec 5 u x)) (fun x => xor c2 (dotVec 5 v x))))
        (outFam leaf1F [1, 2, 4]) := program_weaken (by omega) pAW
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    -- Setting x0 := false and substituting a := a' ^ y0: emb (a', c, y0, y1) = (a'^y0, c, false, y0, y1)
    let emb : Vec 4 → Vec 5 := fun z i =>
      match i.val with | 0 => xor (z 0) (z 2) | 1 => z 1 | 2 => false | 3 => z 2 | _ => z 3
    have hraw_emb : ∀ f, rawInputs 5 f → Restriction.Aff (rawInputs 4) (Restriction.pull emb f) := by
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      match i with
      | 0 => exact .add (.base _ ⟨0, rfl⟩) (.base _ ⟨2, rfl⟩)
      | 1 => exact .base _ ⟨1, rfl⟩
      | 2 => exact .konst false
      | 3 => exact .base _ ⟨2, rfl⟩
      | 4 => exact .base _ ⟨3, rfl⟩
      | _ + 5 => omega
    have hdot4 : ∀ z : Vec 4, dotVec 5 4 (emb z) = false := fun z => by
      have hfin : List.finRange 5 = [0, 1, 2, 3, 4] := rfl
      unfold dotVec; rw [hfin]
      change xor (false && xor (z 0) (z 2)) (xor (false && z 1) (xor (true && false) (xor (false && z 2) (xor (false && z 3) false)))) = false
      simp
    have hg_emb : Restriction.Aff (rawInputs 4)
        (Restriction.pull emb (mul (fun x => xor c1 (dotVec 5 u x)) (fun x => xor c2 (dotVec 5 4 x)))) := by
      have heq : Restriction.pull emb (mul (fun x => xor c1 (dotVec 5 u x)) (fun x => xor c2 (dotVec 5 4 x))) =
          if c2 then Restriction.pull emb (fun x => xor c1 (dotVec 5 u x)) else fun _ => false := by
        funext z; simp only [Restriction.pull, mul, hdot4 z, Bool.xor_false]; cases c2 <;> simp [Restriction.pull]
      rw [heq]; cases c2
      · exact .konst false
      · exact affPull' (B := rawInputs 5) (.add (.konst c1) (dotVec_aff 5 u)) emb hraw_emb
    have hB_mc2 : ¬ Restriction.Program 1 (rawInputs 4) (fun f => f = Restriction.pull emb (leaf1F 2)) := by
      apply not_prog1_rank4_4
      intro x y
      have heval : ∀ z : Vec 4, Restriction.pull emb (leaf1F 2) z = xor (z 1 && z 2) (z 0 && z 3) := fun z => by
        change xor (z 1 && z 2) (xor (xor (z 0) (z 2)) (z 2) && z 3) = xor (z 1 && z 2) (z 0 && z 3)
        have hc : xor (xor (z 0) (z 2)) (z 2) = z 0 := by cases z 0 <;> cases z 2 <;> rfl
        rw [hc]
      rw [heval (xorVec x y), heval x, heval y, heval (zeroVec 4)]
      simp only [xorVec, zeroVec, Bool.false_and, Bool.xor_false]
      have h : ∀ x0 y0 x1 y1 x2 y2 x3 y3 : Bool,
          xor (xor (xor (xor x1 y1 && xor x2 y2) (xor x0 y0 && xor x3 y3)) (xor (x1 && x2) (x0 && x3)))
              (xor (y1 && y2) (y0 && y3)) =
          xor (xor (x0 && y3) (x3 && y0)) (xor (x1 && y2) (x2 && y1)) := by decide
      exact h (x 0) (y 0) (x 1) (y 1) (x 2) (y 2) (x 3) (y 3)
    have hNotAffOfPol : ∀ (u0 : Nat) (o : Fin 4) (x0 y0 : Vec 5),
        (xor (xor (leaf1F o (xorVec x0 y0)) (leaf1F o x0)) (xor (leaf1F o y0) (leaf1F o (zeroVec 5))) ≠ false) →
        (xor (dotVec 5 u0 x0 && dotVec 5 4 y0) (dotVec 5 4 x0 && dotVec 5 u0 y0) = false) →
        ¬ Restriction.Aff
          (addWire (rawInputs 5) (mul (fun x => xor c1 (dotVec 5 u0 x)) (fun x => xor c2 (dotVec 5 4 x))))
          (leaf1F o) := by
      intro u0 o x0 y0 hne hg0 haff
      obtain ⟨a, b, hb, heq⟩ := lastCoeff haff
      have haff_pol : ∀ (f' : Signal (Vec 5)), Restriction.Aff (rawInputs 5) f' →
          ∀ x y : Vec 5, xor (xor (f' (xorVec x y)) (f' x)) (xor (f' y) (f' (zeroVec 5))) = false := by
        intro f' hf'; induction hf' with
        | konst c => intro _ _; cases c <;> rfl
        | base g hg => rcases hg with ⟨j, rfl⟩; intro x y; simp only [xorVec, zeroVec]; cases x j <;> cases y j <;> rfl
        | add _ _ ih1 ih2 =>
          intro x y; simp only [plus]
          have hs : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
              xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
              xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
          rw [hs, ih1 x y, ih2 x y]; rfl
      have hs : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
          xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
          xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
      have hcalc : xor (xor (leaf1F o (xorVec x0 y0)) (leaf1F o x0)) (xor (leaf1F o y0) (leaf1F o (zeroVec 5))) = false := by
        rw [congrFun heq (xorVec x0 y0), congrFun heq x0, congrFun heq y0, congrFun heq (zeroVec 5), hs, haff_pol b hb x0 y0, Bool.xor_false]
        cases a
        · simp
        · simp only [↓reduceIte, mul, dotVec_xor_right, dotVec_zero_right]
          have hmg : xor (xor ((xor c1 (xor (dotVec 5 u0 x0) (dotVec 5 u0 y0))) && (xor c2 (xor (dotVec 5 4 x0) (dotVec 5 4 y0))))
                              ((xor c1 (dotVec 5 u0 x0)) && (xor c2 (dotVec 5 4 x0))))
                         (xor ((xor c1 (dotVec 5 u0 y0)) && (xor c2 (dotVec 5 4 y0)))
                              ((xor c1 false) && (xor c2 false))) =
              xor (dotVec 5 u0 x0 && dotVec 5 4 y0) (dotVec 5 4 x0 && dotVec 5 u0 y0) := by
            generalize dotVec 5 u0 x0 = p1; generalize dotVec 5 u0 y0 = p2
            generalize dotVec 5 4 x0 = q1; generalize dotVec 5 4 y0 = q2
            cases c1 <;> cases c2 <;> cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> decide
          rw [hmg, hg0]
      exact hne hcalc
    have hrun : ∀ (u0 : Nat) (oA : Fin 4) (hA_emb : Restriction.Aff (rawInputs 4) (Restriction.pull emb (leaf1F oA)))
        (hA_not : ¬ Restriction.Aff (addWire (rawInputs 5) (mul (fun x => xor c1 (dotVec 5 u0 x)) (fun x => xor c2 (dotVec 5 4 x)))) (leaf1F oA))
        (hmemA : comb4 leaf1F (pow2 oA.val) = leaf1F oA) (hgA : pow2 oA.val ∈ ([1, 2, 4] : List Nat)),
        u = u0 → v = 4 → False := by
      intro u0 oA hA_emb hA_not hmemA hgA hu_eq hv_eq
      subst hu_eq; subst hv_eq
      have pSub : Restriction.Program 2
          (addWire (rawInputs 5) (mul (fun x => xor c1 (dotVec 5 u x)) (fun x => xor c2 (dotVec 5 4 x))))
          (fun f => f = leaf1F oA ∨ f = leaf1F 2) := by
        apply decode pAW2
        rintro _ (rfl | rfl)
        · rw [← hmemA]; exact .base _ ⟨pow2 oA.val, hgA, rfl⟩
        · have h4 : comb4 leaf1F 4 = leaf1F 2 := funext fun x => by simp [comb4, b0, b1, b2, b3]
          rw [← h4]; exact .base _ ⟨4, .tail _ (.tail _ (.head _)), rfl⟩
      exact two_gates_kill_all_but_mc2 (leaf1F oA) (leaf1F 2) emb
        (by rintro f (hf | rfl); exact hraw_emb f hf; exact hg_emb) hA_emb hA_not hB_mc2 pSub
    have hA0_emb : Restriction.Aff (rawInputs 4) (Restriction.pull emb (leaf1F 0)) := by
      have : Restriction.pull emb (leaf1F 0) = fun _ => false := funext fun z => by simp [Restriction.pull, leaf1F, emb]
      rw [this]; exact .konst false
    have hA1_emb : Restriction.Aff (rawInputs 4) (Restriction.pull emb (leaf1F 1)) := by
      have : Restriction.pull emb (leaf1F 1) = fun _ => false := funext fun z => by simp [Restriction.pull, leaf1F, emb]
      rw [this]; exact .konst false
    rcases hmem with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hrun 1 1 hA1_emb
        (hNotAffOfPol 1 1 (basisVec 5 1) (basisVec 5 2)
          (by simp [leaf1F, xorVec, zeroVec, basisVec])
          (by simp [dotVec_basisVec, bit11, b1, b2]))
        (funext fun x => by simp [comb4, pow2, b0, b1, b2, b3]) (.tail _ (.head _)) hu hv
    · exact hrun 2 0 hA0_emb
        (hNotAffOfPol 2 0 (basisVec 5 0) (basisVec 5 2)
          (by simp [leaf1F, xorVec, zeroVec, basisVec])
          (by simp [dotVec_basisVec, bit11, b0, b2]))
        (funext fun x => by simp [comb4, pow2, b0, b1, b2, b3]) (.head _) hu hv
    · exact hrun 3 0 hA0_emb
        (hNotAffOfPol 3 0 (xorVec (basisVec 5 0) (basisVec 5 1)) (basisVec 5 2)
          (by simp [leaf1F, xorVec, zeroVec, basisVec])
          (by simp [dotVec_xor_right, dotVec_basisVec, bit11, b0, b1, b2]))
        (funext fun x => by simp [comb4, pow2, b0, b1, b2, b3]) (.head _) hu hv

/-! ### 7. Auxiliary Lower Bound 3 (`s7_lower`: `MC(S7) ≥ 6`) -/

/-- Canonical 7-var target `s7F` on `(0:a, 1:c, 2:α, 3:b', 4:x0, 5:y0, 6:y1)`:
    `(a x0, c x0, (a ⊕ α) y0 ⊕ b' y1, c y0 ⊕ α y1)`. -/
def s7F : Fin 4 → Signal (Vec 7)
  | ⟨0, _⟩ => fun z => z 0 && z 4
  | ⟨1, _⟩ => fun z => z 1 && z 4
  | ⟨2, _⟩ => fun z => xor (xor (z 0) (z 2) && z 5) (z 3 && z 6)
  | ⟨3, _⟩ => fun z => xor (z 1 && z 5) (z 2 && z 6)

theorem s7F_hasPolar4 : HasPolar4 7 s7Pol s7F := by
  intro b x y
  rcases b with ⟨bv, hbv⟩
  have hfin : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  have hd : ∀ (r : Nat) (z : Vec 7), dotVec 7 r z =
      xor (b0 r && z 0) (xor (b1 r && z 1) (xor (b2 r && z 2) (xor (b3 r && z 3)
        (xor (b4 r && z 4) (xor (b5 r && z 5) (b6 r && z 6)))))) := fun r z => by
    unfold dotVec; rw [hfin]; simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]; rfl
  match bv with
  | 0 =>
    change xor (xor (s7F 0 (xorVec x y)) (s7F 0 x)) (xor (s7F 0 y) (s7F 0 (zeroVec 7))) = polEval 7 s7Pol 1 x y
    simp only [s7F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, s7Pol, b0, b1, b2, b3, b4, b5, b6,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    change xor (xor (xor (x 0) (y 0) && xor (x 4) (y 4)) (x 0 && x 4)) (y 0 && y 4) = xor (x 0 && y 4) (x 4 && y 0)
    cases x 0 <;> cases y 0 <;> cases x 4 <;> cases y 4 <;> rfl
  | 1 =>
    change xor (xor (s7F 1 (xorVec x y)) (s7F 1 x)) (xor (s7F 1 y) (s7F 1 (zeroVec 7))) = polEval 7 s7Pol 2 x y
    simp only [s7F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, s7Pol, b0, b1, b2, b3, b4, b5, b6,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    change xor (xor (xor (x 1) (y 1) && xor (x 4) (y 4)) (x 1 && x 4)) (y 1 && y 4) = xor (x 1 && y 4) (x 4 && y 1)
    cases x 1 <;> cases y 1 <;> cases x 4 <;> cases y 4 <;> rfl
  | 2 =>
    change xor (xor (s7F 2 (xorVec x y)) (s7F 2 x)) (xor (s7F 2 y) (s7F 2 (zeroVec 7))) = polEval 7 s7Pol 4 x y
    simp only [s7F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, s7Pol, b0, b1, b2, b3, b4, b5, b6,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    have hxa : xor (xor (x 0) (y 0)) (xor (x 2) (y 2)) = xor (xor (x 0) (x 2)) (xor (y 0) (y 2)) := by
      cases x 0 <;> cases y 0 <;> cases x 2 <;> cases y 2 <;> rfl
    rw [hxa]
    have h2 : ∀ a1 b1 a2 b2 c1 d1 c2 d2 : Bool,
        xor (xor (xor (xor a1 a2 && xor b1 b2) (xor c1 c2 && xor d1 d2)) (xor (a1 && b1) (c1 && d1)))
            (xor (a2 && b2) (c2 && d2)) =
        xor (xor (a1 && b2) (b1 && a2)) (xor (c1 && d2) (d1 && c2)) := by decide
    rw [h2 (xor (x 0) (x 2)) (x 5) (xor (y 0) (y 2)) (y 5) (x 3) (x 6) (y 3) (y 6)]
    have hm : ∀ x0 x2 x3 x5 x6 y0 y2 y3 y5 y6 : Bool,
        xor (xor (xor x0 x2 && y5) (x5 && xor y0 y2)) (xor (x3 && y6) (x6 && y3)) =
        xor (xor (xor (xor (x0 && y5) (x2 && y5)) (x3 && y6)) (x5 && xor y0 y2)) (x6 && y3) := by
      have h1 : ∀ a b u : Bool, (xor a b && u) = xor (a && u) (b && u) := by decide
      have h5 : ∀ p1 p2 p3 p4 p5 : Bool,
          xor (xor (xor p1 p2) p4) (xor p3 p5) = xor (xor (xor (xor p1 p2) p3) p4) p5 := by decide
      intro x0 x2 x3 x5 x6 y0 y2 y3 y5 y6; rw [h1 x0 x2 y5]; exact h5 _ _ _ _ _
    exact hm (x 0) (x 2) (x 3) (x 5) (x 6) (y 0) (y 2) (y 3) (y 5) (y 6)
  | 3 =>
    change xor (xor (s7F 3 (xorVec x y)) (s7F 3 x)) (xor (s7F 3 y) (s7F 3 (zeroVec 7))) = polEval 7 s7Pol 8 x y
    simp only [s7F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, s7Pol, b0, b1, b2, b3, b4, b5, b6,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    have h2 : ∀ a1 b1 a2 b2 c1 d1 c2 d2 : Bool,
        xor (xor (xor (xor a1 a2 && xor b1 b2) (xor c1 c2 && xor d1 d2)) (xor (a1 && b1) (c1 && d1)))
            (xor (a2 && b2) (c2 && d2)) =
        xor (xor (a1 && b2) (b1 && a2)) (xor (c1 && d2) (d1 && c2)) := by decide
    rw [h2 (x 1) (x 5) (y 1) (y 5) (x 2) (x 6) (y 2) (y 6)]
    have h4 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor (xor p r) q) s := by decide
    exact h4 _ _ _ _
  | _ + 4 => omega

private theorem actMat_lt_pow2 (n : Nat) (hn7 : 7 ≤ n) (hn8 : n ≤ 8) (B : List Nat) (hB : ∀ r ∈ B, r < pow2 n) (w : Nat) :
    actMat B w < pow2 n := by
  have haux : ∀ i rs x0 x1 x2 x3 x4 x5 x6 x7,
      (n = 7 → x7 = false) →
      (∀ r ∈ rs, r < pow2 n) →
      actMatAux w i rs x0 x1 x2 x3 x4 x5 x6 x7 false false false < pow2 n := by
    intro i rs; induction rs generalizing i with
    | nil =>
      intro x0 x1 x2 x3 x4 x5 x6 x7 hx7 _
      have h1 : ∀ (b : Bool) (c : Nat), (if b then c else 0) ≤ c := fun b c => by cases b <;> simp
      have h78 : n = 7 ∨ n = 8 := by omega
      rcases h78 with rfl | rfl
      · rw [hx7 rfl]
        simp only [actMatAux, pack11, pow2]
        have := h1 x0 1; have := h1 x1 2; have := h1 x2 4; have := h1 x3 8
        have := h1 x4 16; have := h1 x5 32; have := h1 x6 64; simp; omega
      · simp only [actMatAux, pack11, pow2]
        have := h1 x0 1; have := h1 x1 2; have := h1 x2 4; have := h1 x3 8
        have := h1 x4 16; have := h1 x5 32; have := h1 x6 64; have := h1 x7 128; simp; omega
    | cons r rs ih =>
      intro x0 x1 x2 x3 x4 x5 x6 x7 hx7 hbd
      have hr : r < pow2 n := hbd r (.head _)
      have hb8 : b8 r = false := bit11_eq_false_of_lt_pow2 n r 8 (by omega) hr (by omega)
      have hb9 : b9 r = false := bit11_eq_false_of_lt_pow2 n r 9 (by omega) hr (by omega)
      have hb10 : b10 r = false := bit11_eq_false_of_lt_pow2 n r 10 (by omega) hr (by omega)
      simp only [actMatAux]
      split
      · simp only [hb8, hb9, hb10, Bool.xor_false]
        exact ih (i + 1) _ _ _ _ _ _ _ _
          (fun hn' => by
            have hb7 : b7 r = false := bit11_eq_false_of_lt_pow2 n r 7 (by omega) hr (by omega)
            rw [hx7 hn', hb7]; rfl)
          (fun r' hr' => hbd r' (.tail _ hr'))
      · exact ih (i + 1) _ _ _ _ _ _ _ _ hx7 (fun r' hr' => hbd r' (.tail _ hr'))
  exact haux 0 B false false false false false false false false (fun _ => rfl) hB

private theorem getRow_map_actMat (A B : List Nat) (i : Nat) (hi : i < A.length) :
    getRow i (A.map (actMat B)) = actMat B (getRow i A) := by
  induction A generalizing i with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

private theorem matApplyVec_compose (n : Nat) (hn : n ≤ 11) (A B : List Nat) (hAlen : A.length = n)
    (hBlen : B.length = n) (hBbd : ∀ r ∈ B, r < pow2 n) (x : Vec n) :
    matApplyVec n (A.map (actMat B)) x = matApplyVec n A (matApplyVec n B x) := by
  funext i; unfold matApplyVec
  rw [getRow_map_actMat A B i.val (by omega)]
  exact (dotVec_matApplyVec n hn B (getRow i.val A) x hBlen hBbd).symm

private theorem matApplyVec_idRows (n : Nat) (idRows : List Nat)
    (hid : ∀ i : Fin n, dotVec n (getRow i.val idRows) = fun x => x i) (x : Vec n) :
    matApplyVec n idRows x = x := by
  funext i; unfold matApplyVec; rw [hid i]

/-- Drop coordinate `piv` from `x : Vec n`. -/
def dropCoord (n piv : Nat) (x : Vec n) : Vec (n - 1) :=
  fun i => x ⟨if i.val < piv then i.val else i.val + 1, by have := i.isLt; split <;> omega⟩

theorem dropCoord_aff (n piv : Nat) (i : Fin (n - 1)) :
    Restriction.Aff (rawInputs n) (fun x => dropCoord n piv x i) :=
  .base _ ⟨⟨if i.val < piv then i.val else i.val + 1, by have := i.isLt; split <;> omega⟩, rfl⟩

private theorem restrictVecEmb_dropCoord_aux (n w : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n)
    (c : Bool) (x : Vec n) (hdot : dotVec n w x = c) :
    restrictVecEmb n w c (dropCoord n (ctz11 w) x) = x := by
  have ⟨hp_lt, hp_bit⟩ := bit11_ctz11 n w hn h0 hw
  let p := ctz11 w
  -- Prove coordinatewise: for i ≠ p it is rfl; for i = p it follows from dotVec_restrictVecEmb!
  have hne : ∀ i : Fin n, i.val ≠ p → restrictVecEmb n w c (dropCoord n p x) i = x i := by
    intro i hi
    unfold restrictVecEmb
    have hne_b : (i.val == ctz11 w) = false := beq_false_of_ne hi
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
    have hi_lt : i.val < n := i.isLt
    by_cases hlt : i.val < ctz11 w
    · have hi' : i.val < n - 1 := by omega
      simp only [hlt, ↓reduceIte, hi', ↓reduceDIte, dropCoord]
      congr 1; apply Fin.ext; dsimp only [p]; exact ite_eq_left hlt
    · have hi' : i.val - 1 < n - 1 := by omega
      have hnot' : ¬ (i.val - 1 < p) := by dsimp only [p]; omega
      simp only [hlt, ↓reduceIte, hi', ↓reduceDIte, dropCoord, hnot']
      congr 1; apply Fin.ext; dsimp only; omega
  funext i
  by_cases hip : i.val = p
  · have hdot1 : dotVec n w (restrictVecEmb n w c (dropCoord n p x)) = dotVec n w x := by
      rw [dotVec_restrictVecEmb n w hn h0 hw c (dropCoord n p x), hdot]
    let y := restrictVecEmb n w c (dropCoord n p x)
    have hdiff : dotVec n w (xorVec y x) = false := by
      rw [dotVec_xor_right, hdot1, Bool.xor_self]
    have hbasis : xorVec y x = if xor (y ⟨p, hp_lt⟩) (x ⟨p, hp_lt⟩) then basisVec n ⟨p, hp_lt⟩ else zeroVec n := by
      funext j
      by_cases hjp : j.val = p
      · have hjeq : j = ⟨p, hp_lt⟩ := Fin.ext hjp
        subst hjeq
        change xor (y ⟨p, hp_lt⟩) (x ⟨p, hp_lt⟩) =
          (if xor (y ⟨p, hp_lt⟩) (x ⟨p, hp_lt⟩) then basisVec n ⟨p, hp_lt⟩ else zeroVec n) ⟨p, hp_lt⟩
        cases xor (y ⟨p, hp_lt⟩) (x ⟨p, hp_lt⟩) <;> simp [basisVec, zeroVec]
      · have heq := hne j hjp
        have hjne : j ≠ ⟨p, hp_lt⟩ := fun h => hjp (congrArg Fin.val h)
        change xor (y j) (x j) = (if xor (y ⟨p, hp_lt⟩) (x ⟨p, hp_lt⟩) then basisVec n ⟨p, hp_lt⟩ else zeroVec n) j
        rw [show y j = x j from heq, Bool.xor_self]
        cases xor (y ⟨p, hp_lt⟩) (x ⟨p, hp_lt⟩) <;> simp [basisVec, zeroVec, decide_eq_false hjne]
    rw [hbasis] at hdiff
    have heq_p : y ⟨p, hp_lt⟩ = x ⟨p, hp_lt⟩ := by
      cases hxp : xor (y ⟨p, hp_lt⟩) (x ⟨p, hp_lt⟩) with
      | false => revert hxp; cases y ⟨p, hp_lt⟩ <;> cases x ⟨p, hp_lt⟩ <;> decide
      | true => rw [hxp] at hdiff; simp only [↓reduceIte, dotVec_basisVec] at hdiff; rw [hp_bit] at hdiff; cases hdiff
    have hieq : i = ⟨p, hp_lt⟩ := Fin.ext hip
    rw [hieq]; exact heq_p
  · exact hne i hip

/-- Generic BFS symmetry soundness for small systems (`S7`, `S8`). -/
private theorem smallSym_sound (n nouts numGens numSyms : Nat) (hn7 : 7 ≤ n) (hn8 : n ≤ 8)
    (P : Pol4Data) (hwf : Pol4WF n P) (F : Fin 4 → Signal (Vec n)) (hpol : HasPolar4 n P F)
    (hnouts : nouts = 3 ∨ nouts = 4) (h3 : nouts = 3 → F 3 = fun _ => false)
    (idRows : List Nat) (hid_len : idRows.length = n) (hid_bd : ∀ r ∈ idRows, r < pow2 n)
    (hid_vec : ∀ x : Vec n, matApplyVec n idRows x = x)
    (getG : Nat → SmallGen) (getS : Nat → SmallSym)
    (hGens : ∀ g < numGens, checkPolSym n P (getG g).rows (getG g).m0 (getG g).m1 (getG g).m2 (getG g).m3 = true)
    (hSyms : ∀ i < numSyms,
      let s := getS i
      (if i == 0 then s.rows == idRows
       else (s.parent < i) && (s.genIdx < numGens) &&
            (s.rows == (getS s.parent).rows.map (actMat (getG s.genIdx).rows))) = true)
    (sid : Nat) (hsid : sid < numSyms) :
    let M := (getS sid).rows
    M.length = n ∧ (∀ r ∈ M, r < pow2 n) ∧
    (∀ o : Fin 4, o.val < nouts →
      Restriction.Aff (fun h => rawInputs n h ∨ image (matApplyVec n M) (outFam F (outBasisOf nouts)) h) (F o)) := by
  have hstrong : ∀ N, ∀ i < N, i < numSyms →
      let M := (getS i).rows
      M.length = n ∧ (∀ r ∈ M, r < pow2 n) ∧
      (∃ G : Fin 4 → Signal (Vec n), HasPolar4 n P G ∧
        (nouts = 3 → G 3 = fun _ => false) ∧
        ∀ o : Fin 4, o.val < nouts →
          Restriction.Aff (image (matApplyVec n M) (outFam F (outBasisOf nouts))) (G o)) := by
    intro N; induction N with
    | zero => intro _ h; omega
    | succ N ih =>
      intro i hi hlt
      have hnode := hSyms i hlt
      by_cases hi0 : i = 0
      · subst hi0
        simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hnode
        rw [hnode]
        refine ⟨hid_len, hid_bd, ⟨F, hpol, h3, fun o ho => ?_⟩⟩
        have hcomb : F o = Restriction.pull (matApplyVec n idRows) (comb4 F (pow2 o.val)) := by
          funext x; simp only [Restriction.pull, hid_vec]
          rcases o with ⟨ov, hov⟩; match ov with | 0|1|2|3 => simp [comb4, pow2, b0, b1, b2, b3] | _+4 => omega
        have hmem : pow2 o.val ∈ outBasisOf nouts := by
          rcases hnouts with rfl | rfl <;> (rcases o with ⟨ov, hov⟩; match ov with | 0|1|2|3 => simp [outBasisOf, pow2] at ho ⊢; try omega | _+4 => omega)
        exact .base _ ⟨comb4 F (pow2 o.val), ⟨pow2 o.val, hmem, rfl⟩, hcomb⟩
      · have hne : (i == 0) = false := beq_false_of_ne hi0
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnode
        obtain ⟨⟨hp_lt, hg_lt⟩, hrows⟩ := hnode
        obtain ⟨hPlen, hPbd, ⟨Gp, hGp_pol, hGp3, hGp_aff⟩⟩ := ih (getS i).parent (by omega) (by omega)
        have hGchk := hGens (getS i).genIdx hg_lt
        have hGchk' := hGchk
        simp only [checkPolSym, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hGchk'
        have hGlen : (getG (getS i).genIdx).rows.length = n := hGchk'.1.1.1.1.1
        have hGbd : ∀ r ∈ (getG (getS i).genIdx).rows, r < pow2 n := hGchk'.1.1.1.1.2
        let A := (getS (getS i).parent).rows
        let B := (getG (getS i).genIdx).rows
        have hMlen : (getS i).rows.length = n := by rw [hrows, List.length_map, hPlen]
        have hMbd : ∀ r ∈ (getS i).rows, r < pow2 n := by
          rw [hrows]; intro r hr; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr; exact actMat_lt_pow2 n hn7 hn8 B hGbd a
        let G0 : Fin 4 → Signal (Vec n) := fun o x =>
          let g := getG (getS i).genIdx
          let m := match o.val with | 0 => g.m0 | 1 => g.m1 | 2 => g.m2 | _ => g.m3
          comb4 Gp m (matApplyVec n B x)
        have hG0_pol : HasPolar4 n P G0 :=
          checkPolSym_sound n (by omega) P hwf B _ _ _ _ hGchk Gp hGp_pol
        -- When nouts = 3, zero out G 3 (since P.p3 is all zeros from h3)!
        let G : Fin 4 → Signal (Vec n) := fun o => if nouts = 3 ∧ o.val = 3 then (fun _ => false) else G0 o
        have hG_pol : HasPolar4 n P G := by
          intro o x y
          by_cases hc : nouts = 3 ∧ o.val = 3
          · rcases hc with ⟨hn3, ho3⟩
            have ho_eq : o = 3 := Fin.ext ho3
            subst ho_eq
            have h0_G : G 3 = fun _ => false := by dsimp only [G]; rw [ite_eq_left ⟨hn3, rfl⟩]
            have hF3 := hpol 3 x y
            rw [h3 hn3] at hF3
            rw [h0_G]; exact hF3
          · have hG_eq : G o = G0 o := by dsimp only [G]; rw [ite_eq_right hc]
            rw [hG_eq]; exact hG0_pol o x y
        have hG3 : nouts = 3 → G 3 = fun _ => false := fun hn3 => by
          dsimp only [G]; rw [ite_eq_left ⟨hn3, rfl⟩]
        have hG_aff : ∀ o : Fin 4, o.val < nouts →
            Restriction.Aff (image (matApplyVec n (getS i).rows) (outFam F (outBasisOf nouts))) (G o) := by
          intro o ho
          have hnot3 : ¬ (nouts = 3 ∧ o.val = 3) := by omega
          have hGo : G o = G0 o := by dsimp only [G]; simp [hnot3]
          rw [hGo]
          let g := getG (getS i).genIdx
          let m := match o.val with | 0 => g.m0 | 1 => g.m1 | 2 => g.m2 | _ => g.m3
          have h1 : Restriction.Aff (outFam Gp (outBasisOf nouts)) (comb4 Gp m) := by
            rcases hnouts with rfl | rfl
            · exact aff_comb4_outFam3 Gp (hGp3 rfl) m
            · exact aff_comb4_outFam Gp m
          have h2 : Restriction.Aff (image (matApplyVec n B) (outFam Gp (outBasisOf nouts))) (G0 o) :=
            affPull (i := matApplyVec n B) (fun f hf => .base _ ⟨f, hf, rfl⟩) h1
          have hstep : ∀ f, image (matApplyVec n B) (outFam Gp (outBasisOf nouts)) f →
              Restriction.Aff (image (matApplyVec n (getS i).rows) (outFam F (outBasisOf nouts))) f := by
            rintro _ ⟨_, ⟨m', hm', rfl⟩, rfl⟩
            have h3' : Restriction.Aff (image (matApplyVec n A) (outFam F (outBasisOf nouts))) (comb4 Gp m') := by
              have hcm : Restriction.Aff (outFam Gp (outBasisOf nouts)) (comb4 Gp m') := by
                rcases hnouts with rfl | rfl
                · exact aff_comb4_outFam3 Gp (hGp3 rfl) m'
                · exact aff_comb4_outFam Gp m'
              exact affPull (i := id) (by
                rintro _ ⟨m'', hm'', rfl⟩
                rcases hnouts with rfl | rfl
                · change m'' ∈ ([1, 2, 4] : List Nat) at hm''
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm''
                  rcases hm'' with rfl | rfl | rfl
                  · have e : Restriction.pull id (comb4 Gp 1) = Gp 0 := funext fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
                    rw [e]; exact hGp_aff 0 (by omega)
                  · have e : Restriction.pull id (comb4 Gp 2) = Gp 1 := funext fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
                    rw [e]; exact hGp_aff 1 (by omega)
                  · have e : Restriction.pull id (comb4 Gp 4) = Gp 2 := funext fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
                    rw [e]; exact hGp_aff 2 (by omega)
                · change m'' ∈ ([1, 2, 4, 8] : List Nat) at hm''
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm''
                  rcases hm'' with rfl | rfl | rfl | rfl
                  · have e : Restriction.pull id (comb4 Gp 1) = Gp 0 := funext fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
                    rw [e]; exact hGp_aff 0 (by omega)
                  · have e : Restriction.pull id (comb4 Gp 2) = Gp 1 := funext fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
                    rw [e]; exact hGp_aff 1 (by omega)
                  · have e : Restriction.pull id (comb4 Gp 4) = Gp 2 := funext fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
                    rw [e]; exact hGp_aff 2 (by omega)
                  · have e : Restriction.pull id (comb4 Gp 8) = Gp 3 := funext fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
                    rw [e]; exact hGp_aff 3 (by omega)) hcm
            exact affPull (i := matApplyVec n B) (by
              rintro _ ⟨t, ht, rfl⟩
              refine .base _ ⟨t, ht, ?_⟩
              funext x; simp only [Restriction.pull, hrows]
              rw [matApplyVec_compose n (by omega) A B hPlen hGlen hGbd x]) h3'
          exact affPull (i := id) hstep h2
        exact ⟨hMlen, hMbd, ⟨G, hG_pol, hG3, hG_aff⟩⟩
  obtain ⟨hMlen, hMbd, ⟨G, hG_pol, _, hG_aff⟩⟩ := hstrong (sid + 1) sid (by omega) hsid
  refine ⟨hMlen, hMbd, fun o ho => ?_⟩
  have hdiff : Restriction.Aff (rawInputs n) (plus (F o) (G o)) := aff_of_same_polar hpol hG_pol o
  have heq : F o = plus (plus (F o) (G o)) (G o) := by
    funext x; simp only [plus]; cases F o x <;> cases G o x <;> rfl
  rw [heq]
  exact .add
    (affPull' (B := rawInputs n) hdiff id (fun f hf => .base f (Or.inl hf)))
    (affPull' (B := image (matApplyVec n (getS sid).rows) (outFam F (outBasisOf nouts)))
      (hG_aff o ho) id (fun f hf => .base f (Or.inr hf)))

/-- Generic D1 symmetry transport for small systems (`S7`, `S8`). -/
private theorem smallSym_transport_d1 {n nouts k : Nat} (hn : n ≤ 11)
    (F : Fin 4 → Signal (Vec n)) (hnouts : nouts = 3 ∨ nouts = 4)
    (M : List Nat) (hMlen : M.length = n) (hMbd : ∀ r ∈ M, r < pow2 n)
    (hMaff : ∀ o : Fin 4, o.val < nouts →
      Restriction.Aff (fun h => rawInputs n h ∨ image (matApplyVec n M) (outFam F (outBasisOf nouts)) h) (F o))
    (w rep : Nat) (cw : Bool) (hw0 : 0 < w) (hw : w < pow2 n) (hrep0 : 0 < rep) (hrep : rep < pow2 n)
    (hact : actMat M w = rep)
    (pr : Restriction.Program k (rawInputs (n - 1))
      (image (restrictVecEmb n w cw) (outFam F (outBasisOf nouts)))) :
    Restriction.Program k (rawInputs (n - 1))
      (image (restrictVecEmb n rep cw) (outFam F (outBasisOf nouts))) := by
  let emb : Vec (n - 1) → Vec (n - 1) :=
    fun y => dropCoord n (ctz11 w) (matApplyVec n M (restrictVecEmb n rep cw y))
  have hcomp : ∀ y : Vec (n - 1),
      restrictVecEmb n w cw (emb y) = matApplyVec n M (restrictVecEmb n rep cw y) := fun y => by
    apply restrictVecEmb_dropCoord_aux n w hn hw0 hw cw
    rw [dotVec_matApplyVec n hn M w (restrictVecEmb n rep cw y) hMlen hMbd, hact]
    exact dotVec_restrictVecEmb n rep hn hrep0 hrep cw y
  have hp1 : Restriction.Program k (rawInputs (n - 1))
      (image (matApplyVec n M ∘ restrictVecEmb n rep cw) (outFam F (outBasisOf nouts))) := by
    have hp := programPull pr emb (C := rawInputs (n - 1)) (by
      rintro _ ⟨i, rfl⟩
      have h1 : Restriction.Aff (rawInputs n) (fun x => dropCoord n (ctz11 w) (matApplyVec n M x) i) :=
        affPull' (B := rawInputs n) (dropCoord_aff n (ctz11 w) i) (matApplyVec n M)
          (by rintro _ ⟨j, rfl⟩; exact matApplyVec_aff n M j)
      exact affPull' (B := rawInputs n) h1 (restrictVecEmb n rep cw)
        (by rintro _ ⟨j, rfl⟩; exact restrictVecEmb_aff n rep cw j))
    apply decode hp
    rintro _ ⟨t, ht, rfl⟩
    refine .base _ ⟨Restriction.pull (restrictVecEmb n w cw) t, ⟨t, ht, rfl⟩, funext fun y => ?_⟩
    simp only [Restriction.pull, Function.comp, hcomp y]
  apply decodeWithInputs hp1
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  have hpull_o : ∀ o : Fin 4, o.val < nouts →
      Restriction.Aff (fun h => rawInputs (n - 1) h ∨
        image (matApplyVec n M ∘ restrictVecEmb n rep cw) (outFam F (outBasisOf nouts)) h)
        (Restriction.pull (restrictVecEmb n rep cw) (F o)) := fun o ho =>
    affPull' (hMaff o ho) (restrictVecEmb n rep cw) (by
      rintro f (⟨j, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact affPull' (B := rawInputs (n - 1)) (restrictVecEmb_aff n rep cw j) id (fun h hh => .base h (Or.inl hh))
      · exact .base _ (Or.inr ⟨t, ht, rfl⟩))
  rcases hnouts with rfl | rfl
  · change g ∈ ([1, 2, 4] : List Nat) at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · have e : Restriction.pull (restrictVecEmb n rep cw) (comb4 F 1) = Restriction.pull (restrictVecEmb n rep cw) (F 0) :=
        funext fun y => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
      rw [e]; exact hpull_o 0 (by omega)
    · have e : Restriction.pull (restrictVecEmb n rep cw) (comb4 F 2) = Restriction.pull (restrictVecEmb n rep cw) (F 1) :=
        funext fun y => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
      rw [e]; exact hpull_o 1 (by omega)
    · have e : Restriction.pull (restrictVecEmb n rep cw) (comb4 F 4) = Restriction.pull (restrictVecEmb n rep cw) (F 2) :=
        funext fun y => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
      rw [e]; exact hpull_o 2 (by omega)
  · change g ∈ ([1, 2, 4, 8] : List Nat) at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · have e : Restriction.pull (restrictVecEmb n rep cw) (comb4 F 1) = Restriction.pull (restrictVecEmb n rep cw) (F 0) :=
        funext fun y => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
      rw [e]; exact hpull_o 0 (by omega)
    · have e : Restriction.pull (restrictVecEmb n rep cw) (comb4 F 2) = Restriction.pull (restrictVecEmb n rep cw) (F 1) :=
        funext fun y => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
      rw [e]; exact hpull_o 1 (by omega)
    · have e : Restriction.pull (restrictVecEmb n rep cw) (comb4 F 4) = Restriction.pull (restrictVecEmb n rep cw) (F 2) :=
        funext fun y => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
      rw [e]; exact hpull_o 2 (by omega)
    · have e : Restriction.pull (restrictVecEmb n rep cw) (comb4 F 8) = Restriction.pull (restrictVecEmb n rep cw) (F 3) :=
        funext fun y => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
      rw [e]; exact hpull_o 3 (by omega)

private theorem aff_polar_zero {n : Nat} {f : Signal (Vec n)} (hf : Restriction.Aff (rawInputs n) f) :
    ∀ x y : Vec n, xor (xor (f (xorVec x y)) (f x)) (xor (f y) (f (zeroVec n))) = false := by
  induction hf with
  | konst c => intro _ _; cases c <;> rfl
  | base g hg => rcases hg with ⟨j, rfl⟩; intro x y; simp only [xorVec, zeroVec]; cases x j <;> cases y j <;> rfl
  | add _ _ ih1 ih2 =>
    intro x y; simp only [plus]
    have hs : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
        xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
        xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
    rw [hs, ih1 x y, ih2 x y]; rfl

private theorem s7_rep17_lower (cw : Bool) {r : Nat}
    (pr : Restriction.Program r (rawInputs 6) (image (restrictVecEmb 7 17 cw) (outFam s7F [1, 2, 4, 8]))) :
    5 ≤ r := by
  -- emb17 (a', b', c, d', y0, y1) = (a'^d', c, d', b', a'^d'^cw, y0, y1)
  let emb17 : Vec 6 → Vec 7 := fun z i =>
    match i.val with
    | 0 => xor (z 0) (z 3)
    | 1 => z 2
    | 2 => z 3
    | 3 => z 1
    | 4 => xor (xor (z 0) (z 3)) cw
    | 5 => z 4
    | _ => z 5
  have hdot17 : ∀ z : Vec 6, dotVec 7 17 (emb17 z) = cw := fun z => by
    have hfin : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
    unfold dotVec; rw [hfin]
    change xor (true && xor (z 0) (z 3)) (xor (false && z 2) (xor (false && z 3)
      (xor (false && z 1) (xor (true && xor (xor (z 0) (z 3)) cw) (xor (false && z 4) (xor (false && z 5) false)))))) = cw
    cases z 0 <;> cases z 3 <;> cases cw <;> rfl
  have hp1 : Restriction.Program r (rawInputs 6) (image emb17 (outFam s7F [1, 2, 4, 8])) := by
    let e : Vec 6 → Vec 6 := fun z => dropCoord 7 (ctz11 17) (emb17 z)
    have hcomp : ∀ z, restrictVecEmb 7 17 cw (e z) = emb17 z := fun z =>
      restrictVecEmb_dropCoord_aux 7 17 (by omega) (by omega) (by decide) cw (emb17 z) (hdot17 z)
    have haff : ∀ f, rawInputs 6 f → Restriction.Aff (rawInputs 6) (Restriction.pull e f) := by
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      match j with
      | 0 => exact .base _ ⟨2, rfl⟩
      | 1 => exact .base _ ⟨3, rfl⟩
      | 2 => exact .base _ ⟨1, rfl⟩
      | 3 => exact .add (.add (.base _ ⟨0, rfl⟩) (.base _ ⟨3, rfl⟩)) (.konst cw)
      | 4 => exact .base _ ⟨4, rfl⟩
      | 5 => exact .base _ ⟨5, rfl⟩
      | _ + 6 => omega
    have hp := programPull pr e haff
    apply decode hp
    rintro _ ⟨t, ht, rfl⟩
    exact .base _ ⟨Restriction.pull (restrictVecEmb 7 17 cw) t, ⟨t, ht, rfl⟩, funext fun z => by simp [Restriction.pull, hcomp z]⟩
  -- Apply drop_oracle_output on h := pull emb17 (s7F 1) = c * (a' ^ d' ^ cw)
  let h : Signal (Vec 6) := Restriction.pull emb17 (s7F 1)
  have hmem : image emb17 (outFam s7F [1, 2, 4, 8]) h :=
    ⟨comb4 s7F 2, ⟨2, .tail _ (.head _), rfl⟩, funext fun z => by simp [h, Restriction.pull, comb4, b0, b1, b2, b3]⟩
  have hnotAff : ¬ Restriction.Aff (rawInputs 6) h := by
    intro haff
    have hbad := aff_polar_zero haff (basisVec 6 2) (basisVec 6 0)
    simp only [h, Restriction.pull, emb17, s7F, xorVec, zeroVec, basisVec, Fin.isValue] at hbad
    cases cw <;> simp at hbad
  obtain ⟨r', hrr, pr'⟩ := drop_oracle_output h hmem hnotAff hp1
  have hfin6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := rfl
  have hdot4 : ∀ z : Vec 6, dotVec 6 4 z = z 2 := fun z => by
    unfold dotVec; rw [hfin6]
    change xor (false && z 0) (xor (false && z 1) (xor (true && z 2) (xor (false && z 3) (xor (false && z 4) (xor (false && z 5) false))))) = z 2
    simp
  have hdot9 : ∀ z : Vec 6, dotVec 6 9 z = xor (z 0) (z 3) := fun z => by
    unfold dotVec; rw [hfin6]
    change xor (true && z 0) (xor (false && z 1) (xor (false && z 2) (xor (true && z 3) (xor (false && z 4) (xor (false && z 5) false))))) = xor (z 0) (z 3)
    simp
  have pOr : Restriction.Program r' (oracleInputs 6 [4, 9]) (outFam ayF [1, 2]) := by
    have p1 := program_image_id (programPull pr' id (C := oracleInputs 6 [4, 9]) (by
      rintro f (hf | rfl)
      · exact .base f (Or.inl hf)
      · refine .base h (Or.inr fun x d hd => ?_)
        have hd4 := hd 4 (.head _); have hd9 := hd 9 (.tail _ (.head _))
        rw [hdot4] at hd4; rw [hdot9] at hd9
        change (xor (x 2) (d 2) && xor (xor (xor (x 0) (d 0)) (xor (x 3) (d 3))) cw) = (x 2 && xor (xor (x 0) (x 3)) cw)
        have hx03 : xor (xor (x 0) (d 0)) (xor (x 3) (d 3)) = xor (x 0) (x 3) := by
          revert hd9; cases x 0 <;> cases d 0 <;> cases x 3 <;> cases d 3 <;> decide
        rw [hd4, Bool.xor_false, hx03]))
    apply decode p1
    rintro _ ⟨g, hg, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine .base _ ⟨comb4 s7F 4, ⟨4, .tail _ (.tail _ (.head _)), rfl⟩, funext fun z => ?_⟩
      simp [Restriction.pull, comb4, ayF, s7F, emb17, b0, b1, b2, b3, Fin.isValue]
      cases z 0 <;> cases z 3 <;> rfl
    · refine .base _ ⟨comb4 s7F 8, ⟨8, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩, funext fun z => ?_⟩
      simp [Restriction.pull, comb4, ayF, s7F, emb17, b0, b1, b2, b3, Fin.isValue]; rfl
  have hlb := o05_single_col_lower pOr
  omega

private theorem s7_rep18_lower (cw : Bool) {r : Nat}
    (pr : Restriction.Program r (rawInputs 6) (image (restrictVecEmb 7 18 cw) (outFam s7F [1, 2, 4, 8]))) :
    5 ≤ r := by
  -- emb18 (a', b', c, d', y0, y1) = (a'^d', c, d', b', c^cw, y0, y1)
  let emb18 : Vec 6 → Vec 7 := fun z i =>
    match i.val with
    | 0 => xor (z 0) (z 3)
    | 1 => z 2
    | 2 => z 3
    | 3 => z 1
    | 4 => xor (z 2) cw
    | 5 => z 4
    | _ => z 5
  have hdot18 : ∀ z : Vec 6, dotVec 7 18 (emb18 z) = cw := fun z => by
    have hfin : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
    unfold dotVec; rw [hfin]
    change xor (false && xor (z 0) (z 3)) (xor (true && z 2) (xor (false && z 3)
      (xor (false && z 1) (xor (true && xor (z 2) cw) (xor (false && z 4) (xor (false && z 5) false)))))) = cw
    cases z 2 <;> cases cw <;> rfl
  have hp1 : Restriction.Program r (rawInputs 6) (image emb18 (outFam s7F [1, 2, 4, 8])) := by
    let e : Vec 6 → Vec 6 := fun z => dropCoord 7 (ctz11 18) (emb18 z)
    have hcomp : ∀ z, restrictVecEmb 7 18 cw (e z) = emb18 z := fun z =>
      restrictVecEmb_dropCoord_aux 7 18 (by omega) (by omega) (by decide) cw (emb18 z) (hdot18 z)
    have haff : ∀ f, rawInputs 6 f → Restriction.Aff (rawInputs 6) (Restriction.pull e f) := by
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      match j with
      | 0 => exact .add (.base _ ⟨0, rfl⟩) (.base _ ⟨3, rfl⟩)
      | 1 => exact .base _ ⟨3, rfl⟩
      | 2 => exact .base _ ⟨1, rfl⟩
      | 3 => exact .add (.base _ ⟨2, rfl⟩) (.konst cw)
      | 4 => exact .base _ ⟨4, rfl⟩
      | 5 => exact .base _ ⟨5, rfl⟩
      | _ + 6 => omega
    have hp := programPull pr e haff
    apply decode hp
    rintro _ ⟨t, ht, rfl⟩
    exact .base _ ⟨Restriction.pull (restrictVecEmb 7 18 cw) t, ⟨t, ht, rfl⟩, funext fun z => by simp [Restriction.pull, hcomp z]⟩
  let h : Signal (Vec 6) := Restriction.pull emb18 (s7F 0)
  have hmem : image emb18 (outFam s7F [1, 2, 4, 8]) h :=
    ⟨comb4 s7F 1, ⟨1, .head _, rfl⟩, funext fun z => by simp [h, Restriction.pull, comb4, b0, b1, b2, b3]⟩
  have hnotAff : ¬ Restriction.Aff (rawInputs 6) h := by
    intro haff
    have hbad := aff_polar_zero haff (basisVec 6 0) (basisVec 6 2)
    simp only [h, Restriction.pull, emb18, s7F, xorVec, zeroVec, basisVec, Fin.isValue] at hbad
    cases cw <;> simp at hbad
  obtain ⟨r', hrr, pr'⟩ := drop_oracle_output h hmem hnotAff hp1
  have hfin6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := rfl
  have hdot4 : ∀ z : Vec 6, dotVec 6 4 z = z 2 := fun z => by
    unfold dotVec; rw [hfin6]
    change xor (false && z 0) (xor (false && z 1) (xor (true && z 2) (xor (false && z 3) (xor (false && z 4) (xor (false && z 5) false))))) = z 2
    simp
  have hdot9 : ∀ z : Vec 6, dotVec 6 9 z = xor (z 0) (z 3) := fun z => by
    unfold dotVec; rw [hfin6]
    change xor (true && z 0) (xor (false && z 1) (xor (false && z 2) (xor (true && z 3) (xor (false && z 4) (xor (false && z 5) false))))) = xor (z 0) (z 3)
    simp
  have pOr : Restriction.Program r' (oracleInputs 6 [4, 9]) (outFam ayF [1, 2]) := by
    have p1 := program_image_id (programPull pr' id (C := oracleInputs 6 [4, 9]) (by
      rintro f (hf | rfl)
      · exact .base f (Or.inl hf)
      · refine .base h (Or.inr fun x d hd => ?_)
        have hd4 := hd 4 (.head _); have hd9 := hd 9 (.tail _ (.head _))
        rw [hdot4] at hd4; rw [hdot9] at hd9
        change (xor (xor (x 0) (d 0)) (xor (x 3) (d 3)) && xor (xor (x 2) (d 2)) cw) = (xor (x 0) (x 3) && xor (x 2) cw)
        have hx03 : xor (xor (x 0) (d 0)) (xor (x 3) (d 3)) = xor (x 0) (x 3) := by
          revert hd9; cases x 0 <;> cases d 0 <;> cases x 3 <;> cases d 3 <;> decide
        rw [hd4, Bool.xor_false, hx03]))
    apply decode p1
    rintro _ ⟨g, hg, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine .base _ ⟨comb4 s7F 4, ⟨4, .tail _ (.tail _ (.head _)), rfl⟩, funext fun z => ?_⟩
      simp [Restriction.pull, comb4, ayF, s7F, emb18, b0, b1, b2, b3, Fin.isValue]
      cases z 0 <;> cases z 3 <;> rfl
    · refine .base _ ⟨comb4 s7F 8, ⟨8, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩, funext fun z => ?_⟩
      simp [Restriction.pull, comb4, ayF, s7F, emb18, b0, b1, b2, b3, Fin.isValue]; rfl
  have hlb := o05_single_col_lower pOr
  omega

private theorem s7_rep37_lower (cw : Bool) {r : Nat}
    (pr : Restriction.Program r (rawInputs 6) (image (restrictVecEmb 7 37 cw) (outFam s7F [1, 2, 4, 8]))) :
    5 ≤ r := by
  -- emb37 ((a, c, x0, y0, y1), (bp, ())) = (a^cw, c, a^y0, bp, x0, y0, y1)
  let emb37 : Vec 5 × Bits 1 → Vec 7 := fun ⟨z, (bp, _)⟩ i =>
    match i.val with
    | 0 => xor (z 0) cw
    | 1 => z 1
    | 2 => xor (z 0) (z 3)
    | 3 => bp
    | 4 => z 2
    | 5 => z 3
    | _ => z 4
  have hdot37 : ∀ q : Vec 5 × Bits 1, dotVec 7 37 (emb37 q) = cw := fun ⟨z, (_, _)⟩ => by
    have hfin : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
    unfold dotVec; rw [hfin]
    change xor (true && xor (z 0) cw) (xor (false && z 1) (xor (true && xor (z 0) (z 3))
      (xor (false && _) (xor (false && z 2) (xor (true && z 3) (xor (false && z 4) false)))))) = cw
    cases z 0 <;> cases z 3 <;> cases cw <;> rfl
  let e : Vec 5 × Bits 1 → Vec 6 := fun q => dropCoord 7 (ctz11 37) (emb37 q)
  have hcomp : ∀ q, restrictVecEmb 7 37 cw (e q) = emb37 q := fun q =>
    restrictVecEmb_dropCoord_aux 7 37 (by omega) (by omega) (by decide) cw (emb37 q) (hdot37 q)
  have hp1 : Restriction.Program r (Mixed 1 (rawInputs 5)) (image emb37 (outFam s7F [1, 2, 4, 8])) := by
    have hp := programPull pr e (C := Mixed 1 (rawInputs 5)) (by
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      match j with
      | 0 => exact .base _ ⟨fun z => z 1, (false, ()), .signal ⟨1, rfl⟩, funext fun ⟨z, (_, _)⟩ => by change z 1 = xor (z 1) (xor (false && _) false); simp⟩
      | 1 => exact .base _ ⟨fun z => xor (z 0) (z 3), (false, ()), .add (.signal ⟨0, rfl⟩) (.signal ⟨3, rfl⟩), funext fun ⟨z, (_, _)⟩ => by change xor (z 0) (z 3) = xor (xor (z 0) (z 3)) (xor (false && _) false); simp⟩
      | 2 => exact .base _ ⟨fun _ => false, (true, ()), .const false, funext fun ⟨_, (bp, _)⟩ => by change bp = xor false (xor (true && bp) false); simp⟩
      | 3 => exact .base _ ⟨fun z => z 2, (false, ()), .signal ⟨2, rfl⟩, funext fun ⟨z, (_, _)⟩ => by change z 2 = xor (z 2) (xor (false && _) false); simp⟩
      | 4 => exact .base _ ⟨fun z => z 3, (false, ()), .signal ⟨3, rfl⟩, funext fun ⟨z, (_, _)⟩ => by change z 3 = xor (z 3) (xor (false && _) false); simp⟩
      | 5 => exact .base _ ⟨fun z => z 4, (false, ()), .signal ⟨4, rfl⟩, funext fun ⟨z, (_, _)⟩ => by change z 4 = xor (z 4) (xor (false && _) false); simp⟩
      | _ + 6 => omega)
    apply decode hp
    rintro _ ⟨t, ht, rfl⟩
    exact .base _ ⟨Restriction.pull (restrictVecEmb 7 37 cw) t, ⟨t, ht, rfl⟩, funext fun q => by simp [Restriction.pull, hcomp q]⟩
  let fTarg : Vec 5 → Bool := fun z => xor (z 3) cw && z 3
  let outs : List (Vec 5 × Bits 1 → Bool) :=
    [(fun q => target 1 fTarg (fun z => (z 4, ())) q.1 q.2),
     (fun q => leaf1F 0 q.1),
     (fun q => leaf1F 1 q.1),
     (fun q => leaf1F 2 q.1)]
  have hp2 : Restriction.Program r (Mixed 1 (rawInputs 5)) (fun f => f ∈ outs) := by
    apply decodeWithInputs hp1
    intro f hf; simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine .base _ (Or.inr ⟨comb4 s7F 4, ⟨4, .tail _ (.tail _ (.head _)), rfl⟩, funext fun ⟨z, (bp, ())⟩ => ?_⟩)
      simp [Restriction.pull, comb4, s7F, emb37, target, fTarg, dot, b0, b1, b2, b3]
      cases z 0 <;> cases z 3 <;> cases z 4 <;> cases cw <;> cases bp <;> rfl
    · have heq : (fun q : Vec 5 × Bits 1 => leaf1F 0 q.1) =
          plus (fun q => if cw then q.1 2 else false) (Restriction.pull emb37 (comb4 s7F 1)) := by
        funext ⟨z, (_, ())⟩
        simp [plus, Restriction.pull, comb4, s7F, leaf1F, emb37, b0, b1, b2, b3]
        cases z 0 <;> cases z 2 <;> cases cw <;> rfl
      rw [heq]
      refine .add ?_ (.base _ (Or.inr ⟨comb4 s7F 1, ⟨1, .head _, rfl⟩, rfl⟩))
      cases cw
      · exact .konst false
      · exact .base _ (Or.inl ⟨fun z => z 2, (false, ()), .signal ⟨2, rfl⟩, funext fun ⟨z, (_, _)⟩ => by change z 2 = xor (z 2) (xor (false && _) false); simp⟩)
    · refine .base _ (Or.inr ⟨comb4 s7F 2, ⟨2, .tail _ (.head _), rfl⟩, funext fun ⟨z, (_, ())⟩ => ?_⟩)
      simp [Restriction.pull, comb4, s7F, leaf1F, emb37, b0, b1, b2, b3]; rfl
    · refine .base _ (Or.inr ⟨comb4 s7F 8, ⟨8, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩, funext fun ⟨z, (_, ())⟩ => ?_⟩)
      simp [Restriction.pull, comb4, s7F, leaf1F, emb37, b0, b1, b2, b3]; rfl
  have hsurj : ∀ t : Bits 1, ∃ z : Vec 5, (z 4, ()) = t := fun ⟨y1, ()⟩ =>
    ⟨fun i => if i.val == 4 then y1 else false, rfl⟩
  obtain ⟨r', _, hrr, pr'⟩ := eliminate_section r 1 (rawInputs 5) fTarg (fun z => (z 4, ()))
    hsurj outs (.head _) (program_to_pv hp2)
  have pLeaf : Restriction.Program r' (rawInputs 5) (outFam leaf1F [1, 2, 4]) := by
    apply decode (pv_to_program pr')
    rintro _ ⟨g, hg, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · have e : comb4 leaf1F 1 = leaf1F 0 := funext fun z => by simp [comb4, b0, b1, b2, b3]
      rw [e]; exact .base _ (List.mem_map.mpr ⟨fun q => leaf1F 0 q.1, .tail _ (.head _), rfl⟩)
    · have e : comb4 leaf1F 2 = leaf1F 1 := funext fun z => by simp [comb4, b0, b1, b2, b3]
      rw [e]; exact .base _ (List.mem_map.mpr ⟨fun q => leaf1F 1 q.1, .tail _ (.tail _ (.head _)), rfl⟩)
    · have e : comb4 leaf1F 4 = leaf1F 2 := funext fun z => by simp [comb4, b0, b1, b2, b3]
      rw [e]; exact .base _ (List.mem_map.mpr ⟨fun q => leaf1F 2 q.1, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩)
  have hlb := leaf1_lower leaf1F leaf1F_hasPolar4 rfl pLeaf
  omega

/-- **Auxiliary Lower Bound 3 (`s7_lower`):** `MC(S7) ≥ 6`. -/
theorem s7_lower (F : Fin 4 → Signal (Vec 7)) (hpol : HasPolar4 7 s7Pol F)
    {k : Nat} (prog : Restriction.Program k (rawInputs 7) (outFam F [1, 2, 4, 8])) : 6 ≤ k := by
  have progS : Restriction.Program k (rawInputs 7) (outFam s7F [1, 2, 4, 8]) :=
    program_replace_same_polar hpol s7F_hasPolar4 (fun f hf => .base f hf) prog
  have hid7 : ∀ x : Vec 7, matApplyVec 7 idRows7 x = x := fun x =>
    matApplyVec_idRows 7 idRows7 (by
      have hbit : ∀ i j : Fin 7, bit11 (getRow i.val idRows7) j.val = (i == j) := by decide
      intro i; funext y
      have hfin : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
      unfold dotVec; rw [hfin]; simp only [List.foldr_cons, List.foldr_nil, hbit]
      rcases i with ⟨iv, hiv⟩; match iv with | 0|1|2|3|4|5|6 => simp | _+7 => omega) x
  have hRepCovers : ∀ r : Fin 39,
      (![1, 2, 4, 16, 32, 64, 68].contains (s7Reps.getD r.val 0)) = true →
      s7Reps.getD r.val 0 = 17 ∨ s7Reps.getD r.val 0 = 18 ∨ s7Reps.getD r.val 0 = 37 ∨
        ∃ e ∈ s7RepProofList, e.1 = r.val := by
    have hfin : ∀ i : Fin 39,
        (![1, 2, 4, 16, 32, 64, 68].contains (s7Reps.getD i.val 0)) = true →
        ((s7Reps.getD i.val 0 == 17) || (s7Reps.getD i.val 0 == 18) || (s7Reps.getD i.val 0 == 37) ||
          s7RepProofList.any (fun e => e.1 == i.val)) = true := by decide
    intro r hk
    have h := hfin r hk
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with ((h | h) | h) | ⟨e, hmem, heq⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨e, hmem, heq⟩))
  have hRepBounds : ∀ i : Fin 39, 0 < s7Reps.getD i.val 0 ∧ s7Reps.getD i.val 0 < 128 := by decide
  have hKilledW : ∀ (w : Nat) (cw : Bool) {r : Nat},
      0 < w → w < 128 → s7IsKilledW w = true →
      Restriction.Program r (rawInputs 6) (image (restrictVecEmb 7 w cw) (outFam s7F [1, 2, 4, 8])) →
      5 ≤ r := by
    intro w cw r hw0 hw hkill prW
    have horb := checkRangeBin_sound checkS7Orb 7 1 128 w (by decide) s7Orb_ok hw0 hw
    simp only [checkS7Orb, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at horb
    rcases horb with ⟨⟨hrid, hsid⟩, hact⟩
    let rid := (s7OrbList.getD w (0, 0)).1
    let sid := (s7OrbList.getD w (0, 0)).2
    let rep := s7Reps.getD rid 0
    obtain ⟨hMlen, hMbd, hMaff⟩ := smallSym_sound 7 4 3 8 (by omega) (by omega) s7Pol s7Pol_wf s7F s7F_hasPolar4
      (Or.inr rfl) (fun h => by cases h) idRows7 rfl
      (by intro r hr; simp [idRows7] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      hid7 getS7Gen getS7Sym
      (fun g hg => checkRangeBin_sound checkS7Gen 2 0 3 g (by decide) s7Gens_ok (Nat.zero_le g) hg)
      (fun i hi => checkRangeBin_sound checkS7Sym 3 0 8 i (by decide) s7Syms_ok (Nat.zero_le i) hi)
      sid hsid
    have ⟨hrep0, hrep_lt⟩ := hRepBounds ⟨rid, hrid⟩
    have prRep : Restriction.Program r (rawInputs 6) (image (restrictVecEmb 7 rep cw) (outFam s7F [1, 2, 4, 8])) :=
      smallSym_transport_d1 (by omega) s7F (Or.inr rfl) _ hMlen hMbd hMaff w rep cw hw0 hw hrep0 hrep_lt hact prW
    rcases hRepCovers ⟨rid, hrid⟩ hkill with h17 | h18 | h37 | ⟨e, hmem, herid⟩
    · have heq : rep = 17 := h17; rw [heq] at prRep; exact s7_rep17_lower cw prRep
    · have heq : rep = 18 := h18; rw [heq] at prRep; exact s7_rep18_lower cw prRep
    · have heq : rep = 37 := h37; rw [heq] at prRep; exact s7_rep37_lower cw prRep
    · have he := List.all_eq_true.mp allS7Rep_ok e hmem
      simp only [checkS7RepProof, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
      rcases he with ⟨⟨⟨⟨⟨_, herep⟩, he0⟩, helt⟩, hres⟩, hsub⟩
      have hrep_eq : rep = e.2.1 := by dsimp only at herid; dsimp only [rep]; rw [← herid, ← herep]
      rw [hrep_eq] at prRep
      obtain ⟨hpolQ, hwfQ⟩ := checkRestrictPol_sound 7 (by omega) s7Pol e.2.2.1 e.2.1 he0 helt s7Pol_wf hres s7F s7F_hasPolar4 cw
      have prQ : Restriction.Program r (rawInputs 6)
          (outFam (fun b => Restriction.pull (restrictVecEmb 7 e.2.1 cw) (s7F b)) [1, 2, 4, 8]) := by
        apply decode prRep
        rintro _ ⟨g, hg, rfl⟩
        exact .base _ ⟨comb4 s7F g, ⟨g, hg, rfl⟩, funext fun y => by simp [Restriction.pull, comb4]⟩
      exact checkPureProof_sound 3 6 4 5 e.2.2.1 [] e.2.2.2 _ (by omega) (by omega) (by omega)
        (Or.inr rfl) (fun h => by cases h) hpolQ hwfQ hsub (fun _ _ _ _ _ h => by cases h) prQ
  have hPl := s7BasePlanes_ok
  simp only [checkS7BasePlanes, Bool.and_eq_true, List.all_eq_true] at hPl
  rcases hPl with ⟨hCov, hpAll⟩
  have hCase : ∀ (a b : Nat) (ca cb : Bool) {r : Nat},
      0 < a → a < b → b < xor11 a b → xor11 a b < 128 →
      Restriction.Program r (oracleInputs 7 [a, b]) (outFam s7F [1, 2, 4, 8]) →
      Restriction.Program r (rawInputs 6) (image (restrictVecEmb 7 a ca) (outFam s7F [1, 2, 4, 8])) →
      Restriction.Program r (rawInputs 6) (image (restrictVecEmb 7 b cb) (outFam s7F [1, 2, 4, 8])) →
      Restriction.Program r (rawInputs 6) (image (restrictVecEmb 7 (xor11 a b) (xor ca (xor cb true))) (outFam s7F [1, 2, 4, 8])) →
      5 ≤ r := by
    intro a b ca cb r ha0 hab hbab hltab pOr pA pB pAB
    by_cases hka : s7IsKilledW a = true
    · exact hKilledW a ca ha0 (by omega) hka pA
    · by_cases hkb : s7IsKilledW b = true
      · exact hKilledW b cb (by omega) (by omega) hkb pB
      · by_cases hkab : s7IsKilledW (xor11 a b) = true
        · exact hKilledW (xor11 a b) (xor ca (xor cb true)) (by omega) hltab hkab pAB
        · have hkaf : s7IsKilledW a = false := by cases h : s7IsKilledW a with | false => rfl | true => exact absurd h hka
          have hkbf : s7IsKilledW b = false := by cases h : s7IsKilledW b with | false => rfl | true => exact absurd h hkb
          have hkabf : s7IsKilledW (xor11 a b) = false := by cases h : s7IsKilledW (xor11 a b) with | false => rfl | true => exact absurd h hkab
          have hrow := checkRangeBin_sound (checkPurePlaneRow 128 7 s7IsKilledW s7BasePlanes [])
            7 1 128 a (by decide) hCov ha0 (by omega)
          simp only [checkPurePlaneRow, hkaf, Bool.false_eq_true, ↓reduceIte] at hrow
          have hcell := checkRangeBin_sound _ 7 (a + 1) 128 b (by change 128 - (a + 1) ≤ 128; omega) hrow (by omega) (by omega)
          simp only [show decide (b < xor11 a b) = true from decide_eq_true hbab,
            hkbf, hkabf, Bool.not_false, Bool.and_self, ↓reduceIte, List.any_nil, Bool.false_or] at hcell
          simp only [hasPureP, List.any_eq_true] at hcell
          obtain ⟨pl, hmem, hmatch⟩ := hcell
          have hpl := hpAll pl hmem
          cases pl with
          | dp u v cert =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hmatch; rcases hmatch with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hpl
            rcases hpl with ⟨⟨⟨⟨⟨⟨_, hu⟩, _⟩, hv⟩, _⟩, hbnd⟩, hcert⟩
            have hlb := checkCert4O_sound 7 (by omega) s7Pol [u, v]
              (fun wf hwf' => by simp at hwf'; rcases hwf' with rfl | rfl <;> assumption)
              s7F s7F_hasPolar4 s7Pol_wf 4 [1, 2, 4, 8] cert hcert pOr
            rw [hbnd] at hlb; exact hlb
          | pr u v d w cm prQ cert =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hmatch; rcases hmatch with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hpl
            rcases hpl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hu⟩, _⟩, hv⟩, _⟩, hw0⟩, hw⟩, hin⟩, _⟩, _⟩, hcm0⟩, hcm⟩, hpr⟩, hres⟩, hbnd⟩, hcert⟩
            have hlb := checkPeelRestrict_elim (by omega) s7Pol prQ s7F s7F_hasPolar4 s7Pol_wf
              (Or.inr rfl) (fun h => by cases h) u v d w cm cert hu hv hw0 hw hin hcm0 hcm hpr hres hbnd hcert pOr
            omega
          | col _ _ _ _ _ => cases hpl
  clear prog hpol F
  induction k with
  | zero =>
    have h0res : ∀ w cw, Restriction.Program 0 (rawInputs 6) (image (restrictVecEmb 7 w cw) (outFam s7F [1, 2, 4, 8])) :=
      fun w cw => programPull progS (restrictVecEmb 7 w cw) (by rintro _ ⟨i, rfl⟩; exact restrictVecEmb_aff 7 w cw i)
    have h0or : Restriction.Program 0 (oracleInputs 7 [1, 2]) (outFam s7F [1, 2, 4, 8]) :=
      program_image_id (programPull progS id (fun f hf => .base f (Or.inl hf)))
    have := hCase 1 2 false false (by omega) (by omega) (by decide) (by decide) h0or (h0res 1 false) (h0res 2 false) (h0res 3 true)
    omega
  | succ k' ihk =>
    rcases peel_first_gate_norm 7 (by omega) progS with hsmall |
      ⟨a, b, ca, cb, ha0, hab, hbab, hltab, _, pOr, pA, pB, pAB⟩
    · exact Nat.le_trans (ihk hsmall) (Nat.le_succ k')
    · have := hCase a b ca cb ha0 hab hbab hltab pOr pA pB pAB; omega

/-! ### 8. Auxiliary Lower Bound 4 (`s8_lower`: `MC(S8) ≥ 6`) -/

/-- Canonical 8-var target `s8F` on `(0:x0, 1:x1, 2:c, 3:d, 4:a', 5:b', 6:y0, 7:y1)`:
    `(c x0 ⊕ d x1, a' y0 ⊕ b' y1, c y0 ⊕ (d ⊕ a' ⊕ x0) y1, 0)`. -/
def s8F : Fin 4 → Signal (Vec 8)
  | ⟨0, _⟩ => fun z => xor (z 2 && z 0) (z 3 && z 1)
  | ⟨1, _⟩ => fun z => xor (z 4 && z 6) (z 5 && z 7)
  | ⟨2, _⟩ => fun z => xor (z 2 && z 6) (xor (xor (z 3) (z 4)) (z 0) && z 7)
  | ⟨3, _⟩ => fun _ => false

theorem s8F_hasPolar4 : HasPolar4 8 s8Pol s8F := by
  intro b x y
  rcases b with ⟨bv, hbv⟩
  have hfin : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  have hd : ∀ (r : Nat) (z : Vec 8), dotVec 8 r z =
      xor (b0 r && z 0) (xor (b1 r && z 1) (xor (b2 r && z 2) (xor (b3 r && z 3)
        (xor (b4 r && z 4) (xor (b5 r && z 5) (xor (b6 r && z 6) (b7 r && z 7))))))) := fun r z => by
    unfold dotVec; rw [hfin]; simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]; rfl
  have h2 : ∀ a1 b1 a2 b2 c1 d1 c2 d2 : Bool,
      xor (xor (xor (xor a1 a2 && xor b1 b2) (xor c1 c2 && xor d1 d2)) (xor (a1 && b1) (c1 && d1)))
          (xor (a2 && b2) (c2 && d2)) =
      xor (xor (a1 && b2) (b1 && a2)) (xor (c1 && d2) (d1 && c2)) := by decide
  match bv with
  | 0 =>
    change xor (xor (s8F 0 (xorVec x y)) (s8F 0 x)) (xor (s8F 0 y) (s8F 0 (zeroVec 8))) = polEval 8 s8Pol 1 x y
    simp only [s8F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, s8Pol, b0, b1, b2, b3, b4, b5, b6, b7,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    rw [h2 (x 2) (x 0) (y 2) (y 0) (x 3) (x 1) (y 3) (y 1)]
    have h4 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor (xor q s) p) r := by decide
    exact h4 _ _ _ _
  | 1 =>
    change xor (xor (s8F 1 (xorVec x y)) (s8F 1 x)) (xor (s8F 1 y) (s8F 1 (zeroVec 8))) = polEval 8 s8Pol 2 x y
    simp only [s8F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, s8Pol, b0, b1, b2, b3, b4, b5, b6, b7,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    rw [h2 (x 4) (x 6) (y 4) (y 6) (x 5) (x 7) (y 5) (y 7)]
    have h4 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor (xor p r) q) s := by decide
    exact h4 _ _ _ _
  | 2 =>
    change xor (xor (s8F 2 (xorVec x y)) (s8F 2 x)) (xor (s8F 2 y) (s8F 2 (zeroVec 8))) = polEval 8 s8Pol 4 x y
    simp only [s8F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, s8Pol, b0, b1, b2, b3, b4, b5, b6, b7,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    have hx3 : xor (xor (xor (x 3) (y 3)) (xor (x 4) (y 4))) (xor (x 0) (y 0)) =
        xor (xor (xor (x 3) (x 4)) (x 0)) (xor (xor (y 3) (y 4)) (y 0)) := by
      have h : ∀ a1 a2 b1 b2 c1 c2 : Bool,
          xor (xor (xor a1 a2) (xor b1 b2)) (xor c1 c2) =
          xor (xor (xor a1 b1) c1) (xor (xor a2 b2) c2) := by decide
      exact h (x 3) (y 3) (x 4) (y 4) (x 0) (y 0)
    rw [hx3, h2 (x 2) (x 6) (y 2) (y 6) (xor (xor (x 3) (x 4)) (x 0)) (x 7) (xor (xor (y 3) (y 4)) (y 0)) (y 7)]
    have hmain : ∀ x0 x2 x3 x4 x6 x7 y0 y2 y3 y4 y6 y7 : Bool,
        xor (xor (x2 && y6) (x6 && y2)) (xor (xor (xor x3 x4) x0 && y7) (x7 && xor (xor y3 y4) y0)) =
        xor (xor (xor (xor (xor (x0 && y7) (x2 && y6)) (x3 && y7)) (x4 && y7))
                 (x6 && y2)) (x7 && xor y0 (xor y3 y4)) := by
      have h1 : ∀ a b u : Bool, (xor a b && u) = xor (a && u) (b && u) := by decide
      have h3 : ∀ a b c : Bool, xor (xor a b) c = xor c (xor a b) := by decide
      have h6 : ∀ p1 p2 p3 p4 p5 p6 : Bool,
          xor (xor p2 p5) (xor (xor (xor p3 p4) p1) p6) =
          xor (xor (xor (xor (xor p1 p2) p3) p4) p5) p6 := by decide
      intro x0 x2 x3 x4 x6 x7 y0 y2 y3 y4 y6 y7
      rw [h1 (xor x3 x4) x0 y7, h1 x3 x4 y7, h3 y3 y4 y0]
      exact h6 _ _ _ _ _ _
    exact hmain (x 0) (x 2) (x 3) (x 4) (x 6) (x 7) (y 0) (y 2) (y 3) (y 4) (y 6) (y 7)
  | 3 =>
    change xor (xor (s8F 3 (xorVec x y)) (s8F 3 x)) (xor (s8F 3 y) (s8F 3 (zeroVec 8))) = polEval 8 s8Pol 8 x y
    simp only [s8F, Bool.false_and, Bool.xor_false, polEval, s8Pol, b0, b1, b2, b3, b4, b5, b6, b7,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
  | _ + 4 => omega

private theorem s8_plane49_lower {r : Nat}
    (pOr : Restriction.Program r (oracleInputs 8 [4, 9]) (outFam s8F [1, 2, 4])) : 5 ≤ r := by
  -- emb49 ((a', b', c, d', y0, y1), (x1, ())) = (false, x1, c, a'^d', a', b', y0, y1)
  let emb49 : Vec 6 × Bits 1 → Vec 8 := fun ⟨z, (x1, _)⟩ i =>
    match i.val with
    | 0 => false | 1 => x1 | 2 => z 2 | 3 => xor (z 0) (z 3)
    | 4 => z 0 | 5 => z 1 | 6 => z 4 | _ => z 5
  have hfin6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := rfl
  have hfin8 : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  have hdot6_4 : ∀ z : Vec 6, dotVec 6 4 z = z 2 := fun z => by
    unfold dotVec; rw [hfin6]
    change xor (false && z 0) (xor (false && z 1) (xor (true && z 2) (xor (false && z 3) (xor (false && z 4) (xor (false && z 5) false))))) = z 2
    simp
  have hdot6_9 : ∀ z : Vec 6, dotVec 6 9 z = xor (z 0) (z 3) := fun z => by
    unfold dotVec; rw [hfin6]
    change xor (true && z 0) (xor (false && z 1) (xor (false && z 2) (xor (true && z 3) (xor (false && z 4) (xor (false && z 5) false))))) = xor (z 0) (z 3)
    simp
  have hdot8_4 : ∀ x : Vec 8, dotVec 8 4 x = x 2 := fun x => by
    unfold dotVec; rw [hfin8]
    change xor (false && x 0) (xor (false && x 1) (xor (true && x 2) (xor (false && x 3) (xor (false && x 4) (xor (false && x 5) (xor (false && x 6) (xor (false && x 7) false))))))) = x 2
    simp
  have hdot8_9 : ∀ x : Vec 8, dotVec 8 9 x = xor (x 0) (x 3) := fun x => by
    unfold dotVec; rw [hfin8]
    change xor (true && x 0) (xor (false && x 1) (xor (false && x 2) (xor (true && x 3) (xor (false && x 4) (xor (false && x 5) (xor (false && x 6) (xor (false && x 7) false))))))) = xor (x 0) (x 3)
    simp
  have hp1 : Restriction.Program r (Mixed 1 (oracleInputs 6 [4, 9])) (image emb49 (outFam s8F [1, 2, 4])) :=
    programPull pOr emb49 (C := Mixed 1 (oracleInputs 6 [4, 9])) (by
      rintro f (⟨⟨i, hi⟩, rfl⟩ | hinv)
      · match i with
        | 0 => exact .konst false
        | 1 => exact .base _ ⟨fun _ => false, (true, ()), .const false, funext fun ⟨_, (x1, _)⟩ => by change x1 = xor false (xor (true && x1) false); simp⟩
        | 2 => exact .base _ ⟨fun z => z 2, (false, ()), .signal (Or.inl ⟨2, rfl⟩), funext fun ⟨z, (_, _)⟩ => by change z 2 = xor (z 2) (xor (false && _) false); simp⟩
        | 3 => exact .base _ ⟨fun z => xor (z 0) (z 3), (false, ()), .add (.signal (Or.inl ⟨0, rfl⟩)) (.signal (Or.inl ⟨3, rfl⟩)), funext fun ⟨z, (_, _)⟩ => by change xor (z 0) (z 3) = xor (xor (z 0) (z 3)) (xor (false && _) false); simp⟩
        | 4 => exact .base _ ⟨fun z => z 0, (false, ()), .signal (Or.inl ⟨0, rfl⟩), funext fun ⟨z, (_, _)⟩ => by change z 0 = xor (z 0) (xor (false && _) false); simp⟩
        | 5 => exact .base _ ⟨fun z => z 1, (false, ()), .signal (Or.inl ⟨1, rfl⟩), funext fun ⟨z, (_, _)⟩ => by change z 1 = xor (z 1) (xor (false && _) false); simp⟩
        | 6 => exact .base _ ⟨fun z => z 4, (false, ()), .signal (Or.inl ⟨4, rfl⟩), funext fun ⟨z, (_, _)⟩ => by change z 4 = xor (z 4) (xor (false && _) false); simp⟩
        | 7 => exact .base _ ⟨fun z => z 5, (false, ()), .signal (Or.inl ⟨5, rfl⟩), funext fun ⟨z, (_, _)⟩ => by change z 5 = xor (z 5) (xor (false && _) false); simp⟩
        | _ + 8 => omega
      · let f6 : Signal (Vec 6) := fun z => f (emb49 (z, (false, ())))
        have hf6_or : oracleInputs 6 [4, 9] f6 := Or.inr fun z d hd => by
          have hd4 := hd 4 (.head _); have hd9 := hd 9 (.tail _ (.head _))
          rw [hdot6_4] at hd4; rw [hdot6_9] at hd9
          let d8 : Vec 8 := fun i => xor (emb49 (xorVec z d, (false, ())) i) (emb49 (z, (false, ())) i)
          have heq8 : emb49 (xorVec z d, (false, ())) = xorVec (emb49 (z, (false, ()))) d8 := by
            funext i; simp only [d8, xorVec]; cases emb49 (xorVec z d, (false, ())) i <;> cases emb49 (z, (false, ())) i <;> rfl
          rw [show f6 (xorVec z d) = f (emb49 (xorVec z d, (false, ()))) from rfl, heq8]
          apply hinv (emb49 (z, (false, ()))) d8
          intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · rw [hdot8_4]; change xor (xor (z 2) (d 2)) (z 2) = false; rw [hd4, Bool.xor_false, Bool.xor_self]
          · rw [hdot8_9]; change xor (xor false false) (xor (xor (xor (z 0) (d 0)) (xor (z 3) (d 3))) (xor (z 0) (z 3))) = false
            have h4 : ∀ a0 b0 a3 b3 : Bool, xor b0 b3 = false → xor (xor false false) (xor (xor (xor a0 b0) (xor a3 b3)) (xor a0 a3)) = false := by decide
            exact h4 (z 0) (d 0) (z 3) (d 3) hd9
        refine .base _ ⟨f6, (false, ()), .signal hf6_or, funext fun ⟨z, (x1, _)⟩ => ?_⟩
        change f (emb49 (z, (x1, ()))) = xor (f (emb49 (z, (false, ())))) (xor (false && x1) false)
        simp only [Bool.false_and, Bool.xor_false]
        cases x1
        · rfl
        · have heq : emb49 (z, (true, ())) = xorVec (emb49 (z, (false, ()))) (basisVec 8 1) := by
            funext ⟨i, hi⟩
            match i with
            | 0 => rfl
            | 1 => rfl
            | 2 => change z 2 = xor (z 2) false; simp
            | 3 => change xor (z 0) (z 3) = xor (xor (z 0) (z 3)) false; simp
            | 4 => change z 0 = xor (z 0) false; simp
            | 5 => change z 1 = xor (z 1) false; simp
            | 6 => change z 4 = xor (z 4) false; simp
            | 7 => change z 5 = xor (z 5) false; simp
            | _ + 8 => omega
          rw [heq]
          apply hinv (emb49 (z, (false, ()))) (basisVec 8 1)
          intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> decide)
  let outs : List (Vec 6 × Bits 1 → Bool) :=
    [(fun q => target 1 (fun _ => false) (fun z => (xor (z 0) (z 3), ())) q.1 q.2),
     (fun q => ayF 0 q.1),
     (fun q => ayF 1 q.1)]
  have hp2 : Restriction.Program r (Mixed 1 (oracleInputs 6 [4, 9])) (fun f => f ∈ outs) := by
    apply decode hp1
    intro f hf; simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine .base _ ⟨comb4 s8F 1, ⟨1, .head _, rfl⟩, funext fun ⟨z, (x1, ())⟩ => ?_⟩
      simp [Restriction.pull, comb4, s8F, emb49, target, dot, b0, b1, b2, b3]; rfl
    · refine .base _ ⟨comb4 s8F 2, ⟨2, .tail _ (.head _), rfl⟩, funext fun ⟨z, (_, ())⟩ => ?_⟩
      simp [Restriction.pull, comb4, s8F, ayF, emb49, b0, b1, b2, b3]; rfl
    · refine .base _ ⟨comb4 s8F 4, ⟨4, .tail _ (.tail _ (.head _)), rfl⟩, funext fun ⟨z, (_, ())⟩ => ?_⟩
      simp [Restriction.pull, comb4, s8F, ayF, emb49, b0, b1, b2, b3]
      cases z 0 <;> cases z 3 <;> rfl
  have hsurj : ∀ t : Bits 1, ∃ z : Vec 6, (xor (z 0) (z 3), ()) = t := fun ⟨b, ()⟩ =>
    ⟨fun i => if i.val == 0 then b else false, by simp⟩
  obtain ⟨r', _, hrr, pr'⟩ := eliminate_section r 1 (oracleInputs 6 [4, 9]) (fun _ => false)
    (fun z => (xor (z 0) (z 3), ())) hsurj outs (.head _) (program_to_pv hp2)
  have pAy : Restriction.Program r' (oracleInputs 6 [4, 9]) (outFam ayF [1, 2]) := by
    apply decode (pv_to_program pr')
    rintro _ ⟨g, hg, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · have e : comb4 ayF 1 = ayF 0 := funext fun z => by simp [comb4, b0, b1, b2, b3]
      rw [e]; exact .base _ (List.mem_map.mpr ⟨fun q => ayF 0 q.1, .tail _ (.head _), rfl⟩)
    · have e : comb4 ayF 2 = ayF 1 := funext fun z => by simp [comb4, b0, b1, b2, b3]
      rw [e]; exact .base _ (List.mem_map.mpr ⟨fun q => ayF 1 q.1, .tail _ (.tail _ (.head _)), rfl⟩)
  have hlb := o05_single_col_lower pAy
  omega

private theorem s8_plane68_lower (c1 : Bool) {r : Nat}
    (p6 : Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 6 c1) (outFam s8F [1, 2, 4]))) : 5 ≤ r := by
  -- emb68 (a', b', c, d', y0, y1) = (false, c^c1, c, a'^d', a', b', y0, y1)
  let emb68 : Vec 6 → Vec 8 := fun z i =>
    match i.val with
    | 0 => false | 1 => xor (z 2) c1 | 2 => z 2 | 3 => xor (z 0) (z 3)
    | 4 => z 0 | 5 => z 1 | 6 => z 4 | _ => z 5
  have hdot6 : ∀ z : Vec 6, dotVec 8 6 (emb68 z) = c1 := fun z => by
    have hfin8 : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    unfold dotVec; rw [hfin8]
    change xor (false && false) (xor (true && xor (z 2) c1) (xor (true && z 2) (xor (false && xor (z 0) (z 3))
      (xor (false && z 0) (xor (false && z 1) (xor (false && z 4) (xor (false && z 5) false))))))) = c1
    cases z 2 <;> cases c1 <;> rfl
  let e : Vec 6 → Vec 7 := fun z => dropCoord 8 (ctz11 6) (emb68 z)
  have hcomp : ∀ z, restrictVecEmb 8 6 c1 (e z) = emb68 z := fun z =>
    restrictVecEmb_dropCoord_aux 8 6 (by omega) (by omega) (by decide) c1 (emb68 z) (hdot6 z)
  have hp1 : Restriction.Program r (rawInputs 6) (image emb68 (outFam s8F [1, 2, 4])) := by
    have hp := programPull p6 e (C := rawInputs 6) (by
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      match j with
      | 0 => exact .konst false
      | 1 => exact .base _ ⟨2, rfl⟩
      | 2 => exact .add (.base _ ⟨0, rfl⟩) (.base _ ⟨3, rfl⟩)
      | 3 => exact .base _ ⟨0, rfl⟩
      | 4 => exact .base _ ⟨1, rfl⟩
      | 5 => exact .base _ ⟨4, rfl⟩
      | 6 => exact .base _ ⟨5, rfl⟩
      | _ + 7 => omega)
    apply decode hp
    rintro _ ⟨t, ht, rfl⟩
    exact .base _ ⟨Restriction.pull (restrictVecEmb 8 6 c1) t, ⟨t, ht, rfl⟩, funext fun z => by simp [Restriction.pull, hcomp z]⟩
  let h : Signal (Vec 6) := Restriction.pull emb68 (s8F 0)
  have hmem : image emb68 (outFam s8F [1, 2, 4]) h :=
    ⟨comb4 s8F 1, ⟨1, .head _, rfl⟩, funext fun z => by simp [h, Restriction.pull, comb4, b0, b1, b2, b3]⟩
  have hnotAff : ¬ Restriction.Aff (rawInputs 6) h := by
    intro haff
    have hbad := aff_polar_zero haff (basisVec 6 0) (basisVec 6 2)
    simp only [h, Restriction.pull, emb68, s8F, xorVec, zeroVec, basisVec, Fin.isValue] at hbad
    cases c1 <;> simp at hbad
  obtain ⟨r', hrr, pr'⟩ := drop_oracle_output h hmem hnotAff hp1
  have hfin6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := rfl
  have hdot4 : ∀ z : Vec 6, dotVec 6 4 z = z 2 := fun z => by
    unfold dotVec; rw [hfin6]
    change xor (false && z 0) (xor (false && z 1) (xor (true && z 2) (xor (false && z 3) (xor (false && z 4) (xor (false && z 5) false))))) = z 2
    simp
  have hdot9 : ∀ z : Vec 6, dotVec 6 9 z = xor (z 0) (z 3) := fun z => by
    unfold dotVec; rw [hfin6]
    change xor (true && z 0) (xor (false && z 1) (xor (false && z 2) (xor (true && z 3) (xor (false && z 4) (xor (false && z 5) false))))) = xor (z 0) (z 3)
    simp
  have pOr : Restriction.Program r' (oracleInputs 6 [4, 9]) (outFam ayF [1, 2]) := by
    have p1 := program_image_id (programPull pr' id (C := oracleInputs 6 [4, 9]) (by
      rintro f (hf | rfl)
      · exact .base f (Or.inl hf)
      · refine .base h (Or.inr fun x d hd => ?_)
        have hd4 := hd 4 (.head _); have hd9 := hd 9 (.tail _ (.head _))
        rw [hdot4] at hd4; rw [hdot9] at hd9
        change xor (xor (x 2) (d 2) && false) (xor (xor (x 0) (d 0)) (xor (x 3) (d 3)) && xor (xor (x 2) (d 2)) c1) =
          xor (x 2 && false) (xor (x 0) (x 3) && xor (x 2) c1)
        have hx03 : xor (xor (x 0) (d 0)) (xor (x 3) (d 3)) = xor (x 0) (x 3) := by
          revert hd9; cases x 0 <;> cases d 0 <;> cases x 3 <;> cases d 3 <;> decide
        rw [hd4, Bool.xor_false, hx03]))
    apply decode p1
    rintro _ ⟨g, hg, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine .base _ ⟨comb4 s8F 2, ⟨2, .tail _ (.head _), rfl⟩, funext fun z => ?_⟩
      simp [Restriction.pull, comb4, ayF, s8F, emb68, b0, b1, b2, b3]; rfl
    · refine .base _ ⟨comb4 s8F 4, ⟨4, .tail _ (.tail _ (.head _)), rfl⟩, funext fun z => ?_⟩
      simp [Restriction.pull, comb4, ayF, s8F, emb68, b0, b1, b2, b3]
      cases z 0 <;> cases z 3 <;> rfl
  have hlb := o05_single_col_lower pOr
  omega

/-- Helper: 2 gates over `rawInputs 6` CANNOT compute `(d x1, a' y0 ⊕ b' y1)` (peel private `x1` + `not_prog1_rank4_4`). -/
private theorem not_prog2_dx1_ay {f0 f1 : Signal (Vec 7)}
    (hf0 : ∀ z : Vec 7, z 1 = false → f0 z = (z 2 && z 0))
    (hf1 : ∀ z : Vec 7, f1 z = xor (z 3 && z 5) (z 4 && z 6))
    (p : Restriction.Program 2 (rawInputs 7) (fun f => f = f0 ∨ f = f1)) : False := by
  -- emb ((d, a', b', y0, y1), (x1, ())) = (x1, false, d, a', b', y0, y1)
  let emb : Vec 5 × Bits 1 → Vec 7 := fun ⟨z, (x1, _)⟩ i =>
    match i.val with | 0 => x1 | 1 => false | 2 => z 0 | 3 => z 1 | 4 => z 2 | 5 => z 3 | _ => z 4
  have hp1 : Restriction.Program 2 (Mixed 1 (rawInputs 5)) (image emb (fun f => f = f0 ∨ f = f1)) :=
    programPull p emb (C := Mixed 1 (rawInputs 5)) (by
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      match j with
      | 0 => exact .base _ ⟨fun _ => false, (true, ()), .const false, funext fun ⟨_, (x1, _)⟩ => by change x1 = xor false (xor (true && x1) false); simp⟩
      | 1 => exact .konst false
      | 2 => exact .base _ ⟨fun z => z 0, (false, ()), .signal ⟨0, rfl⟩, funext fun ⟨z, (_, _)⟩ => by change z 0 = xor (z 0) (xor (false && _) false); simp⟩
      | 3 => exact .base _ ⟨fun z => z 1, (false, ()), .signal ⟨1, rfl⟩, funext fun ⟨z, (_, _)⟩ => by change z 1 = xor (z 1) (xor (false && _) false); simp⟩
      | 4 => exact .base _ ⟨fun z => z 2, (false, ()), .signal ⟨2, rfl⟩, funext fun ⟨z, (_, _)⟩ => by change z 2 = xor (z 2) (xor (false && _) false); simp⟩
      | 5 => exact .base _ ⟨fun z => z 3, (false, ()), .signal ⟨3, rfl⟩, funext fun ⟨z, (_, _)⟩ => by change z 3 = xor (z 3) (xor (false && _) false); simp⟩
      | 6 => exact .base _ ⟨fun z => z 4, (false, ()), .signal ⟨4, rfl⟩, funext fun ⟨z, (_, _)⟩ => by change z 4 = xor (z 4) (xor (false && _) false); simp⟩
      | _ + 7 => omega)
  let outs : List (Vec 5 × Bits 1 → Bool) :=
    [(fun q => target 1 (fun _ => false) (fun z => (z 0, ())) q.1 q.2),
     (fun q => xor (q.1 1 && q.1 3) (q.1 2 && q.1 4))]
  have hp2 : Restriction.Program 2 (Mixed 1 (rawInputs 5)) (fun f => f ∈ outs) := by
    apply decode hp1
    intro f hf; simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine .base _ ⟨f0, Or.inl rfl, funext fun ⟨z, (x1, ())⟩ => ?_⟩
      simp only [Restriction.pull, target, dot, Bool.xor_false, Bool.false_xor]
      exact (hf0 (emb (z, (x1, ()))) rfl).symm
    · refine .base _ ⟨f1, Or.inr rfl, funext fun ⟨z, (x1, ())⟩ => ?_⟩
      simp only [Restriction.pull]; exact (hf1 (emb (z, (x1, ())))).symm
  have hsurj : ∀ t : Bits 1, ∃ z : Vec 5, (z 0, ()) = t := fun ⟨d, ()⟩ =>
    ⟨fun i => if i.val == 0 then d else false, rfl⟩
  obtain ⟨r', _, h2r, pr'⟩ := eliminate_section 2 1 (rawInputs 5) (fun _ => false) (fun z => (z 0, ()))
    hsurj outs (.head _) (program_to_pv hp2)
  have hr1 : r' = 1 := by omega
  subst hr1
  -- Drop dummy d (coord 0 := false) and apply not_prog1_rank4_4!
  let emb4 : Vec 4 → Vec 5 := fun w i =>
    match i.val with | 0 => false | 1 => w 0 | 2 => w 1 | 3 => w 3 | _ => w 2
  have p1_5 : Restriction.Program 1 (rawInputs 5) (fun f => f = fun z => xor (z 1 && z 3) (z 2 && z 4)) := by
    apply decode (pv_to_program pr')
    rintro _ rfl
    exact .base _ (List.mem_map.mpr ⟨fun q => xor (q.1 1 && q.1 3) (q.1 2 && q.1 4), .tail _ (.head _), rfl⟩)
  have p1_4 : Restriction.Program 1 (rawInputs 4) (fun f => f = fun w => xor (w 0 && w 3) (w 1 && w 2)) := by
    have hp := programPull p1_5 emb4 (C := rawInputs 4) (by
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      match j with
      | 0 => exact .konst false | 1 => exact .base _ ⟨0, rfl⟩ | 2 => exact .base _ ⟨1, rfl⟩
      | 3 => exact .base _ ⟨3, rfl⟩ | 4 => exact .base _ ⟨2, rfl⟩ | _ + 5 => omega)
    apply decode hp
    rintro _ rfl
    exact .base _ ⟨_, rfl, funext fun w => by change xor (w 0 && w 3) (w 1 && w 2) = xor (w 0 && w 3) (w 1 && w 2); rfl⟩
  apply not_prog1_rank4_4 (fun w => xor (w 0 && w 3) (w 1 && w 2)) _ p1_4
  intro x y; simp only [xorVec, zeroVec, Bool.false_and, Bool.xor_false]
  have h : ∀ x0 y0 x1 y1 x2 y2 x3 y3 : Bool,
      xor (xor (xor (xor x0 y0 && xor x3 y3) (xor x1 y1 && xor x2 y2)) (xor (x0 && x3) (x1 && x2)))
          (xor (y0 && y3) (y1 && y2)) =
      xor (xor (x0 && y3) (x3 && y0)) (xor (x1 && y2) (x2 && y1)) := by decide
  exact h (x 0) (y 0) (x 1) (y 1) (x 2) (y 2) (x 3) (y 3)

/-- Helper: kill `S8_P1` `kind = 3` (`w = 25` or `w = 157`). -/
private theorem s8_p1_kind3_lower (w : Nat) (hw : w = 25 ∨ w = 157) (c1 c2 cw : Bool)
    (p3 : Restriction.Program 3
      (addWire (rawInputs 7)
        (Restriction.pull (restrictVecEmb 8 w cw)
          (mul (fun x => xor c1 (dotVec 8 4 x)) (fun x => xor c2 (dotVec 8 80 x)))))
      (image (restrictVecEmb 8 w cw) (outFam s8F [1, 2, 4]))) : False := by
  have hw0 : 0 < w := by rcases hw with rfl | rfl <;> omega
  have hwlt : w < 256 := by rcases hw with rfl | rfl <;> omega
  have hchk := allS8P1_ok w hw0 hwlt
  let e := getS8P1 w
  have he_res : checkRestrictPol 8 s8Pol e.q1 w = true := by
    simp only [checkS8P1Entry, Bool.and_eq_true] at hchk; exact hchk.1.2
  have hru_eq : restrictForm 8 w 4 = 2 := by rcases hw with rfl | rfl <;> rfl
  have hrv_eq : restrictForm 8 w 80 = 40 := by rcases hw with rfl | rfl <;> rfl
  let F' : Fin 4 → Signal (Vec 7) := fun b => Restriction.pull (restrictVecEmb 8 w cw) (s8F b)
  obtain ⟨hpolQ, hwfQ⟩ := checkRestrictPol_sound 8 (by omega) s8Pol e.q1 w hw0 hwlt s8Pol_wf he_res s8F s8F_hasPolar4 cw
  have hF'3 : F' 3 = fun _ => false := funext fun y => by simp [F', Restriction.pull, s8F]
  let ca := xor c1 (bit11 4 (ctz11 w) && cw)
  let cb := xor c2 (bit11 80 (ctz11 w) && cw)
  let g : Signal (Vec 7) := mul (fun y => xor ca (dotVec 7 2 y)) (fun y => xor cb (dotVec 7 40 y))
  have hg_eq : Restriction.pull (restrictVecEmb 8 w cw)
      (mul (fun x => xor c1 (dotVec 8 4 x)) (fun x => xor c2 (dotVec 8 80 x))) = g := by
    funext y
    have e1 := dotVec_pull_restrictVecEmb 8 w 4 (by omega) hw0 hwlt cw y
    have e2 := dotVec_pull_restrictVecEmb 8 w 80 (by omega) hw0 hwlt cw y
    rw [hru_eq] at e1; rw [hrv_eq] at e2
    simp only [Restriction.pull, mul, g, ca, cb] at e1 e2 ⊢
    rw [e1, e2, Bool.xor_assoc, Bool.xor_assoc]
  rw [hg_eq] at p3
  have p3' : Restriction.Program 3 (addWire (rawInputs 7) g) (outFam F' [1, 2, 4]) := by
    apply decode p3
    rintro _ ⟨m, hm, rfl⟩
    exact .base _ ⟨comb4 s8F m, ⟨m, hm, rfl⟩, funext fun y => by simp [F', Restriction.pull, comb4]⟩
  obtain ⟨u1, v1, hu1, hv1, tail2, m, hm_mem, hm_aff⟩ := three_outs_three_gates p3'
  have hm3 : b3 m = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
    rcases hm_mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hdeg2 : ∀ x y z : Vec 7, finDiff3 (comb4 F' m) x y z = false :=
    finDiff3_comb4 hpolQ m
  rcases one_gate_mod_quad_degree2 7 (by omega) 2 40 ca cb (by omega) (by decide) (by omega) (by decide) (by omega)
      u1 v1 (comb4 F' m) hu1 hv1 hdeg2 hm_aff with ⟨useG, hzero⟩ | ⟨useG, L1, L2, hL1, hL2, hpolEq, hG1_aff⟩
  · -- Zero polar impossible: every (m, useG) has at least one nonzero row!
    have hnz : ∀ w0 : Nat, (w0 = 25 ∨ w0 = 157) → ∀ m0 ∈ ([1,2,3,4,5,6,7] : List Nat), ∀ ug : Bool,
        (List.range 7).any (fun i => combRow7 (getS8P1 w0).q1 m0 ug 2 40 i != 0) = true := by
      rintro w0 (rfl | rfl) m0 hm0 ug <;> (
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm0
        rcases hm0 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases ug <;> decide)
    have h1 := hnz w hw m hm_mem useG
    simp only [List.any_eq_true, List.mem_range, bne_iff_ne] at h1
    obtain ⟨i, hi, hne⟩ := h1
    have hlt := combRow7_lt e.q1 hwfQ m useG 2 40 i
    obtain ⟨j, hj⟩ := exists_bit_true_of_pos 7 _ (by omega) (Nat.pos_of_ne_zero hne) hlt
    have hdot := dotVec_combRow7 e.q1 hwfQ F' hpolQ hF'3 m hm3 useG 2 40 ca cb ⟨i, hi⟩ (basisVec 7 j)
    dsimp only at hdot
    rw [dotVec_basisVec, hj] at hdot
    have hz := aff_polar_zero hzero (basisVec 7 ⟨i, hi⟩) (basisVec 7 j)
    rw [hz] at hdot; cases hdot
  · -- Check the 14 (m, useG) pairs!
    have hcase14 : (checkRowRankGe4 e.q1 m useG 2 40 = true) ∨
        (m = 4 ∧ checkRowEqWedge e.q1 4 useG 2 40 2 (xor11 (if w == 25 then 32 else 96) (if useG then 40 else 0)) = true) ∨
        (m = 5 ∧ useG = true ∧ checkRowEqWedge e.q1 5 true 2 40 4 3 = true) := by
      rcases hw with rfl | rfl <;> (
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
        rcases hm_mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases useG <;> decide)
    rcases hcase14 with hrk | ⟨rfl, hweq4⟩ | ⟨rfl, rfl, hweq5⟩
    · exact checkRowRankGe4_contradiction e.q1 hwfQ F' hpolQ hF'3 m hm3 useG 2 40 ca cb hrk L1 L2 hL1 hL2 hpolEq
    · -- (m = 4, any useG): G1 has polar wedge(2, fb), so setting c := false (coord 1 := false) kills BOTH g AND G1!
      let fb := xor11 (if w == 25 then 32 else 96) (if useG then 40 else 0)
      have hW4 := checkRowEqWedge_sound e.q1 hwfQ F' hpolQ hF'3 4 rfl useG 2 40 2 fb ca cb hweq4 L1 L2 hL1 hL2 hpolEq
      let embC : Vec 7 → Vec 7 := fun z i => if i.val == 1 then false else z i
      have hrawC : ∀ f, rawInputs 7 f → Restriction.Aff (rawInputs 7) (Restriction.pull embC f) := by
        rintro _ ⟨⟨i, hi⟩, rfl⟩
        match i with
        | 0 => exact .base _ ⟨0, rfl⟩ | 1 => exact .konst false | 2 => exact .base _ ⟨2, rfl⟩
        | 3 => exact .base _ ⟨3, rfl⟩ | 4 => exact .base _ ⟨4, rfl⟩ | 5 => exact .base _ ⟨5, rfl⟩
        | 6 => exact .base _ ⟨6, rfl⟩ | _ + 7 => omega
      have hdot2C : ∀ z : Vec 7, dotVec 7 2 (embC z) = false := fun z => by
        have hfin7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
        unfold dotVec; rw [hfin7]
        change xor (false && z 0) (xor (true && false) (xor (false && z 2) (xor (false && z 3)
          (xor (false && z 4) (xor (false && z 5) (xor (false && z 6) false)))))) = false
        simp
      have hgC : Restriction.Aff (rawInputs 7) (Restriction.pull embC g) := by
        have heq : Restriction.pull embC g = if ca then Restriction.pull embC (fun y => xor cb (dotVec 7 40 y)) else fun _ => false := by
          funext z; simp only [Restriction.pull, g, mul, hdot2C z, Bool.xor_false]; cases ca <;> simp [Restriction.pull]
        rw [heq]; cases ca
        · exact .konst false
        · exact affPull' (B := rawInputs 7) (.add (.konst cb) (dotVec_aff 7 40)) embC hrawC
      have hmulC : Restriction.Aff (rawInputs 7) (Restriction.pull embC (mul L1 L2)) := by
        have heq : mul L1 L2 = plus (plus (mul L1 L2) (mul (dotVec 7 2) (dotVec 7 fb))) (mul (dotVec 7 2) (dotVec 7 fb)) := by
          funext z; simp only [plus]; cases mul L1 L2 z <;> cases mul (dotVec 7 2) (dotVec 7 fb) z <;> rfl
        rw [heq]
        have h0 : Restriction.pull embC (mul (dotVec 7 2) (dotVec 7 fb)) = fun _ => false := by
          funext z; simp [Restriction.pull, mul, hdot2C z]
        have hpullAdd : Restriction.pull embC (plus (plus (mul L1 L2) (mul (dotVec 7 2) (dotVec 7 fb))) (mul (dotVec 7 2) (dotVec 7 fb))) =
            plus (Restriction.pull embC (plus (mul L1 L2) (mul (dotVec 7 2) (dotVec 7 fb)))) (Restriction.pull embC (mul (dotVec 7 2) (dotVec 7 fb))) := rfl
        rw [hpullAdd, h0]
        exact .add (affPull' (B := rawInputs 7) hW4 embC hrawC) (.konst false)
      have hC1_emb : ∀ f, addWire (addWire (rawInputs 7) g) (mul u1 v1) f →
          Restriction.Aff (rawInputs 7) (Restriction.pull embC f) := by
        rintro f ((hf | rfl) | rfl)
        · exact hrawC f hf
        · exact hgC
        · exact affPull' (B := addWire (addWire (rawInputs 7) g) (mul L1 L2)) hG1_aff embC (by
            rintro h ((hh | rfl) | rfl); exact hrawC h hh; exact hgC; exact hmulC)
      have p2C : Restriction.Program 2 (rawInputs 7)
          (fun f => f = Restriction.pull embC (F' 0) ∨ f = Restriction.pull embC (F' 1)) := by
        apply decode (programPull tail2 embC hC1_emb)
        rintro _ (rfl | rfl)
        · refine .base _ ⟨comb4 F' 1, ⟨1, .head _, rfl⟩, funext fun z => by simp [Restriction.pull, comb4, b0, b1, b2, b3]⟩
        · refine .base _ ⟨comb4 F' 2, ⟨2, .tail _ (.head _), rfl⟩, funext fun z => by simp [Restriction.pull, comb4, b0, b1, b2, b3]⟩
      have hf0_c : ∀ z : Vec 7, z 1 = false → Restriction.pull embC (F' 0) z = (z 2 && z 0) := by
        intro z _
        rcases hw with rfl | rfl <;> (simp [Restriction.pull, F', embC, s8F, restrictVecEmb, ctz11, b0]; rfl)
      have hf1_c : ∀ z : Vec 7, Restriction.pull embC (F' 1) z = xor (z 3 && z 5) (z 4 && z 6) := by
        intro z
        rcases hw with rfl | rfl <;> (simp [Restriction.pull, F', embC, s8F, restrictVecEmb, ctz11, b0]; rfl)
      exact not_prog2_dx1_ay hf0_c hf1_c p2C
    · -- (m = 5, useG = true): G1 has polar wedge(4, 3), apply two_gates_kill_all_but_mc2 with c := false, d := false!
      have hW5 := checkRowEqWedge_sound e.q1 hwfQ F' hpolQ hF'3 5 rfl true 2 40 4 3 ca cb hweq5 L1 L2 hL1 hL2 hpolEq
      -- embCD (a', b', y1, y0) = (false, false, false, a', b', y0, y1) -> F' 1 = a' y0 ^ b' y1!
      let embCD : Vec 4 → Vec 7 := fun z i =>
        match i.val with | 0 => false | 1 => false | 2 => false | 3 => z 0 | 4 => z 1 | 5 => z 3 | _ => z 2
      have hrawCD : ∀ f, rawInputs 7 f → Restriction.Aff (rawInputs 4) (Restriction.pull embCD f) := by
        rintro _ ⟨⟨i, hi⟩, rfl⟩
        match i with
        | 0 | 1 | 2 => exact .konst false
        | 3 => exact .base _ ⟨0, rfl⟩ | 4 => exact .base _ ⟨1, rfl⟩
        | 5 => exact .base _ ⟨3, rfl⟩ | 6 => exact .base _ ⟨2, rfl⟩ | _ + 7 => omega
      have hdot2CD : ∀ z : Vec 4, dotVec 7 2 (embCD z) = false := fun z => by
        have hfin7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
        unfold dotVec; rw [hfin7]
        change xor (false && false) (xor (true && false) (xor (false && false) (xor (false && z 0)
          (xor (false && z 1) (xor (false && z 3) (xor (false && z 2) false)))))) = false
        simp
      have hdot4CD : ∀ z : Vec 4, dotVec 7 4 (embCD z) = false := fun z => by
        have hfin7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
        unfold dotVec; rw [hfin7]
        change xor (false && false) (xor (false && false) (xor (true && false) (xor (false && z 0)
          (xor (false && z 1) (xor (false && z 3) (xor (false && z 2) false)))))) = false
        simp
      have hgCD : Restriction.Aff (rawInputs 4) (Restriction.pull embCD g) := by
        have heq : Restriction.pull embCD g = if ca then Restriction.pull embCD (fun y => xor cb (dotVec 7 40 y)) else fun _ => false := by
          funext z; simp only [Restriction.pull, g, mul, hdot2CD z, Bool.xor_false]; cases ca <;> simp [Restriction.pull]
        rw [heq]; cases ca
        · exact .konst false
        · exact affPull' (B := rawInputs 7) (.add (.konst cb) (dotVec_aff 7 40)) embCD hrawCD
      have hmulCD : Restriction.Aff (rawInputs 4) (Restriction.pull embCD (mul L1 L2)) := by
        have heq : mul L1 L2 = plus (plus (mul L1 L2) (mul (dotVec 7 4) (dotVec 7 3))) (mul (dotVec 7 4) (dotVec 7 3)) := by
          funext z; simp only [plus]; cases mul L1 L2 z <;> cases mul (dotVec 7 4) (dotVec 7 3) z <;> rfl
        rw [heq]
        have h0 : Restriction.pull embCD (mul (dotVec 7 4) (dotVec 7 3)) = fun _ => false := by
          funext z; simp [Restriction.pull, mul, hdot4CD z]
        have hpullAdd : Restriction.pull embCD (plus (plus (mul L1 L2) (mul (dotVec 7 4) (dotVec 7 3))) (mul (dotVec 7 4) (dotVec 7 3))) =
            plus (Restriction.pull embCD (plus (mul L1 L2) (mul (dotVec 7 4) (dotVec 7 3)))) (Restriction.pull embCD (mul (dotVec 7 4) (dotVec 7 3))) := rfl
        rw [hpullAdd, h0]
        exact .add (affPull' (B := rawInputs 7) hW5 embCD hrawCD) (.konst false)
      have hC1_emb : ∀ f, addWire (addWire (rawInputs 7) g) (mul u1 v1) f →
          Restriction.Aff (rawInputs 4) (Restriction.pull embCD f) := by
        rintro f ((hf | rfl) | rfl)
        · exact hrawCD f hf
        · exact hgCD
        · exact affPull' (B := addWire (addWire (rawInputs 7) g) (mul L1 L2)) hG1_aff embCD (by
            rintro h ((hh | rfl) | rfl); exact hrawCD h hh; exact hgCD; exact hmulCD)
      have hA_emb : Restriction.Aff (rawInputs 4) (Restriction.pull embCD (F' 2)) := by
        have hfin7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
        rcases hw with rfl | rfl
        · have heq : Restriction.pull embCD (F' 2) = fun z => cw && z 2 := by
            funext z; simp only [Restriction.pull, F', embCD, s8F, restrictVecEmb, ctz11, b0, hfin7,
              List.foldr_cons, List.foldr_nil, bit11, b1, b2, b3, b4, b5, b6, b7,
              Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq,
              Bool.xor_false]
            cases z 0 <;> cases z 2 <;> cases cw <;> rfl
          rw [heq]; cases cw
          · exact .konst false
          · have : (fun z : Vec 4 => true && z 2) = fun z => z 2 := funext fun z => by simp
            rw [this]; exact .base _ ⟨2, rfl⟩
        · have heq : Restriction.pull embCD (F' 2) = fun z => xor cw true && z 2 := by
            funext z; simp only [Restriction.pull, F', embCD, s8F, restrictVecEmb, ctz11, b0, hfin7,
              List.foldr_cons, List.foldr_nil, bit11, b1, b2, b3, b4, b5, b6, b7,
              Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq,
              Bool.xor_false]
            cases z 0 <;> cases z 2 <;> cases cw <;> rfl
          rw [heq]; cases cw
          · have : (fun z : Vec 4 => xor false true && z 2) = fun z => z 2 := funext fun z => by simp
            rw [this]; exact .base _ ⟨2, rfl⟩
          · exact .konst false
      have hA_not : ¬ Restriction.Aff (addWire (addWire (rawInputs 7) g) (mul u1 v1)) (F' 2) := by
        intro haff
        -- Pull into addWire (addWire (rawInputs 7) g) (mul (dotVec 7 4) (dotVec 7 3))
        have haff2 : Restriction.Aff (addWire (addWire (rawInputs 7) g) (mul (dotVec 7 4) (dotVec 7 3))) (F' 2) := by
          have hG1_in : Restriction.Aff (addWire (addWire (rawInputs 7) g) (mul (dotVec 7 4) (dotVec 7 3))) (mul u1 v1) :=
            affPull' (B := addWire (addWire (rawInputs 7) g) (mul L1 L2)) hG1_aff id (by
              rintro h ((hh | rfl) | rfl)
              · exact .base h (Or.inl (Or.inl hh))
              · exact .base g (Or.inl (Or.inr rfl))
              · have heq : Restriction.pull id (mul L1 L2) = plus (plus (mul L1 L2) (mul (dotVec 7 4) (dotVec 7 3))) (mul (dotVec 7 4) (dotVec 7 3)) := by
                  funext z; simp only [Restriction.pull, id, plus]; cases mul L1 L2 z <;> cases mul (dotVec 7 4) (dotVec 7 3) z <;> rfl
                rw [heq]
                exact .add (affPull' (B := rawInputs 7) hW5 id (fun f hf => .base f (Or.inl (Or.inl hf)))) (.base _ (Or.inr rfl)))
          exact affPull' (B := addWire (addWire (rawInputs 7) g) (mul u1 v1)) haff id (by
            rintro h ((hh | rfl) | rfl)
            · exact .base h (Or.inl (Or.inl hh))
            · exact .base g (Or.inl (Or.inr rfl))
            · exact hG1_in)
        obtain ⟨a2, r1, hr1, e2⟩ := lastCoeff haff2
        obtain ⟨a1, b0, hb0, e1⟩ := lastCoeff hr1
        -- Polar of F' 2 equals a1 * polar(g) ^ a2 * polar(mul (dotVec 7 4) (dotVec 7 3))!
        -- Test at (e_1, e_3) [c, a']: polar(F' 2) = 0, polar(g) = 1, polar(g2) = 0 -> a1 = false!
        -- Test at (e_2, e_0) [d, x1]: polar(F' 2) = 0, polar(g) = 0, polar(g2) = 1 -> a2 = false!
        -- Test at (e_1, e_5) [c, y0]: polar(F' 2) = 1, polar(g) = 1, polar(g2) = 0 -> contradiction!
        have hpol_test : ∀ x y : Vec 7,
            xor (xor (F' 2 (xorVec x y)) (F' 2 x)) (xor (F' 2 y) (F' 2 (zeroVec 7))) =
            xor (a1 && xor (dotVec 7 2 x && dotVec 7 40 y) (dotVec 7 40 x && dotVec 7 2 y))
                (a2 && xor (dotVec 7 4 x && dotVec 7 3 y) (dotVec 7 3 x && dotVec 7 4 y)) := by
          intro x y
          have haff_pol := aff_polar_zero hb0 x y
          have hs3 : ∀ p1 p2 p3 p4 q1 q2 q3 q4 r1 r2 r3 r4 : Bool,
              xor (xor (xor p1 (xor q1 r1)) (xor p2 (xor q2 r2))) (xor (xor p3 (xor q3 r3)) (xor p4 (xor q4 r4))) =
              xor (xor (xor (xor q1 q2) (xor q3 q4)) (xor (xor p1 p2) (xor p3 p4))) (xor (xor r1 r2) (xor r3 r4)) := by decide
          rw [congrFun e2 (xorVec x y), congrFun e2 x, congrFun e2 y, congrFun e2 (zeroVec 7),
              congrFun e1 (xorVec x y), congrFun e1 x, congrFun e1 y, congrFun e1 (zeroVec 7),
              hs3, haff_pol, Bool.xor_false]
          have hmg1 : xor (xor ((if a1 then g (xorVec x y) else false)) (if a1 then g x else false))
                          (xor (if a1 then g y else false) (if a1 then g (zeroVec 7) else false)) =
              (a1 && xor (dotVec 7 2 x && dotVec 7 40 y) (dotVec 7 40 x && dotVec 7 2 y)) := by
            cases a1
            · simp
            · simp only [↓reduceIte, Bool.true_and, g, mul, dotVec_xor_right, dotVec_zero_right]
              generalize dotVec 7 2 x = u1; generalize dotVec 7 2 y = u2
              generalize dotVec 7 40 x = v1; generalize dotVec 7 40 y = v2
              cases ca <;> cases cb <;> cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> decide
          have hmg2 : xor (xor (if a2 then mul (dotVec 7 4) (dotVec 7 3) (xorVec x y) else false)
                               (if a2 then mul (dotVec 7 4) (dotVec 7 3) x else false))
                          (xor (if a2 then mul (dotVec 7 4) (dotVec 7 3) y else false)
                               (if a2 then mul (dotVec 7 4) (dotVec 7 3) (zeroVec 7) else false)) =
              (a2 && xor (dotVec 7 4 x && dotVec 7 3 y) (dotVec 7 3 x && dotVec 7 4 y)) := by
            cases a2
            · simp
            · simp only [↓reduceIte, Bool.true_and, mul, dotVec_xor_right, dotVec_zero_right]
              generalize dotVec 7 4 x = u1; generalize dotVec 7 4 y = u2
              generalize dotVec 7 3 x = v1; generalize dotVec 7 3 y = v2
              cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> decide
          rw [hmg1, hmg2]
        have t1 := hpol_test (basisVec 7 1) (basisVec 7 3)
        have t2 := hpol_test (basisVec 7 1) (basisVec 7 5)
        rw [hpolQ 2 (basisVec 7 1) (basisVec 7 3)] at t1
        rw [hpolQ 2 (basisVec 7 1) (basisVec 7 5)] at t2
        change polEval 7 e.q1 4 (basisVec 7 1) (basisVec 7 3) = _ at t1
        change polEval 7 e.q1 4 (basisVec 7 1) (basisVec 7 5) = _ at t2
        rcases hw with rfl | rfl <;> (
          have hv1 : polEval 7 e.q1 4 (basisVec 7 1) (basisVec 7 3) = false := by decide
          have hv2 : polEval 7 e.q1 4 (basisVec 7 1) (basisVec 7 5) = true := by decide
          have hd1a : xor (dotVec 7 2 (basisVec 7 1) && dotVec 7 40 (basisVec 7 3)) (dotVec 7 40 (basisVec 7 1) && dotVec 7 2 (basisVec 7 3)) = true := by decide
          have hd1b : xor (dotVec 7 4 (basisVec 7 1) && dotVec 7 3 (basisVec 7 3)) (dotVec 7 3 (basisVec 7 1) && dotVec 7 4 (basisVec 7 3)) = false := by decide
          have hd2a : xor (dotVec 7 2 (basisVec 7 1) && dotVec 7 40 (basisVec 7 5)) (dotVec 7 40 (basisVec 7 1) && dotVec 7 2 (basisVec 7 5)) = true := by decide
          have hd2b : xor (dotVec 7 4 (basisVec 7 1) && dotVec 7 3 (basisVec 7 5)) (dotVec 7 3 (basisVec 7 1) && dotVec 7 4 (basisVec 7 5)) = false := by decide
          rw [hv1, hd1a, hd1b] at t1; rw [hv2, hd2a, hd2b] at t2
          cases a1 <;> cases a2 <;> simp at t1 t2)
      have hB_mc2 : ¬ Restriction.Program 1 (rawInputs 4) (fun f => f = Restriction.pull embCD (F' 1)) := by
        apply not_prog1_rank4_4
        intro x y
        have hF1_eq : ∀ z : Vec 4, Restriction.pull embCD (F' 1) z = xor (z 0 && z 3) (z 1 && z 2) := fun z => by
          rcases hw with rfl | rfl <;> (dsimp only [Restriction.pull, F', embCD, s8F, restrictVecEmb, ctz11, b0]; rfl)
        rw [hF1_eq (xorVec x y), hF1_eq x, hF1_eq y, hF1_eq (zeroVec 4)]
        simp only [xorVec, zeroVec, Bool.false_and, Bool.xor_false]
        have h : ∀ x0 y0 x1 y1 x2 y2 x3 y3 : Bool,
            xor (xor (xor (xor x0 y0 && xor x3 y3) (xor x1 y1 && xor x2 y2)) (xor (x0 && x3) (x1 && x2)))
                (xor (y0 && y3) (y1 && y2)) =
            xor (xor (x0 && y3) (x3 && y0)) (xor (x1 && y2) (x2 && y1)) := by decide
        exact h (x 0) (y 0) (x 1) (y 1) (x 2) (y 2) (x 3) (y 3)
      have pSub : Restriction.Program 2 (addWire (addWire (rawInputs 7) g) (mul u1 v1))
          (fun f => f = F' 2 ∨ f = F' 1) := by
        apply decode tail2
        rintro _ (rfl | rfl)
        · exact .base _ ⟨4, .tail _ (.tail _ (.head _)), funext fun z => by simp [comb4, b0, b1, b2, b3]⟩
        · exact .base _ ⟨2, .tail _ (.head _), funext fun z => by simp [comb4, b0, b1, b2, b3]⟩
      exact two_gates_kill_all_but_mc2 (F' 2) (F' 1) embCD hC1_emb hA_emb hA_not hB_mc2 pSub

/-- Lower bound for `S8` on plane `P1 = (4, 80)`: `5 ≤ r`. -/
private theorem s8_p1_lower (c1 c2 : Bool) {r : Nat}
    (pAW : Restriction.Program r
      (addWire (rawInputs 8) (mul (fun x => xor c1 (dotVec 8 4 x)) (fun x => xor c2 (dotVec 8 80 x))))
      (outFam s8F [1, 2, 4])) : 5 ≤ r := by
  by_cases hr : 5 ≤ r
  · exact hr
  · exfalso
    have p4 : Restriction.Program 4
        (addWire (rawInputs 8) (mul (fun x => xor c1 (dotVec 8 4 x)) (fun x => xor c2 (dotVec 8 80 x))))
        (outFam s8F [1, 2, 4]) := program_weaken (by omega) pAW
    rcases collapse_second_gate 8 (by omega) 4 80 c1 c2 p4 with pOr3 | ⟨w, cw, hw0, hw, p3⟩
    · have hlb := checkCert4O_sound 8 (by omega) s8Pol [4, 80]
        (fun wf hwf' => by simp at hwf'; rcases hwf' with rfl | rfl <;> decide)
        s8F s8F_hasPolar4 s8Pol_wf 3 [1, 2, 4] certS8P1 s8P1_ok.2 pOr3
      rw [s8P1_ok.1] at hlb; omega
    · have hchk := allS8P1_ok w hw0 hw
      unfold checkS8P1Entry at hchk
      let e := getS8P1 w
      let ru := restrictForm 8 w 4
      let rv := restrictForm 8 w 80
      let nondeg := (ru != 0) && (rv != 0) && (ru != rv)
      obtain ⟨h12, hbody⟩ := Bool.and_eq_true_iff.mp hchk
      obtain ⟨_, hres⟩ := Bool.and_eq_true_iff.mp h12
      obtain ⟨hpolQ, hwfQ⟩ := checkRestrictPol_sound 8 (by omega) s8Pol e.q1 w hw0 hw s8Pol_wf hres s8F s8F_hasPolar4 cw
      let F' : Fin 4 → Signal (Vec 7) := fun b => Restriction.pull (restrictVecEmb 8 w cw) (s8F b)
      have hF'3 : F' 3 = fun _ => false := funext fun y => by simp [F', Restriction.pull, s8F]
      have hru_lt : ru < 128 := restrictForm_lt 8 w 4 (by omega) hw0 hw
      have hrv_lt : rv < 128 := restrictForm_lt 8 w 80 (by omega) hw0 hw
      have p3_F : Restriction.Program 3
          (addWire (rawInputs 7) (Restriction.pull (restrictVecEmb 8 w cw)
            (mul (fun x => xor c1 (dotVec 8 4 x)) (fun x => xor c2 (dotVec 8 80 x)))))
          (outFam F' [1, 2, 4]) := by
        apply decode p3
        rintro _ ⟨m, hm, rfl⟩
        exact .base _ ⟨comb4 s8F m, ⟨m, hm, rfl⟩, funext fun y => by simp [F', Restriction.pull, comb4]⟩
      by_cases hk0 : (getS8P1 w).kind = 0
      · have h0 : ((getS8P1 w).kind == 0) = true := beq_iff_eq.mpr hk0
        rw [ite_eq_left h0] at hbody
        obtain ⟨hbnd0, hcert0⟩ := Bool.and_eq_true_iff.mp hbody
        have hbnd0' : certOBound e.cert = 4 := beq_iff_eq.mp hbnd0
        have pOr := addWire_pull_gate_to_oracle 8 (by omega) 4 80 w c1 c2 cw (by decide) (by decide) hw0 hw p3_F
        have hpf_lt : ∀ wf ∈ (if nondeg then [ru, rv] else []), wf < 128 := by
          intro wf hwf'; split at hwf'
          · simp at hwf'; rcases hwf' with rfl | rfl <;> assumption
          · cases hwf'
        have hlb := checkCert4O_sound 7 (by omega) e.q1 _ hpf_lt F' hpolQ hwfQ 3 [1, 2, 4] e.cert hcert0 pOr
        rw [hbnd0'] at hlb; omega
      · have hne0 : ((getS8P1 w).kind == 0) = false := beq_false_of_ne hk0
        rw [ite_eq_right (by rw [hne0]; decide)] at hbody
        by_cases hk1 : (getS8P1 w).kind = 1
        · simp only [hk1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody
          rcases hbody with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd, hprW0⟩, hprW⟩, hin⟩, _⟩, _⟩, hcm0⟩, hcm⟩, hpr⟩, hresPR⟩, hbnd⟩, hcert⟩
          have pOr := addWire_pull_gate_to_oracle 8 (by omega) 4 80 w c1 c2 cw (by decide) (by decide) hw0 hw p3_F
          simp only [hnd] at pOr
          have hlb := checkPeelRestrict_elim (by omega) e.q1 e.prQ F' hpolQ hwfQ (Or.inl rfl) (fun _ => hF'3)
            ru rv e.prD e.prW e.prCm e.cert hru_lt hrv_lt hprW0 hprW hin hcm0 hcm hpr hresPR hbnd hcert pOr
          omega
        · have hne1 : ((getS8P1 w).kind == 1) = false := beq_false_of_ne hk1
          simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hbody
          by_cases hk2 : (getS8P1 w).kind = 2
          · simp only [hk2, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hbody
            rcases hbody with ⟨⟨hnd, hcov⟩, hallMC⟩
            have hnd' : 0 < ru ∧ 0 < rv ∧ ru ≠ rv := by
              simp only [bne_iff_ne] at hnd
              exact ⟨Nat.pos_of_ne_zero hnd.1.1, Nat.pos_of_ne_zero hnd.1.2, hnd.2⟩
            let ca := xor c1 (bit11 4 (ctz11 w) && cw)
            let cb := xor c2 (bit11 80 (ctz11 w) && cw)
            let g : Signal (Vec 7) := mul (fun y => xor ca (dotVec 7 ru y)) (fun y => xor cb (dotVec 7 rv y))
            have hg_eq : Restriction.pull (restrictVecEmb 8 w cw)
                (mul (fun x => xor c1 (dotVec 8 4 x)) (fun x => xor c2 (dotVec 8 80 x))) = g := by
              funext y
              have e1 := dotVec_pull_restrictVecEmb 8 w 4 (by omega) hw0 hw cw y
              have e2 := dotVec_pull_restrictVecEmb 8 w 80 (by omega) hw0 hw cw y
              simp only [Restriction.pull, mul, g, ca, cb, ru, rv] at e1 e2 ⊢
              rw [e1, e2, Bool.xor_assoc, Bool.xor_assoc]
            rw [hg_eq] at p3_F
            obtain ⟨u1, v1, hu1, hv1, tail2, m, hm_mem, hm_aff⟩ := three_outs_three_gates p3_F
            have hm3 : b3 m = false := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
              rcases hm_mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
            rcases one_gate_mod_quad_degree2 7 (by omega) ru rv ca cb hnd'.1 hru_lt hnd'.2.1 hrv_lt hnd'.2.2
                u1 v1 (comb4 F' m) hu1 hv1 (finDiff3_comb4 hpolQ m) hm_aff with ⟨useG, hzero⟩ | ⟨useG, L1, L2, hL1, hL2, hpolEq, hG1_aff⟩
            · -- Zero polar impossible: checkS8M1Case guarantees either rank >= 4 or equals wedge(fa, fb) with fa != fb!
              have hmc_ex := hcov m hm_mem useG (by cases useG <;> simp)
              simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hmc_ex
              obtain ⟨mc, hmem_mc, rfl, rfl⟩ := hmc_ex
              have hmc := hallMC mc hmem_mc
              unfold checkS8M1Case at hmc
              have hzero_row : ∀ i : Fin 7, combRow7 e.q1 mc.m mc.useG ru rv i.val = 0 := by
                intro i
                apply eq_of_bit11_eq _ 0 (by have := combRow7_lt e.q1 hwfQ mc.m mc.useG ru rv i.val; omega) (by omega)
                intro j hj
                have hz : bit11 0 j = false := by match j with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
                rw [hz]
                by_cases hj7 : j < 7
                · rw [← dotVec_basisVec 7 _ ⟨j, hj7⟩, dotVec_combRow7 e.q1 hwfQ F' hpolQ hF'3 mc.m hm3 mc.useG ru rv ca cb i (basisVec 7 ⟨j, hj7⟩)]
                  have haff0 : ∀ (f : Signal (Vec 7)), Restriction.Aff (rawInputs 7) f →
                      ∀ x y, xor (xor (f (xorVec x y)) (f x)) (xor (f y) (f (zeroVec 7))) = false := by
                    intro f hf; induction hf with
                    | konst c => intro _ _; cases c <;> rfl
                    | base g hg => rcases hg with ⟨k, rfl⟩; intro x y; simp only [xorVec, zeroVec]; cases x k <;> cases y k <;> rfl
                    | add _ _ ih1 ih2 =>
                      intro x y; simp only [plus]
                      have hs : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
                          xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) =
                          xor (xor (xor a1 a2) (xor a3 a4)) (xor (xor b1 b2) (xor b3 b4)) := by decide
                      rw [hs, ih1 x y, ih2 x y]; rfl
                  exact haff0 _ hzero (basisVec 7 i) (basisVec 7 ⟨j, hj7⟩)
                · exact bit11_eq_false_of_lt_pow2 7 _ j (by omega) (combRow7_lt e.q1 hwfQ mc.m mc.useG ru rv i.val) (by omega)
              cases hrg : mc.isRankGe4 with
              | true =>
                rw [hrg] at hmc; simp only [↓reduceIte] at hmc
                exact checkRowRankGe4_contradiction e.q1 hwfQ F' hpolQ hF'3 mc.m hm3 mc.useG ru rv ca cb hmc
                  (fun _ => false) (fun _ => false) (.konst false) (.konst false) (by
                    have heq : (fun x => xor (xor (comb4 F' mc.m x) (if mc.useG then g x else false)) (mul (fun _ => false) (fun _ => false) x)) =
                        (fun x => xor (comb4 F' mc.m x) (if mc.useG then g x else false)) := funext fun x => by simp [mul]
                    rw [heq]; exact hzero)
              | false =>
                rw [hrg] at hmc; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hmc
                rcases hmc with ⟨⟨⟨⟨⟨⟨hfa0, hfa⟩, hfb0⟩, hfb⟩, hne_ab⟩, hweq⟩, _⟩
                obtain ⟨x, y, dx1, dx2, dy1, dy2⟩ := dual_basis_2 7 mc.fa mc.fb (by omega) hfa0 hfa hfb0 hfb hne_ab
                -- For any i, dotVec (wedgeRow 7 fa fb i) y = bit11 fa i && dotVec fb y ^ bit11 fb i && dotVec fa y = bit11 fa i!
                obtain ⟨i, hi⟩ := exists_bit_true_of_pos 7 mc.fa (by omega) hfa0 hfa
                simp only [checkRowEqWedge, List.all_eq_true, List.mem_range, beq_iff_eq] at hweq
                have hri := hweq i.val i.isLt
                rw [hzero_row i] at hri
                have hd := congrArg (fun r => dotVec 7 r y) hri
                rw [dotVec_zero, dotVec_wedgeRow7 mc.fa mc.fb i y, dy1, dy2, hi] at hd
                simp at hd
            · -- Normal rank-≤-2 case: look up mc for (m, useG)!
              have hmc_ex := hcov m hm_mem useG (by cases useG <;> simp)
              simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hmc_ex
              obtain ⟨mc, hmem_mc, rfl, rfl⟩ := hmc_ex
              have hmc := hallMC mc hmem_mc
              unfold checkS8M1Case at hmc
              cases hrg : mc.isRankGe4 with
              | true =>
                rw [hrg] at hmc; simp only [↓reduceIte] at hmc
                exact checkRowRankGe4_contradiction e.q1 hwfQ F' hpolQ hF'3 mc.m hm3 mc.useG ru rv ca cb hmc L1 L2 hL1 hL2 hpolEq
              | false =>
                rw [hrg] at hmc; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hmc
                rcases hmc with ⟨⟨⟨⟨⟨⟨hfa0, hfa⟩, hfb0⟩, hfb⟩, hne_ab⟩, hweq⟩, hkill⟩
                have hW := checkRowEqWedge_sound e.q1 hwfQ F' hpolQ hF'3 mc.m hm3 mc.useG ru rv mc.fa mc.fb ca cb hweq L1 L2 hL1 hL2 hpolEq
                -- Pull tail2 into addWire (addWire (rawInputs 7) g) (mul (dotVec 7 mc.fa) (dotVec 7 mc.fb))!
                let g2 : Signal (Vec 7) := mul (dotVec 7 mc.fa) (dotVec 7 mc.fb)
                have htail2_g2 : Restriction.Program 2 (addWire (addWire (rawInputs 7) g) g2) (outFam F' [1, 2, 4]) := by
                  apply program_image_id
                  apply programPull tail2 id (C := addWire (addWire (rawInputs 7) g) g2)
                  rintro f ((hf | rfl) | rfl)
                  · exact .base f (Or.inl (Or.inl hf))
                  · exact .base g (Or.inl (Or.inr rfl))
                  · exact affPull' (B := addWire (addWire (rawInputs 7) g) (mul L1 L2)) hG1_aff id (by
                      rintro h ((hh | rfl) | rfl)
                      · exact .base h (Or.inl (Or.inl hh))
                      · exact .base g (Or.inl (Or.inr rfl))
                      · have heq : Restriction.pull id (mul L1 L2) = plus (plus (mul L1 L2) g2) g2 := by
                          funext z; simp only [Restriction.pull, id, plus]; cases mul L1 L2 z <;> cases g2 z <;> rfl
                        rw [heq]
                        exact .add (affPull' (B := rawInputs 7) hW id (fun q hq => .base q (Or.inl (Or.inl hq)))) (.base g2 (Or.inr rfl)))
                by_cases hkm0 : mc.killMode = 0
                · simp only [hkm0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hkill
                  have pOr4 : Restriction.Program 2 (oracleInputs 7 [ru, rv, mc.fa, mc.fb]) (outFam F' [1, 2, 4]) := by
                    apply program_image_id
                    apply programPull htail2_g2 id (C := oracleInputs 7 [ru, rv, mc.fa, mc.fb])
                    rintro f ((hf | rfl) | rfl)
                    · exact .base f (Or.inl hf)
                    · refine .base g (Or.inr fun x d hd => ?_)
                      have h1 := hd ru (.head _); have h2 := hd rv (.tail _ (.head _))
                      simp only [g, mul, dotVec_xor_right, h1, h2, Bool.xor_false]
                    · refine .base g2 (Or.inr fun x d hd => ?_)
                      have h1 := hd mc.fa (.tail _ (.tail _ (.head _)))
                      have h2 := hd mc.fb (.tail _ (.tail _ (.tail _ (.head _))))
                      simp only [g2, mul, dotVec_xor_right, h1, h2, Bool.xor_false]
                  have hlb := checkCert4O_sound 7 (by omega) e.q1 [ru, rv, mc.fa, mc.fb]
                    (fun wf hwf' => by simp at hwf'; rcases hwf' with rfl|rfl|rfl|rfl <;> assumption)
                    F' hpolQ hwfQ 3 [1, 2, 4] mc.cert hkill.2 pOr4
                  rw [hkill.1] at hlb; omega
                · have hne_km0 : (mc.killMode == 0) = false := beq_false_of_ne hkm0
                  simp only [hne_km0, Bool.false_eq_true, ↓reduceIte] at hkill
                  by_cases hkm12 : (mc.killMode == 1) || (mc.killMode == 2)
                  · rw [ite_eq_left hkm12] at hkill
                    obtain ⟨h_k, hpr_branch⟩ := Bool.and_eq_true_iff.mp hkill
                    obtain ⟨h_k, hres2⟩ := Bool.and_eq_true_iff.mp h_k
                    obtain ⟨h_k, hinP⟩ := Bool.and_eq_true_iff.mp h_k
                    obtain ⟨hww0b, hwwb⟩ := Bool.and_eq_true_iff.mp h_k
                    have hww0 : 0 < mc.ww := decide_eq_true_eq.mp hww0b
                    have hww : mc.ww < 128 := decide_eq_true_eq.mp hwwb
                    -- Pick cww killing g (if killMode = 1) or g2 (if killMode = 2)!
                    let cww : Bool :=
                      if mc.killMode == 1 then
                        if mc.ww == ru then ca else if mc.ww == rv then cb else xor ca (xor cb true)
                      else if mc.ww == mc.fa then false else if mc.ww == mc.fb then false else true
                    let F'' : Fin 4 → Signal (Vec 6) := fun b => Restriction.pull (restrictVecEmb 7 mc.ww cww) (F' b)
                    obtain ⟨hpolQ2, hwfQ2⟩ := checkRestrictPol_sound 7 (by omega) e.q1 mc.q2 mc.ww hww0 hww hwfQ hres2 F' hpolQ cww
                    have hF''3 : F'' 3 = fun _ => false := funext fun y => by simp [F'', Restriction.pull, hF'3]
                    let o1 := if mc.killMode == 1 then restrictForm 7 mc.ww mc.fa else restrictForm 7 mc.ww ru
                    let o2 := if mc.killMode == 1 then restrictForm 7 mc.ww mc.fb else restrictForm 7 mc.ww rv
                    have ho1_lt : o1 < 64 := by dsimp only [o1]; split <;> exact restrictForm_lt 7 mc.ww _ (by omega) hww0 hww
                    have ho2_lt : o2 < 64 := by dsimp only [o2]; split <;> exact restrictForm_lt 7 mc.ww _ (by omega) hww0 hww
                    have hkill_g : mc.killMode = 1 → Restriction.pull (restrictVecEmb 7 mc.ww cww) g = fun _ => false := fun hk1' => by
                      simp only [hk1', beq_self_eq_true, ↓reduceIte] at hinP
                      funext y; simp only [Restriction.pull, g, mul, cww, hk1', beq_self_eq_true, ↓reduceIte]
                      rcases inSpan2_mem hinP with h1 | h1 | h1
                      · have h1' : mc.ww = ru := h1
                        rw [h1'] at hww0 hww ⊢
                        simp only [beq_self_eq_true, ↓reduceIte, dotVec_restrictVecEmb 7 ru (by omega) hww0 hww ca y]
                        cases ca <;> simp
                      · have h1' : mc.ww = rv := h1
                        rw [h1'] at hww0 hww ⊢
                        have hne' : (rv == ru) = false := beq_false_of_ne (Ne.symm hnd'.2.2)
                        simp only [hne', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, dotVec_restrictVecEmb 7 rv (by omega) hww0 hww cb y]
                        cases cb <;> simp
                      · have h1' : mc.ww = xor11 ru rv := h1
                        rw [h1'] at hww0 hww ⊢
                        have hne1 : (xor11 ru rv == ru) = false := beq_false_of_ne (fun heq => by
                          have := xor11_cancel_left ru rv (by omega) (by omega); rw [heq, xor11_self_zero ru (by omega)] at this; omega)
                        have hne2 : (xor11 ru rv == rv) = false := beq_false_of_ne (fun heq => by
                          have := xor11_cancel_left rv ru (by omega) (by omega); rw [xor11_comm rv ru, heq, xor11_self_zero rv (by omega)] at this; omega)
                        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
                        have hd := dotVec_restrictVecEmb 7 (xor11 ru rv) (by omega) hww0 hww (xor ca (xor cb true)) y
                        rw [dotVec_xor11_left 7 (by omega) ru rv] at hd
                        revert hd; generalize dotVec 7 ru _ = d1; generalize dotVec 7 rv _ = d2
                        cases ca <;> cases cb <;> cases d1 <;> cases d2 <;> decide
                    have hkill_g2 : mc.killMode = 2 → Restriction.pull (restrictVecEmb 7 mc.ww cww) g2 = fun _ => false := fun hk2' => by
                      have hne1 : (mc.killMode == 1) = false := by rw [hk2']; rfl
                      simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hinP
                      funext y; simp only [Restriction.pull, g2, mul, cww, hne1, Bool.false_eq_true, ↓reduceIte]
                      rcases inSpan2_mem hinP with h1 | h1 | h1
                      · rw [h1] at hww0 hww ⊢
                        simp only [beq_self_eq_true, ↓reduceIte, dotVec_restrictVecEmb 7 mc.fa (by omega) hww0 hww false y, Bool.false_and]
                      · rw [h1] at hww0 hww ⊢
                        have hne' : (mc.fb == mc.fa) = false := beq_false_of_ne (Ne.symm hne_ab)
                        simp only [hne', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, dotVec_restrictVecEmb 7 mc.fb (by omega) hww0 hww false y, Bool.and_false]
                      · rw [h1] at hww0 hww ⊢
                        have hne1' : (xor11 mc.fa mc.fb == mc.fa) = false := beq_false_of_ne (fun heq => by
                          have := xor11_cancel_left mc.fa mc.fb (by omega) (by omega); rw [heq, xor11_self_zero mc.fa (by omega)] at this; omega)
                        have hne2' : (xor11 mc.fa mc.fb == mc.fb) = false := beq_false_of_ne (fun heq => by
                          have := xor11_cancel_left mc.fb mc.fa (by omega) (by omega); rw [xor11_comm mc.fb mc.fa, heq, xor11_self_zero mc.fb (by omega)] at this; omega)
                        simp only [hne1', hne2', Bool.false_eq_true, ↓reduceIte]
                        have hd := dotVec_restrictVecEmb 7 (xor11 mc.fa mc.fb) (by omega) hww0 hww true y
                        rw [dotVec_xor11_left 7 (by omega) mc.fa mc.fb] at hd
                        revert hd; generalize dotVec 7 mc.fa _ = d1; generalize dotVec 7 mc.fb _ = d2
                        cases d1 <;> cases d2 <;> decide
                    have p2_or2 : Restriction.Program 2 (oracleInputs 6 [o1, o2]) (outFam F'' [1, 2, 4]) := by
                      have hp := programPull htail2_g2 (restrictVecEmb 7 mc.ww cww) (C := oracleInputs 6 [o1, o2]) (by
                        rintro f ((⟨j, rfl⟩ | rfl) | rfl)
                        · exact affPull' (B := rawInputs 6) (restrictVecEmb_aff 7 mc.ww cww j) id (fun h hh => .base h (Or.inl hh))
                        · simp only [Bool.or_eq_true, beq_iff_eq] at hkm12
                          rcases hkm12 with hk1' | hk2'
                          · rw [hkill_g hk1']; exact .konst false
                          · have hne1 : (mc.killMode == 1) = false := by rw [hk2']; rfl
                            refine .base _ (Or.inr fun y d hd => ?_)
                            have hd1 := hd o1 (.head _); have hd2 := hd o2 (.tail _ (.head _))
                            simp only [o1, o2, hne1, Bool.false_eq_true, ↓reduceIte] at hd1 hd2
                            simp only [Restriction.pull, g, mul,
                              dotVec_pull_restrictVecEmb 7 mc.ww ru (by omega) hww0 hww cww,
                              dotVec_pull_restrictVecEmb 7 mc.ww rv (by omega) hww0 hww cww,
                              dotVec_xor_right, hd1, hd2, Bool.xor_false]
                        · simp only [Bool.or_eq_true, beq_iff_eq] at hkm12
                          rcases hkm12 with hk1' | hk2'
                          · refine .base _ (Or.inr fun y d hd => ?_)
                            have hd1 := hd o1 (.head _); have hd2 := hd o2 (.tail _ (.head _))
                            simp only [o1, o2, hk1', beq_self_eq_true, ↓reduceIte] at hd1 hd2
                            simp only [Restriction.pull, g2, mul,
                              dotVec_pull_restrictVecEmb 7 mc.ww mc.fa (by omega) hww0 hww cww,
                              dotVec_pull_restrictVecEmb 7 mc.ww mc.fb (by omega) hww0 hww cww,
                              dotVec_xor_right, hd1, hd2, Bool.xor_false]
                          · rw [hkill_g2 hk2']; exact .konst false)
                      apply decode hp
                      rintro _ ⟨gm, hgm, rfl⟩
                      exact .base _ ⟨comb4 F' gm, ⟨gm, hgm, rfl⟩, funext fun y => by simp [F'', Restriction.pull, comb4]⟩
                    cases hpr_f : mc.isPR with
                    | true =>
                      rw [hpr_f] at hpr_branch
                      rw [ite_eq_left rfl] at hpr_branch
                      obtain ⟨h_l, hcert⟩ := Bool.and_eq_true_iff.mp hpr_branch
                      obtain ⟨h_l, hbnd⟩ := Bool.and_eq_true_iff.mp h_l
                      obtain ⟨h_l, hresPR⟩ := Bool.and_eq_true_iff.mp h_l
                      obtain ⟨h_l, hpr⟩ := Bool.and_eq_true_iff.mp h_l
                      obtain ⟨h_l, hcm⟩ := Bool.and_eq_true_iff.mp h_l
                      obtain ⟨h_l, hcm0⟩ := Bool.and_eq_true_iff.mp h_l
                      obtain ⟨h_l, _⟩ := Bool.and_eq_true_iff.mp h_l
                      obtain ⟨h_l, _⟩ := Bool.and_eq_true_iff.mp h_l
                      obtain ⟨h_l, hinPR⟩ := Bool.and_eq_true_iff.mp h_l
                      obtain ⟨h_l, hprW⟩ := Bool.and_eq_true_iff.mp h_l
                      obtain ⟨_, hprW0⟩ := Bool.and_eq_true_iff.mp h_l
                      have hlb := checkPeelRestrict_elim (by omega) mc.q2 mc.prQ F'' hpolQ2 hwfQ2 (Or.inl rfl) (fun _ => hF''3)
                        o1 o2 mc.prD mc.prW mc.prCm mc.cert ho1_lt ho2_lt (decide_eq_true_eq.mp hprW0) (decide_eq_true_eq.mp hprW)
                        hinPR (decide_eq_true_eq.mp hcm0) (decide_eq_true_eq.mp hcm) hpr hresPR (beq_iff_eq.mp hbnd) hcert p2_or2
                      omega
                    | false =>
                      rw [hpr_f] at hpr_branch
                      rw [ite_eq_right (by decide)] at hpr_branch
                      obtain ⟨hbnd2, hcert2⟩ := Bool.and_eq_true_iff.mp hpr_branch
                      have hbnd2' : certOBound mc.cert = 3 := beq_iff_eq.mp hbnd2
                      let pf := if (o1 ≠ 0 ∧ o2 ≠ 0) ∧ o1 ≠ o2 then [o1, o2] else []
                      have p2_pf : Restriction.Program 2 (oracleInputs 6 pf) (outFam F'' [1, 2, 4]) := by
                        dsimp only [pf]; by_cases hnd2 : (o1 ≠ 0 ∧ o2 ≠ 0) ∧ o1 ≠ o2
                        · rw [ite_eq_left hnd2]; exact p2_or2
                        · rw [ite_eq_right hnd2]
                          have hdeg : o1 = 0 ∨ o2 = 0 ∨ o1 = o2 := by
                            by_cases h1 : o1 = 0
                            · exact Or.inl h1
                            · by_cases h2 : o2 = 0
                              · exact Or.inr (Or.inl h2)
                              · by_cases h3 : o1 = o2
                                · exact Or.inr (Or.inr h3)
                                · exact absurd ⟨⟨h1, h2⟩, h3⟩ hnd2
                          exact program_raw_to_oracle0 (program_oracle_rank1_to_raw (by omega) o1 o2 ho1_lt ho2_lt hdeg p2_or2)
                      have hpf_lt : ∀ wf ∈ pf, wf < 64 := by
                        intro wf hwf'; dsimp only [pf] at hwf'; split at hwf'
                        · simp at hwf'; rcases hwf' with rfl | rfl <;> assumption
                        · cases hwf'
                      have hlb := checkCert4O_sound 6 (by omega) mc.q2 pf hpf_lt F'' hpolQ2 hwfQ2 3 [1, 2, 4] mc.cert hcert2 p2_pf
                      rw [hbnd2'] at hlb; omega
                  · simp only [hkm12, Bool.false_eq_true, ↓reduceIte] at hkill
          · have hne2 : ((getS8P1 w).kind == 2) = false := beq_false_of_ne hk2
            simp only [hne2, Bool.false_eq_true, ↓reduceIte] at hbody
            by_cases hk3 : (getS8P1 w).kind = 3
            · simp only [hk3, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hbody
              exact s8_p1_kind3_lower w hbody c1 c2 cw p3
            · have hne3 : ((getS8P1 w).kind == 3) = false := beq_false_of_ne hk3
              simp only [hne3, Bool.false_eq_true, ↓reduceIte] at hbody

/-- Lower bound for `S8` on plane `(4, 208)`: transport to `(4, 80)` via `getS8Gen 3`. -/
private theorem s8_plane4208_lower (c1 c2 : Bool) {r : Nat}
    (pAW : Restriction.Program r
      (addWire (rawInputs 8) (mul (fun x => xor c1 (dotVec 8 4 x)) (fun x => xor c2 (dotVec 8 208 x))))
      (outFam s8F [1, 2, 4])) : 5 ≤ r := by
  let M := (getS8Gen 3).rows
  have hchk3 : checkPolSym 8 s8Pol M (getS8Gen 3).m0 (getS8Gen 3).m1 (getS8Gen 3).m2 (getS8Gen 3).m3 = true :=
    checkRangeBin_sound checkS8Gen 2 0 4 3 (by decide) s8Gens_ok (by omega) (by omega)
  have hpolG := checkPolSym_sound 8 (by omega) s8Pol s8Pol_wf M _ _ _ _ hchk3 s8F s8F_hasPolar4
  have hMlen : M.length = 8 := rfl
  have hMbd : ∀ r ∈ M, r < 256 := by decide
  have hact4 : actMat M 4 = 4 := rfl
  have hact208 : actMat M 208 = 80 := rfl
  have hp1 : Restriction.Program r
      (addWire (rawInputs 8) (mul (fun x => xor c1 (dotVec 8 4 x)) (fun x => xor c2 (dotVec 8 80 x))))
      (image (matApplyVec 8 M) (outFam s8F [1, 2, 4])) :=
    programPull pAW (matApplyVec 8 M) (C := addWire (rawInputs 8) (mul (fun x => xor c1 (dotVec 8 4 x)) (fun x => xor c2 (dotVec 8 80 x)))) (by
      rintro f (⟨j, rfl⟩ | rfl)
      · exact affPull' (B := rawInputs 8) (matApplyVec_aff 8 M j) id (fun h hh => .base h (Or.inl hh))
      · have heq : Restriction.pull (matApplyVec 8 M)
            (mul (fun x => xor c1 (dotVec 8 4 x)) (fun x => xor c2 (dotVec 8 208 x))) =
            mul (fun x => xor c1 (dotVec 8 4 x)) (fun x => xor c2 (dotVec 8 80 x)) := by
          funext x; simp only [Restriction.pull, mul]
          rw [dotVec_matApplyVec 8 (by omega) M 4 x hMlen hMbd, hact4,
              dotVec_matApplyVec 8 (by omega) M 208 x hMlen hMbd, hact208]
        rw [heq]; exact .base _ (Or.inr rfl))
  have hp2 : Restriction.Program r
      (addWire (rawInputs 8) (mul (fun x => xor c1 (dotVec 8 4 x)) (fun x => xor c2 (dotVec 8 80 x))))
      (outFam s8F [1, 2, 4]) := by
    apply decodeWithInputs hp1
    rintro _ ⟨g, hg, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · have h0 := aff_of_same_polar s8F_hasPolar4 hpolG 0
      have heq : comb4 s8F 1 = plus (plus (s8F 0) (fun x => comb4 s8F 1 (matApplyVec 8 M x)))
          (Restriction.pull (matApplyVec 8 M) (comb4 s8F 1)) := by
        funext x; simp only [plus, Restriction.pull, comb4, b0, b1, b2, b3]
        cases s8F 0 x <;> cases s8F 0 (matApplyVec 8 M x) <;> rfl
      rw [heq]; exact .add (affPull' (B := rawInputs 8) h0 id (fun h hh => .base h (Or.inl (Or.inl hh))))
        (.base _ (Or.inr ⟨comb4 s8F 1, ⟨1, .head _, rfl⟩, rfl⟩))
    · have h1 := aff_of_same_polar s8F_hasPolar4 hpolG 1
      have heq : comb4 s8F 2 = plus (plus (s8F 1) (fun x => comb4 s8F 2 (matApplyVec 8 M x)))
          (Restriction.pull (matApplyVec 8 M) (comb4 s8F 2)) := by
        funext x; simp only [plus, Restriction.pull, comb4, b0, b1, b2, b3]
        cases s8F 1 x <;> cases s8F 1 (matApplyVec 8 M x) <;> rfl
      rw [heq]; exact .add (affPull' (B := rawInputs 8) h1 id (fun h hh => .base h (Or.inl (Or.inl hh))))
        (.base _ (Or.inr ⟨comb4 s8F 2, ⟨2, .tail _ (.head _), rfl⟩, rfl⟩))
    · have h2 := aff_of_same_polar s8F_hasPolar4 hpolG 2
      have heq : comb4 s8F 4 = plus (plus (s8F 2) (fun x => comb4 s8F 4 (matApplyVec 8 M x)))
          (Restriction.pull (matApplyVec 8 M) (comb4 s8F 4)) := by
        funext x; simp only [plus, Restriction.pull, comb4, b0, b1, b2, b3]
        cases s8F 2 x <;> cases s8F 2 (matApplyVec 8 M x) <;> rfl
      rw [heq]; exact .add (affPull' (B := rawInputs 8) h2 id (fun h hh => .base h (Or.inl (Or.inl hh))))
        (.base _ (Or.inr ⟨comb4 s8F 4, ⟨4, .tail _ (.tail _ (.head _)), rfl⟩, rfl⟩))
  exact s8_p1_lower c1 c2 hp2

/-- **Auxiliary Lower Bound 4 (`s8_lower`):** `MC(S8) ≥ 6`. -/
theorem s8_lower (F : Fin 4 → Signal (Vec 8)) (hpol : HasPolar4 8 s8Pol F)
    (_hF3 : F 3 = fun _ => false)
    {k : Nat} (prog : Restriction.Program k (rawInputs 8) (outFam F [1, 2, 4])) : 6 ≤ k := by
  have progS : Restriction.Program k (rawInputs 8) (outFam s8F [1, 2, 4]) :=
    program_replace_same_polar hpol s8F_hasPolar4 (fun f hf => .base f hf) prog
  have hid8 : ∀ x : Vec 8, matApplyVec 8 idRows8 x = x := fun x =>
    matApplyVec_idRows 8 idRows8 (by
      have hbit : ∀ i j : Fin 8, bit11 (getRow i.val idRows8) j.val = (i == j) := by decide
      intro i; funext y
      have hfin : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
      unfold dotVec; rw [hfin]; simp only [List.foldr_cons, List.foldr_nil, hbit]
      rcases i with ⟨iv, hiv⟩; match iv with | 0|1|2|3|4|5|6|7 => simp | _+8 => omega) x
  have hRepCovers : ∀ i : Fin 59,
      (![4, 6, 8, 9, 25, 64, 80, 128, 153].contains (s8Reps.getD i.val 0)) = true →
      ∃ e ∈ s8RepProofList, e.1 = i.val := by
    have hfin : ∀ i : Fin 59,
        (![4, 6, 8, 9, 25, 64, 80, 128, 153].contains (s8Reps.getD i.val 0)) = true →
        s8RepProofList.any (fun e => e.1 == i.val) = true := by decide
    intro i hk
    have h := hfin i hk
    simp only [List.any_eq_true, beq_iff_eq] at h
    exact h
  have hRepBounds : ∀ i : Fin 59, 0 < s8Reps.getD i.val 0 ∧ s8Reps.getD i.val 0 < 256 := by decide
  have hKilledW : ∀ (w : Nat) (cw : Bool) {r : Nat},
      0 < w → w < 256 → s8IsKilledW w = true →
      Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 w cw) (outFam s8F [1, 2, 4])) →
      5 ≤ r := by
    intro w cw r hw0 hw hkill prW
    have horb := checkRangeBin_sound checkS8Orb 8 1 256 w (by decide) s8Orb_ok hw0 hw
    simp only [checkS8Orb, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at horb
    rcases horb with ⟨⟨hrid, hsid⟩, hact⟩
    let rid := (s8OrbList.getD w (0, 0)).1
    let sid := (s8OrbList.getD w (0, 0)).2
    let rep := s8Reps.getD rid 0
    obtain ⟨hMlen, hMbd, hMaff⟩ := smallSym_sound 8 3 4 16 (by omega) (by omega) s8Pol s8Pol_wf s8F s8F_hasPolar4
      (Or.inl rfl) (fun _ => rfl) idRows8 rfl
      (by intro r hr; simp [idRows8] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      hid8 getS8Gen getS8Sym
      (fun g hg => checkRangeBin_sound checkS8Gen 2 0 4 g (by decide) s8Gens_ok (Nat.zero_le g) hg)
      (fun i hi => checkRangeBin_sound checkS8Sym 4 0 16 i (by decide) s8Syms_ok (Nat.zero_le i) hi)
      sid hsid
    have ⟨hrep0, hrep_lt⟩ := hRepBounds ⟨rid, hrid⟩
    have prRep : Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 rep cw) (outFam s8F [1, 2, 4])) :=
      smallSym_transport_d1 (by omega) s8F (Or.inl rfl) _ hMlen hMbd hMaff w rep cw hw0 hw hrep0 hrep_lt hact prW
    obtain ⟨e, hmem, herid⟩ := hRepCovers ⟨rid, hrid⟩ hkill
    have he := List.all_eq_true.mp allS8Rep_ok e hmem
    simp only [checkS8RepProof, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    rcases he with ⟨⟨⟨⟨⟨_, herep⟩, he0⟩, helt⟩, hres⟩, hsub⟩
    have hrep_eq : rep = e.2.1 := by dsimp only at herid; dsimp only [rep]; rw [← herid, ← herep]
    rw [hrep_eq] at prRep
    obtain ⟨hpolQ, hwfQ⟩ := checkRestrictPol_sound 8 (by omega) s8Pol e.2.2.1 e.2.1 he0 helt s8Pol_wf hres s8F s8F_hasPolar4 cw
    have prQ : Restriction.Program r (rawInputs 7)
        (outFam (fun b => Restriction.pull (restrictVecEmb 8 e.2.1 cw) (s8F b)) [1, 2, 4]) := by
      apply decode prRep
      rintro _ ⟨g, hg, rfl⟩
      exact .base _ ⟨comb4 s8F g, ⟨g, hg, rfl⟩, funext fun y => by simp [Restriction.pull, comb4]⟩
    exact checkPureProof_sound 3 7 3 5 e.2.2.1 [] e.2.2.2 _ (by omega) (by omega) (by omega)
      (Or.inl rfl) (fun _ => funext fun y => by simp [Restriction.pull, s8F]) hpolQ hwfQ hsub
      (fun _ _ _ _ _ h => by cases h) prQ
  have hPl := s8BasePlanes_ok
  simp only [checkS8BasePlanes, Bool.and_eq_true, List.all_eq_true] at hPl
  rcases hPl with ⟨hCov, hpAll⟩
  have hCase : ∀ (a b : Nat) (ca cb : Bool) {r : Nat},
      0 < a → a < b → b < xor11 a b → xor11 a b < 256 →
      Restriction.Program r
        (addWire (rawInputs 8) (mul (fun x => xor ca (dotVec 8 a x)) (fun x => xor cb (dotVec 8 b x))))
        (outFam s8F [1, 2, 4]) →
      Restriction.Program r (oracleInputs 8 [a, b]) (outFam s8F [1, 2, 4]) →
      Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 a ca) (outFam s8F [1, 2, 4])) →
      Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 b cb) (outFam s8F [1, 2, 4])) →
      Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 (xor11 a b) (xor ca (xor cb true))) (outFam s8F [1, 2, 4])) →
      5 ≤ r := by
    intro a b ca cb r ha0 hab hbab hltab pAW pOr pA pB pAB
    by_cases hka : s8IsKilledW a = true
    · exact hKilledW a ca ha0 (by omega) hka pA
    · by_cases hkb : s8IsKilledW b = true
      · exact hKilledW b cb (by omega) (by omega) hkb pB
      · by_cases hkab : s8IsKilledW (xor11 a b) = true
        · exact hKilledW (xor11 a b) (xor ca (xor cb true)) (by omega) hltab hkab pAB
        · have hkaf : s8IsKilledW a = false := by cases h : s8IsKilledW a with | false => rfl | true => exact absurd h hka
          have hkbf : s8IsKilledW b = false := by cases h : s8IsKilledW b with | false => rfl | true => exact absurd h hkb
          have hkabf : s8IsKilledW (xor11 a b) = false := by cases h : s8IsKilledW (xor11 a b) with | false => rfl | true => exact absurd h hkab
          have hrow := checkRangeBin_sound (checkPurePlaneRow 256 8 s8IsKilledW s8BasePlanes [(4, 9), (6, 8), (4, 80), (4, 208)])
            8 1 256 a (by decide) hCov ha0 (by omega)
          simp only [checkPurePlaneRow, hkaf, Bool.false_eq_true, ↓reduceIte] at hrow
          have hcell := checkRangeBin_sound _ 8 (a + 1) 256 b (by change 256 - (a + 1) ≤ 256; omega) hrow (by omega) (by omega)
          simp only [show decide (b < xor11 a b) = true from decide_eq_true hbab,
            hkbf, hkabf, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.or_eq_true] at hcell
          rcases hcell with hsk | hhp
          · simp only [List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false, Bool.and_eq_true, beq_iff_eq] at hsk
            obtain ⟨⟨a', b'⟩, hmem, rfl, rfl⟩ := hsk
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact s8_plane49_lower pOr
            · exact s8_plane68_lower ca pA
            · exact s8_p1_lower ca cb pAW
            · exact s8_plane4208_lower ca cb pAW
          · simp only [hasPureP, List.any_eq_true] at hhp
            obtain ⟨pl, hmem, hmatch⟩ := hhp
            have hpl := hpAll pl hmem
            cases pl with
            | dp u v cert =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hmatch; rcases hmatch with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hpl
              rcases hpl with ⟨⟨⟨⟨⟨⟨_, hu⟩, _⟩, hv⟩, _⟩, hbnd⟩, hcert⟩
              have hlb := checkCert4O_sound 8 (by omega) s8Pol [u, v]
                (fun wf hwf' => by simp at hwf'; rcases hwf' with rfl | rfl <;> assumption)
                s8F s8F_hasPolar4 s8Pol_wf 3 [1, 2, 4] cert hcert pOr
              rw [hbnd] at hlb; exact hlb
            | pr u v d w cm prQ cert =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hmatch; rcases hmatch with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hpl
              rcases hpl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hu⟩, _⟩, hv⟩, _⟩, hw0⟩, hw⟩, hin⟩, _⟩, _⟩, hcm0⟩, hcm⟩, hpr⟩, hres⟩, hbnd⟩, hcert⟩
              have hlb := checkPeelRestrict_elim (by omega) s8Pol prQ s8F s8F_hasPolar4 s8Pol_wf
                (Or.inl rfl) (fun _ => rfl) u v d w cm cert hu hv hw0 hw hin hcm0 hcm hpr hres hbnd hcert pOr
              omega
            | col _ _ _ _ _ => cases hpl
  clear prog hpol _hF3 F
  induction k with
  | zero =>
    have h0res : ∀ w cw, Restriction.Program 0 (rawInputs 7) (image (restrictVecEmb 8 w cw) (outFam s8F [1, 2, 4])) :=
      fun w cw => programPull progS (restrictVecEmb 8 w cw) (by rintro _ ⟨i, rfl⟩; exact restrictVecEmb_aff 8 w cw i)
    have h0or : Restriction.Program 0 (oracleInputs 8 [1, 2]) (outFam s8F [1, 2, 4]) :=
      program_image_id (programPull progS id (fun f hf => .base f (Or.inl hf)))
    have h0aw : Restriction.Program 0
        (addWire (rawInputs 8) (mul (fun x => xor false (dotVec 8 1 x)) (fun x => xor false (dotVec 8 2 x))))
        (outFam s8F [1, 2, 4]) :=
      program_image_id (programPull progS id (fun f hf => .base f (Or.inl hf)))
    have := hCase 1 2 false false (by omega) (by omega) (by decide) (by decide) h0aw h0or (h0res 1 false) (h0res 2 false) (h0res 3 true)
    omega
  | succ k' ihk =>
    rcases peel_first_gate_norm 8 (by omega) progS with hsmall |
      ⟨a, b, ca, cb, ha0, hab, hbab, hltab, pAW, pOr, pA, pB, pAB⟩
    · exact Nat.le_trans (ihk hsmall) (Nat.le_succ k')
    · have := hCase a b ca cb ha0 hab hbab hltab pAW pOr pA pB pAB; omega

#print axioms aux06_lower
#print axioms b0_lower
#print axioms leaf1_lower
#print axioms s7_lower
#print axioms s8_lower

end BeyondStrassen.O05AuxLower


