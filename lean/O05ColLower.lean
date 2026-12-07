import O05ColCheck1
import O05ColCheck2
import O05ColCheck3
import O05ColCheck4
import O05AuxLower
import SingleColOracleLower
import SharedRowColBatchLower

/-! Pure-kernel Lean 4 lower bound for the `O05` linear difference space
    `L = span(I, E12)` (`{Δ : c = 0 ∧ a = d}`), proving exact unrestricted
    multiplicative complexity `8` for `(A x, A' y)` across all 9 spaces in the `O05` orbit.

    Zero `sorry`, zero `native_decide`, standard axioms only. -/
namespace BeyondStrassen.O05ColLower

open BeyondStrassen.SharedTraceColCert
open BeyondStrassen.SharedTraceColCheck
open BeyondStrassen.PolarOracleEngine
open BeyondStrassen.O05ColCert
open BeyondStrassen.O05ColCheck
open BeyondStrassen.O05AuxCert
open BeyondStrassen.O05AuxCheck
open BeyondStrassen.O05AuxLower
open BeyondStrassen.SingleColOracleLower
open BeyondStrassen.SharedRowColBatchLower
open BeyondStrassen.Restriction
open PrivateVariables
open BeyondStrassen

/-! ### 1. Target Family `o05F` and Polar Identity -/

/-- Canonical 10-variable target `o05F` for `O05` (`Δ = α I ⊕ β E12`) on
    `(0:a, 1:b, 2:c, 3:d, 4:α, 5:β, 6:x0, 7:x1, 8:y0, 9:y1)`:
    `(a x0 ⊕ b x1, c x0 ⊕ d x1, (a ⊕ α) y0 ⊕ (b ⊕ β) y1, c y0 ⊕ (d ⊕ α) y1)`. -/
def o05F : Fin 4 → Signal (Vec 10)
  | ⟨0, _⟩ => fun z => xor (z 0 && z 6) (z 1 && z 7)
  | ⟨1, _⟩ => fun z => xor (z 2 && z 6) (z 3 && z 7)
  | ⟨2, _⟩ => fun z => xor (xor (z 0) (z 4) && z 8) (xor (z 1) (z 5) && z 9)
  | ⟨3, _⟩ => fun z => xor (z 2 && z 8) (xor (z 3) (z 4) && z 9)

private theorem comb4_1 {α : Type} (F : Fin 4 → Signal α) : comb4 F 1 = F 0 :=
  funext fun x => by simp [comb4, b0, b1, b2, b3]

private theorem comb4_2 {α : Type} (F : Fin 4 → Signal α) : comb4 F 2 = F 1 :=
  funext fun x => by simp [comb4, b0, b1, b2, b3]

private theorem comb4_4 {α : Type} (F : Fin 4 → Signal α) : comb4 F 4 = F 2 :=
  funext fun x => by simp [comb4, b0, b1, b2, b3]

private theorem comb4_8 {α : Type} (F : Fin 4 → Signal α) : comb4 F 8 = F 3 :=
  funext fun x => by simp [comb4, b0, b1, b2, b3]

private theorem lastCoeff {X : Type} {B : Family X} {g f : Signal X}
    (hf : Restriction.Aff (addWire B g) f) :
    ∃ (a : Bool) (b : Signal X), Restriction.Aff B b ∧ f = fun x => xor (if a then g x else false) (b x) := by
  obtain ⟨a, b, hb, heq⟩ := lastCoefficient hf
  refine ⟨a, b, hb, funext fun x => ?_⟩
  have h := congrFun heq x
  simp only [plus, scale] at h
  rw [h]; cases a <;> cases g x <;> cases b x <;> rfl

private theorem program_image_id {X : Type} {k : Nat} {C T : Family X}
    (p : Restriction.Program k C (image id T)) : Restriction.Program k C T :=
  decode p (fun f hf => .base f ⟨f, hf, rfl⟩)

private theorem affPull' {X Y : Type} {B : Family X} {C : Family Y} {f : Signal X}
    (hf : Restriction.Aff B f) (i : Y → X)
    (hB : ∀ g, B g → Restriction.Aff C (Restriction.pull i g)) :
    Restriction.Aff C (Restriction.pull i f) :=
  affPull (i := i) hB hf

private theorem bit11_eq_div_mod (x i : Nat) (hi : i < 11) : bit11 x i = ((x / 2 ^ i) % 2 == 1) := by
  match i with
  | 0 => simp [bit11, b0]
  | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl
  | _ + 11 => omega

theorem o05Pol_wf : Pol4WF 10 o05Pol := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
  · intro r hr; simp [o05Pol] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem o05F_hasPolar4 : HasPolar4 10 o05Pol o05F := by
  intro b x y
  rcases b with ⟨bv, hbv⟩
  have hfin : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  have hd : ∀ (r : Nat) (z : Vec 10), dotVec 10 r z =
      xor (b0 r && z 0) (xor (b1 r && z 1) (xor (b2 r && z 2) (xor (b3 r && z 3)
        (xor (b4 r && z 4) (xor (b5 r && z 5) (xor (b6 r && z 6) (xor (b7 r && z 7)
          (xor (b8 r && z 8) (b9 r && z 9))))))))) := fun r z => by
    unfold dotVec; rw [hfin]; simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]; rfl
  have h2 : ∀ a1 b1 a2 b2 c1 d1 c2 d2 : Bool,
      xor (xor (xor (xor a1 a2 && xor b1 b2) (xor c1 c2 && xor d1 d2)) (xor (a1 && b1) (c1 && d1)))
          (xor (a2 && b2) (c2 && d2)) =
      xor (xor (a1 && b2) (b1 && a2)) (xor (c1 && d2) (d1 && c2)) := by decide
  have h4p : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor (xor p r) q) s := by decide
  match bv with
  | 0 =>
    change xor (xor (o05F 0 (xorVec x y)) (o05F 0 x)) (xor (o05F 0 y) (o05F 0 (zeroVec 10))) = polEval 10 o05Pol 1 x y
    simp only [o05F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, o05Pol, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    rw [h2 (x 0) (x 6) (y 0) (y 6) (x 1) (x 7) (y 1) (y 7)]; exact h4p _ _ _ _
  | 1 =>
    change xor (xor (o05F 1 (xorVec x y)) (o05F 1 x)) (xor (o05F 1 y) (o05F 1 (zeroVec 10))) = polEval 10 o05Pol 2 x y
    simp only [o05F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, o05Pol, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    rw [h2 (x 2) (x 6) (y 2) (y 6) (x 3) (x 7) (y 3) (y 7)]; exact h4p _ _ _ _
  | 2 =>
    change xor (xor (o05F 2 (xorVec x y)) (o05F 2 x)) (xor (o05F 2 y) (o05F 2 (zeroVec 10))) = polEval 10 o05Pol 4 x y
    simp only [o05F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, o05Pol, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    have hx04 : xor (xor (x 0) (y 0)) (xor (x 4) (y 4)) = xor (xor (x 0) (x 4)) (xor (y 0) (y 4)) := by
      cases x 0 <;> cases y 0 <;> cases x 4 <;> cases y 4 <;> rfl
    have hx15 : xor (xor (x 1) (y 1)) (xor (x 5) (y 5)) = xor (xor (x 1) (x 5)) (xor (y 1) (y 5)) := by
      cases x 1 <;> cases y 1 <;> cases x 5 <;> cases y 5 <;> rfl
    rw [hx04, hx15, h2 (xor (x 0) (x 4)) (x 8) (xor (y 0) (y 4)) (y 8) (xor (x 1) (x 5)) (x 9) (xor (y 1) (y 5)) (y 9)]
    have h1 : ∀ a b u : Bool, (xor a b && u) = xor (a && u) (b && u) := by decide
    have h6 : ∀ p1 p2 p3 p4 p5 p6 : Bool,
        xor (xor (xor p1 p3) p5) (xor (xor p2 p4) p6) =
        xor (xor (xor (xor (xor p1 p2) p3) p4) p5) p6 := by decide
    rw [h1 (x 0) (x 4) (y 8), h1 (x 1) (x 5) (y 9)]; exact h6 _ _ _ _ _ _
  | 3 =>
    change xor (xor (o05F 3 (xorVec x y)) (o05F 3 x)) (xor (o05F 3 y) (o05F 3 (zeroVec 10))) = polEval 10 o05Pol 8 x y
    simp only [o05F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, o05Pol, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
      Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    have hx34 : xor (xor (x 3) (y 3)) (xor (x 4) (y 4)) = xor (xor (x 3) (x 4)) (xor (y 3) (y 4)) := by
      cases x 3 <;> cases y 3 <;> cases x 4 <;> cases y 4 <;> rfl
    rw [hx34, h2 (x 2) (x 8) (y 2) (y 8) (xor (x 3) (x 4)) (x 9) (xor (y 3) (y 4)) (y 9)]
    have h1 : ∀ a b u : Bool, (xor a b && u) = xor (a && u) (b && u) := by decide
    have h5 : ∀ p1 p2 p3 p4 p5 : Bool,
        xor (xor p1 p4) (xor (xor p2 p3) p5) = xor (xor (xor (xor p1 p2) p3) p4) p5 := by decide
    rw [h1 (x 3) (x 4) (y 9)]; exact h5 _ _ _ _ _
  | _ + 4 => omega

/-! ### 2. Bit / Matrix / Lift / Restriction Helpers (10-var) -/

private theorem actMat_lt_pow2_10 (B : List Nat) (hB : ∀ r ∈ B, r < pow2 10) (w : Nat) :
    actMat B w < pow2 10 := by
  have haux : ∀ i rs x0 x1 x2 x3 x4 x5 x6 x7 x8 x9,
      (∀ r ∈ rs, r < pow2 10) →
      actMatAux w i rs x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 false < pow2 10 := by
    intro i rs; induction rs generalizing i with
    | nil =>
      intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 _
      simp only [actMatAux, pack11, pow2]
      have h1 : ∀ (b : Bool) (c : Nat), (if b then c else 0) ≤ c := fun b c => by cases b <;> simp
      have := h1 x0 1; have := h1 x1 2; have := h1 x2 4; have := h1 x3 8
      have := h1 x4 16; have := h1 x5 32; have := h1 x6 64; have := h1 x7 128
      have := h1 x8 256; have := h1 x9 512
      simp; omega
    | cons r rs ih =>
      intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 hbd
      have hr : r < pow2 10 := hbd r (.head _)
      have hb10 : b10 r = false := bit11_eq_false_of_lt_pow2 10 r 10 (by omega) hr (Nat.le_refl 10)
      simp only [actMatAux]
      split
      · simp only [hb10, Bool.xor_false]
        exact ih (i + 1) _ _ _ _ _ _ _ _ _ _ (fun r' hr' => hbd r' (.tail _ hr'))
      · exact ih (i + 1) _ _ _ _ _ _ _ _ _ _ (fun r' hr' => hbd r' (.tail _ hr'))
  exact haux 0 B false false false false false false false false false false hB

private theorem getRow_map_actMat (A B : List Nat) (i : Nat) (hi : i < A.length) :
    getRow i (A.map (actMat B)) = actMat B (getRow i A) := by
  induction A generalizing i with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

private theorem matApplyVec_compose10 (A B : List Nat) (hAlen : A.length = 10)
    (hBlen : B.length = 10) (hBbd : ∀ r ∈ B, r < pow2 10) (x : Vec 10) :
    matApplyVec 10 (A.map (actMat B)) x = matApplyVec 10 A (matApplyVec 10 B x) := by
  funext i; unfold matApplyVec
  rw [getRow_map_actMat A B i.val (by omega)]
  exact (dotVec_matApplyVec 10 (by omega) B (getRow i.val A) x hBlen hBbd).symm

private theorem actMat_compose10 (A B : List Nat) (hAlen : A.length = 10) (hAbd : ∀ r ∈ A, r < pow2 10)
    (hBlen : B.length = 10) (hBbd : ∀ r ∈ B, r < pow2 10) (w : Nat) :
    actMat (A.map (actMat B)) w = actMat B (actMat A w) := by
  have hlt1 : actMat (A.map (actMat B)) w < 2048 :=
    Nat.lt_of_lt_of_le (actMat_lt_pow2_10 _ (fun r hr => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr; exact actMat_lt_pow2_10 B hBbd a) w) (by decide)
  have hlt2 : actMat B (actMat A w) < 2048 :=
    Nat.lt_of_lt_of_le (actMat_lt_pow2_10 B hBbd (actMat A w)) (by decide)
  apply eq_of_bit11_eq _ _ hlt1 hlt2
  intro j hj
  by_cases hj10 : j < 10
  · have h1 := dotVec_matApplyVec 10 (by omega) (A.map (actMat B)) w (basisVec 10 ⟨j, hj10⟩)
      (by simp [hAlen]) (fun r hr => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr; exact actMat_lt_pow2_10 B hBbd a)
    have h2 := dotVec_matApplyVec 10 (by omega) A w (matApplyVec 10 B (basisVec 10 ⟨j, hj10⟩)) hAlen hAbd
    have h3 := dotVec_matApplyVec 10 (by omega) B (actMat A w) (basisVec 10 ⟨j, hj10⟩) hBlen hBbd
    rw [matApplyVec_compose10 A B hAlen hBlen hBbd, h2, h3] at h1
    simpa only [dotVec_basisVec] using h1.symm
  · have h10 : j = 10 := by omega
    subst h10
    have ha := bit11_eq_false_of_lt_pow2 10 (actMat (A.map (actMat B)) w) 10 (by omega)
      (actMat_lt_pow2_10 _ (fun r hr => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr; exact actMat_lt_pow2_10 B hBbd a) w) (Nat.le_refl 10)
    have hb := bit11_eq_false_of_lt_pow2 10 (actMat B (actMat A w)) 10 (by omega)
      (actMat_lt_pow2_10 B hBbd (actMat A w)) (Nat.le_refl 10)
    rw [ha, hb]

private theorem actMat_xor11_10 (B : List Nat) (hBlen : B.length = 10) (hBbd : ∀ r ∈ B, r < pow2 10) (u v : Nat) :
    actMat B (xor11 u v) = xor11 (actMat B u) (actMat B v) := by
  have h1 : actMat B (xor11 u v) < pow2 10 := actMat_lt_pow2_10 B hBbd _
  have h2 : xor11 (actMat B u) (actMat B v) < pow2 10 :=
    xor11_lt_pow2 10 _ _ (by omega) (actMat_lt_pow2_10 B hBbd u) (actMat_lt_pow2_10 B hBbd v)
  apply eq_of_bit11_eq _ _ (Nat.lt_of_lt_of_le h1 (by decide)) (Nat.lt_of_lt_of_le h2 (by decide))
  intro j hj
  by_cases hj10 : j < 10
  · have hu := dotVec_matApplyVec 10 (by omega) B u (basisVec 10 ⟨j, hj10⟩) hBlen hBbd
    have hv := dotVec_matApplyVec 10 (by omega) B v (basisVec 10 ⟨j, hj10⟩) hBlen hBbd
    have huv := dotVec_matApplyVec 10 (by omega) B (xor11 u v) (basisVec 10 ⟨j, hj10⟩) hBlen hBbd
    rw [dotVec_xor11_left 10 (by omega) u v] at huv
    rw [hu, hv] at huv
    rw [bit11_xor11 _ _ j hj]
    simpa only [dotVec_basisVec] using huv.symm
  · have h10 : j = 10 := by omega
    subst h10
    rw [bit11_eq_false_of_lt_pow2 10 _ 10 (by omega) h1 (Nat.le_refl 10),
        bit11_eq_false_of_lt_pow2 10 _ 10 (by omega) h2 (Nat.le_refl 10)]

private theorem inSpan2_mem {a b x : Nat} (h : inSpan2 a b x = true) :
    x = a ∨ x = b ∨ x = xor11 a b := by
  simp only [inSpan2, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h1 | h2) | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

private theorem inSpan3_mem {a b c x : Nat} (h : inSpan3 a b c x = true) :
    x = a ∨ x = b ∨ x = xor11 a b ∨ x = c ∨ x = xor11 a c ∨ x = xor11 b c ∨ x = xor11 (xor11 a b) c := by
  simp only [inSpan3, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))

private theorem restrictVecEmb_dropCoord (n w : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n)
    (c : Bool) (x : Vec n) (hdot : dotVec n w x = c) :
    restrictVecEmb n w c (dropCoord n (ctz11 w) x) = x := by
  have ⟨hp_lt, hp_bit⟩ := bit11_ctz11 n w hn h0 hw
  let p := ctz11 w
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

private theorem liftFormAux_spec (piv f : Nat) :
    ∀ (rem i ci acc : Nat), i + rem ≤ 11 → acc < pow2 i →
      liftFormAux piv f rem i ci acc < pow2 (i + rem) ∧
      ∀ k < 11, bit11 (liftFormAux piv f rem i ci acc) k =
        if k < i then bit11 acc k
        else if k < i + rem then
          if k = piv then false
          else bit11 f (if k < piv then ci + (k - i) else ci + (k - i) - (if i ≤ piv then 1 else 0))
        else false := by
  intro rem; induction rem with
  | zero =>
    intro i ci acc hi hacc
    refine ⟨hacc, fun k hk => ?_⟩
    simp only [liftFormAux, Nat.add_zero]
    by_cases hki : k < i
    · simp [hki]
    · simp only [hki, ↓reduceIte]
      exact bit11_eq_false_of_lt_pow2 i acc k hi hacc (by omega)
  | succ rem ih =>
    intro i ci acc hi hacc
    simp only [liftFormAux]
    by_cases hip : i = piv
    · have hbeq : (i == piv) = true := beq_iff_eq.mpr hip
      simp only [hbeq, ↓reduceIte]
      have hp1 : acc < pow2 (i + 1) := by
        rw [PolarOracleEngine.pow2_eq, Nat.pow_succ]; rw [PolarOracleEngine.pow2_eq] at hacc; omega
      obtain ⟨hlt, hbit⟩ := ih (i + 1) ci acc (by omega) hp1
      refine ⟨by rwa [show i + 1 + rem = i + (rem + 1) by omega] at hlt, fun k hk => ?_⟩
      rw [hbit k hk]
      by_cases hki : k < i
      · have hki1 : k < i + 1 := by omega
        simp [hki, hki1]
      · by_cases hkeq : k = i
        · subst hkeq
          have hki1 : k < k + 1 := by omega
          have hklt : k < k + (rem + 1) := by omega
          rw [ite_eq_left hki1, ite_eq_right hki, ite_eq_left hklt, ite_eq_left hip]
          exact bit11_eq_false_of_lt_pow2 k acc k (by omega) hacc (Nat.le_refl k)
        · have hnk1 : ¬ (k < i + 1) := by omega
          have hne_piv : k ≠ piv := by omega
          have hkp : ¬ (k < piv) := by omega
          have hle_p : i ≤ piv := by omega
          have hle_p1 : ¬ (i + 1 ≤ piv) := by omega
          have heq1 : i + 1 + rem = i + (rem + 1) := by omega
          have heq2 : ci + (k - (i + 1)) - 0 = ci + (k - i) - 1 := by omega
          simp only [hki, hnk1, heq1, hne_piv, hkp, hle_p, hle_p1, ↓reduceIte, heq2]
    · have hbeq : (i == piv) = false := beq_false_of_ne hip
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      let acc' := if bit11 f ci then acc + pow2 i else acc
      have hacc'_lt : acc' < pow2 (i + 1) := by
        dsimp only [acc']
        simp only [PolarOracleEngine.pow2_eq, Nat.pow_succ] at hacc ⊢
        split <;> omega
      obtain ⟨hlt, hbit⟩ := ih (i + 1) (ci + 1) acc' (by omega) hacc'_lt
      refine ⟨by rwa [show i + 1 + rem = i + (rem + 1) by omega] at hlt, fun k hk => ?_⟩
      rw [hbit k hk]
      have hbit_acc' : ∀ j < 11, bit11 acc' j = if j = i then bit11 f ci else bit11 acc j := by
        intro j hj
        dsimp only [acc']
        cases hb : bit11 f ci with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hji : j = i
          · subst hji; rw [ite_eq_left rfl]; exact bit11_eq_false_of_lt_pow2 j acc j (by omega) hacc (Nat.le_refl j)
          · rw [ite_eq_right hji]
        | true =>
          simp only [↓reduceIte]
          rw [bit11_eq_div_mod _ j hj, bit11_eq_div_mod acc j hj]
          by_cases hji : j = i
          · subst hji; rw [ite_eq_left rfl]
            rw [PolarOracleEngine.pow2_eq] at hacc ⊢
            have h1 : (acc + 2 ^ j) / 2 ^ j = 1 := by
              rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hacc]
            rw [h1]; rfl
          · rw [ite_eq_right hji]
            by_cases hjlt : j < i
            · rw [PolarOracleEngine.pow2_eq]
              have hd : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
              have hd2 : 2 ^ (i - j) = 2 * 2 ^ (i - j - 1) := by
                rw [← Nat.pow_succ']; congr 1; omega
              rw [hd, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), hd2]
              have : (acc / 2 ^ j + 2 * 2 ^ (i - j - 1)) % 2 = (acc / 2 ^ j) % 2 := by omega
              rw [this]
            · rw [PolarOracleEngine.pow2_eq] at hacc ⊢
              have hle : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
              have hlt' : acc + 2 ^ i < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
              have hle2 : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
              rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
      by_cases hki : k < i
      · have hki1 : k < i + 1 := by omega
        have hkne : k ≠ i := by omega
        simp only [hki, hki1, ↓reduceIte, hbit_acc' k hk, hkne]
      · by_cases hkeq : k = i
        · subst hkeq
          have hki1 : k < k + 1 := by omega
          have hklt : k < k + (rem + 1) := by omega
          simp only [hki, hki1, hklt, hip, ↓reduceIte, hbit_acc' k hk, Nat.sub_self, Nat.add_zero]
          by_cases hkp : k < piv
          · simp [hkp]
          · have hnp : ¬ (k ≤ piv) := by omega
            simp [hkp, hnp]
        · have hnk1 : ¬ (k < i + 1) := by omega
          have heq1 : i + 1 + rem = i + (rem + 1) := by omega
          simp only [hki, hnk1, heq1, ↓reduceIte]
          by_cases hkr : k < i + (rem + 1)
          · simp only [hkr, ↓reduceIte]
            by_cases hkp : k = piv
            · simp [hkp]
            · simp only [hkp, ↓reduceIte]
              congr 1
              by_cases hltp : k < piv
              · simp only [hltp, ↓reduceIte]; omega
              · simp only [hltp, ↓reduceIte]
                by_cases hip' : i ≤ piv
                · have hip1 : i + 1 ≤ piv := by omega
                  simp only [hip', hip1, ↓reduceIte]; omega
                · have hip1 : ¬ (i + 1 ≤ piv) := by omega
                  simp only [hip', hip1, ↓reduceIte]; omega
          · simp [hkr]

private theorem liftForm_lt (n w f : Nat) (hn : n ≤ 11) : liftForm n w f < pow2 n := by
  have := (liftFormAux_spec (ctz11 w) f n 0 0 0 (by omega) (by simp [pow2])).1
  simpa [liftForm] using this

private theorem dotVec_liftForm_restrict (n w f : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n)
    (c : Bool) (y : Vec (n - 1)) :
    dotVec n (liftForm n w f) (restrictVecEmb n w c y) = dotVec (n - 1) f y := by
  have ⟨hp_lt, _⟩ := bit11_ctz11 n w hn h0 hw
  have hspec := (liftFormAux_spec (ctz11 w) f n 0 0 0 (by omega) (by simp [pow2])).2
  have hbit_lift : ∀ k < n, bit11 (liftForm n w f) k =
      if k = ctz11 w then false else bit11 f (if k < ctz11 w then k else k - 1) := by
    intro k hk
    have h := hspec k (by omega)
    have hnot0 : ¬ (k < 0) := by omega
    have h0p : 0 ≤ ctz11 w := Nat.zero_le _
    simpa [liftForm, hnot0, hk, h0p] using h
  have hrf : restrictForm n w (liftForm n w f) = f % pow2 (n - 1) := by
    have hlt1 := restrictForm_lt n w (liftForm n w f) hn h0 hw
    have hlt2 : f % pow2 (n - 1) < pow2 (n - 1) := Nat.mod_lt f (by rw [PolarOracleEngine.pow2_eq]; exact Nat.two_pow_pos _)
    have hp_le : pow2 (n - 1) ≤ 2048 := by
      rw [PolarOracleEngine.pow2_eq]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : n - 1 ≤ 11)) (by decide)
    apply eq_of_bit11_eq _ _ (Nat.lt_of_lt_of_le hlt1 hp_le) (Nat.lt_of_lt_of_le hlt2 hp_le)
    intro i hi
    by_cases hi' : i < n - 1
    · rw [restrictForm_bit n w (liftForm n w f) hn h0 hw ⟨i, hi'⟩]
      dsimp only
      have hidx_lt : (if i < ctz11 w then i else i + 1) < n := by split <;> omega
      have hidx_ne : (if i < ctz11 w then i else i + 1) ≠ ctz11 w := by split <;> omega
      rw [hbit_lift _ hidx_lt, ite_eq_right hidx_ne, hbit_lift (ctz11 w) hp_lt, ite_eq_left rfl, Bool.false_and, Bool.xor_false]
      have hback : (if (if i < ctz11 w then i else i + 1) < ctz11 w then (if i < ctz11 w then i else i + 1)
                    else (if i < ctz11 w then i else i + 1) - 1) = i := by
        by_cases hlt : i < ctz11 w
        · simp [hlt]
        · have hnot : ¬ (i + 1 < ctz11 w) := by omega
          simp [hlt, hnot]
      rw [hback]
      rw [bit11_eq_div_mod f i hi, bit11_eq_div_mod (f % pow2 (n - 1)) i hi]
      have hd : pow2 (n - 1) = 2 ^ i * (2 * 2 ^ (n - 1 - i - 1)) := by
        rw [PolarOracleEngine.pow2_eq, ← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      have hm : (f % pow2 (n - 1)) / 2 ^ i % 2 = (f / 2 ^ i) % 2 := by
        have hmul : pow2 (n - 1) * (f / pow2 (n - 1)) = 2 ^ i * (2 * (2 ^ (n - 1 - i - 1) * (f / pow2 (n - 1)))) := by
          rw [hd, Nat.mul_assoc, Nat.mul_assoc]
        have h1 : f = f % pow2 (n - 1) + 2 ^ i * (2 * (2 ^ (n - 1 - i - 1) * (f / pow2 (n - 1)))) := by
          rw [← hmul]; exact (Nat.mod_add_div f (pow2 (n - 1))).symm
        have h2 : f / 2 ^ i = (f % pow2 (n - 1)) / 2 ^ i + 2 * (2 ^ (n - 1 - i - 1) * (f / pow2 (n - 1))) := by
          conv => lhs; rw [h1]
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
        rw [h2]; omega
      rw [hm]
    · rw [bit11_eq_false_of_lt_pow2 (n - 1) _ i (by omega) hlt1 (by omega),
          bit11_eq_false_of_lt_pow2 (n - 1) _ i (by omega) hlt2 (by omega)]
  have hpull := dotVec_pull_restrictVecEmb n w (liftForm n w f) hn h0 hw c y
  rw [hbit_lift (ctz11 w) hp_lt, ite_eq_left rfl, Bool.false_and, Bool.false_xor, hrf] at hpull
  rw [hpull]
  unfold dotVec
  have hfeq : ∀ i : Fin (n - 1), bit11 (f % pow2 (n - 1)) i.val = bit11 f i.val := fun i => by
    have hi := i.isLt
    rw [bit11_eq_div_mod (f % pow2 (n - 1)) i.val (by omega), bit11_eq_div_mod f i.val (by omega)]
    have hd : pow2 (n - 1) = 2 ^ i.val * (2 * 2 ^ (n - 1 - i.val - 1)) := by
      rw [PolarOracleEngine.pow2_eq, ← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    have hm : (f % pow2 (n - 1)) / 2 ^ i.val % 2 = (f / 2 ^ i.val) % 2 := by
      have hmul : pow2 (n - 1) * (f / pow2 (n - 1)) = 2 ^ i.val * (2 * (2 ^ (n - 1 - i.val - 1) * (f / pow2 (n - 1)))) := by
        rw [hd, Nat.mul_assoc, Nat.mul_assoc]
      have h1 : f = f % pow2 (n - 1) + 2 ^ i.val * (2 * (2 ^ (n - 1 - i.val - 1) * (f / pow2 (n - 1)))) := by
        rw [← hmul]; exact (Nat.mod_add_div f (pow2 (n - 1))).symm
      have h2 : f / 2 ^ i.val = (f % pow2 (n - 1)) / 2 ^ i.val + 2 * (2 ^ (n - 1 - i.val - 1) * (f / pow2 (n - 1))) := by
        conv => lhs; rw [h1]
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.val)]
      rw [h2]; omega
    rw [hm]
  exact congrFun (congrFun (congrArg List.foldr (by funext i acc; rw [hfeq i])) false) (List.finRange (n - 1))

private theorem restrictForm_liftForm (n w f : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n)
    (hf : f < pow2 (n - 1)) : restrictForm n w (liftForm n w f) = f := by
  have hlt1 := restrictForm_lt n w (liftForm n w f) hn h0 hw
  have hp_le : pow2 (n - 1) ≤ 2048 := by
    rw [PolarOracleEngine.pow2_eq]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : n - 1 ≤ 11)) (by decide)
  apply eq_of_bit11_eq _ _ (Nat.lt_of_lt_of_le hlt1 hp_le) (Nat.lt_of_lt_of_le hf hp_le)
  intro j hj
  by_cases hj' : j < n - 1
  · have h1 := dotVec_liftForm_restrict n w f hn h0 hw false (basisVec (n - 1) ⟨j, hj'⟩)
    have h2 := dotVec_pull_restrictVecEmb n w (liftForm n w f) hn h0 hw false (basisVec (n - 1) ⟨j, hj'⟩)
    rw [Bool.and_false, Bool.false_xor] at h2
    rw [h2, dotVec_basisVec, dotVec_basisVec] at h1
    exact h1
  · rw [bit11_eq_false_of_lt_pow2 (n - 1) _ j (by omega) hlt1 (by omega),
        bit11_eq_false_of_lt_pow2 (n - 1) _ j (by omega) hf (by omega)]

private theorem liftForm_pos_of_pos (n w f : Nat) (hn : n ≤ 11) (h0 : 0 < w) (hw : w < pow2 n)
    (hf0 : 0 < f) (hf : f < pow2 (n - 1)) : 0 < liftForm n w f :=
  Classical.byContradiction fun h => by
    have hzero : liftForm n w f = 0 := by omega
    have hrf := restrictForm_liftForm n w f hn h0 hw hf
    rw [hzero] at hrf
    have hrf0 : restrictForm n w 0 = 0 := by
      have hlt := restrictForm_lt n w 0 hn h0 hw
      have hp_le : pow2 (n - 1) ≤ 2048 := by
        rw [PolarOracleEngine.pow2_eq]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : n - 1 ≤ 11)) (by decide)
      apply eq_of_bit11_eq _ _ (Nat.lt_of_lt_of_le hlt hp_le) (by decide)
      intro j hj
      have hbit0 : ∀ k < 11, bit11 0 k = false := fun k hk => by match k with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
      rw [hbit0 j hj]
      by_cases hj' : j < n - 1
      · rw [restrictForm_bit n w 0 hn h0 hw ⟨j, hj'⟩]
        dsimp only
        have ⟨hp_lt, _⟩ := bit11_ctz11 n w hn h0 hw
        rw [hbit0 _ (by split <;> omega), hbit0 _ (by omega)]; rfl
      · exact bit11_eq_false_of_lt_pow2 (n - 1) _ j (by omega) hlt (by omega)
    omega

private theorem idRows10_vec (x : Vec 10) : matApplyVec 10 idRows10 x = x := by
  have hbit : ∀ i j : Fin 10, bit11 (getRow i.val idRows10) j.val = (i == j) := by decide
  funext i; unfold matApplyVec
  have hfin : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  unfold dotVec; rw [hfin]; simp only [List.foldr_cons, List.foldr_nil, hbit]
  rcases i with ⟨iv, hiv⟩; match iv with | 0|1|2|3|4|5|6|7|8|9 => simp | _+10 => omega

/-! ### 3. Symmetry Group Soundness & D1 / D2 / D3 / Oracle Transport -/

/-- Every symmetry node `sid < 256` preserves `o05Pol` (hence `o05F` up to affine terms)
    AND stabilizes the `s`-plane `span(4, 9)`. -/
private theorem sym_sound (sid : Nat) (hsid : sid < numUsedSyms) :
    let M := (getSym sid).rows
    M.length = 10 ∧ (∀ r ∈ M, r < pow2 10) ∧
    (inSpan2 4 9 (actMat M 4) = true ∧ inSpan2 4 9 (actMat M 9) = true ∧
      actMat M 4 ≠ actMat M 9) ∧
    (∀ o : Fin 4, Restriction.Aff (fun h => rawInputs 10 h ∨ image (matApplyVec 10 M) (outFam o05F [1, 2, 4, 8]) h) (o05F o)) := by
  have hstrong : ∀ N, ∀ i < N, i < numUsedSyms →
      let M := (getSym i).rows
      M.length = 10 ∧ (∀ r ∈ M, r < pow2 10) ∧
      (inSpan2 4 9 (actMat M 4) = true ∧ inSpan2 4 9 (actMat M 9) = true ∧ actMat M 4 ≠ actMat M 9) ∧
      (∃ G : Fin 4 → Signal (Vec 10), HasPolar4 10 o05Pol G ∧
        ∀ o : Fin 4, Restriction.Aff (image (matApplyVec 10 M) (outFam o05F [1, 2, 4, 8])) (G o)) := by
    intro N; induction N with
    | zero => intro _ h; omega
    | succ N ih =>
      intro i hi hlt
      have hnode := allSyms_ok i hlt
      unfold checkSymNode at hnode
      by_cases hi0 : i = 0
      · subst hi0
        simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hnode
        rw [hnode]
        have hbd : ∀ r ∈ idRows10, r < pow2 10 := by decide
        have hsp : inSpan2 4 9 (actMat idRows10 4) = true ∧ inSpan2 4 9 (actMat idRows10 9) = true ∧
            actMat idRows10 4 ≠ actMat idRows10 9 := by decide
        refine ⟨rfl, hbd, hsp, ⟨o05F, o05F_hasPolar4, fun o => ?_⟩⟩
        have hcomb : o05F o = Restriction.pull (matApplyVec 10 idRows10) (comb4 o05F (pow2 o.val)) := by
          funext x; simp only [Restriction.pull, idRows10_vec]
          rcases o with ⟨ov, hov⟩; match ov with | 0|1|2|3 => simp [comb4, pow2, b0, b1, b2, b3] | _+4 => omega
        have hmem : pow2 o.val ∈ ([1, 2, 4, 8] : List Nat) := by
          rcases o with ⟨ov, hov⟩; match ov with | 0|1|2|3 => simp [pow2] | _+4 => omega
        exact .base _ ⟨comb4 o05F (pow2 o.val), ⟨pow2 o.val, hmem, rfl⟩, hcomb⟩
      · have hne : (i == 0) = false := beq_false_of_ne hi0
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnode
        obtain ⟨⟨hp_lt, hg_lt⟩, hrows⟩ := hnode
        obtain ⟨hPlen, hPbd, ⟨hPa, hPb, hPne⟩, ⟨Gp, hGp_pol, hGp_aff⟩⟩ := ih (getSym i).parent (by omega) (by omega)
        have hGchk := allGens_ok (getSym i).genIdx hg_lt
        simp only [checkGenSPlane, Bool.and_eq_true, bne_iff_ne] at hGchk
        obtain ⟨hGpol, ⟨hGa, hGb⟩, hGne⟩ := hGchk
        have hGpol' := hGpol
        simp only [checkPolSym, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hGpol'
        have hGlen : (getGen (getSym i).genIdx).rows.length = 10 := hGpol'.1.1.1.1.1
        have hGbd : ∀ r ∈ (getGen (getSym i).genIdx).rows, r < pow2 10 := hGpol'.1.1.1.1.2
        let A := (getSym (getSym i).parent).rows
        let B := (getGen (getSym i).genIdx).rows
        have hMlen : (getSym i).rows.length = 10 := by rw [hrows, List.length_map, hPlen]
        have hMbd : ∀ r ∈ (getSym i).rows, r < pow2 10 := by
          rw [hrows]; intro r hr; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr; exact actMat_lt_pow2_10 B hGbd a
        have hBsp : ∀ x, inSpan2 4 9 x = true → inSpan2 4 9 (actMat B x) = true := fun x hx => by
          rcases inSpan2_mem hx with rfl | rfl | rfl
          · exact hGa
          · exact hGb
          · rw [actMat_xor11_10 B hGlen hGbd 4 9]
            rcases inSpan2_mem hGa with ha | ha | ha <;> rcases inSpan2_mem hGb with hb | hb | hb <;>
              (rw [ha, hb] at hGne ⊢; first | exact absurd rfl hGne | decide)
        have hB_inj : ∀ x y, inSpan2 4 9 x = true → inSpan2 4 9 y = true → x ≠ y → actMat B x ≠ actMat B y := fun x y hx hy hxy => by
          rcases inSpan2_mem hx with rfl | rfl | rfl <;> rcases inSpan2_mem hy with rfl | rfl | rfl <;>
            try (exact absurd rfl hxy)
          · exact hGne
          · intro heq; rw [actMat_xor11_10 B hGlen hGbd 4 9] at heq
            rcases inSpan2_mem hGa with ha | ha | ha <;> rcases inSpan2_mem hGb with hb | hb | hb <;>
              (rw [ha, hb] at hGne heq; first | exact absurd rfl hGne | cases heq)
          · exact Ne.symm hGne
          · intro heq; rw [actMat_xor11_10 B hGlen hGbd 4 9] at heq
            rcases inSpan2_mem hGa with ha | ha | ha <;> rcases inSpan2_mem hGb with hb | hb | hb <;>
              (rw [ha, hb] at hGne heq; first | exact absurd rfl hGne | cases heq)
          · intro heq; rw [actMat_xor11_10 B hGlen hGbd 4 9] at heq
            rcases inSpan2_mem hGa with ha | ha | ha <;> rcases inSpan2_mem hGb with hb | hb | hb <;>
              (rw [ha, hb] at hGne heq; first | exact absurd rfl hGne | cases heq)
          · intro heq; rw [actMat_xor11_10 B hGlen hGbd 4 9] at heq
            rcases inSpan2_mem hGa with ha | ha | ha <;> rcases inSpan2_mem hGb with hb | hb | hb <;>
              (rw [ha, hb] at hGne heq; first | exact absurd rfl hGne | cases heq)
        have hMsp : inSpan2 4 9 (actMat (getSym i).rows 4) = true ∧
            inSpan2 4 9 (actMat (getSym i).rows 9) = true ∧
            actMat (getSym i).rows 4 ≠ actMat (getSym i).rows 9 := by
          rw [hrows, actMat_compose10 A B hPlen hPbd hGlen hGbd 4, actMat_compose10 A B hPlen hPbd hGlen hGbd 9]
          exact ⟨hBsp _ hPa, hBsp _ hPb, hB_inj _ _ hPa hPb hPne⟩
        let G : Fin 4 → Signal (Vec 10) := fun o x =>
          let g := getGen (getSym i).genIdx
          let m := match o.val with | 0 => g.m0 | 1 => g.m1 | 2 => g.m2 | _ => g.m3
          comb4 Gp m (matApplyVec 10 B x)
        have hG_pol : HasPolar4 10 o05Pol G :=
          checkPolSym_sound 10 (by omega) o05Pol o05Pol_wf B _ _ _ _ hGpol Gp hGp_pol
        have hG_aff : ∀ o : Fin 4, Restriction.Aff (image (matApplyVec 10 (getSym i).rows) (outFam o05F [1, 2, 4, 8])) (G o) := by
          intro o
          let g := getGen (getSym i).genIdx
          let m := match o.val with | 0 => g.m0 | 1 => g.m1 | 2 => g.m2 | _ => g.m3
          have h1 : Restriction.Aff (outFam Gp [1, 2, 4, 8]) (comb4 Gp m) := aff_comb4_outFam Gp m
          have h2 : Restriction.Aff (image (matApplyVec 10 B) (outFam Gp [1, 2, 4, 8])) (G o) :=
            affPull (i := matApplyVec 10 B) (fun f hf => .base _ ⟨f, hf, rfl⟩) h1
          have hstep : ∀ f, image (matApplyVec 10 B) (outFam Gp [1, 2, 4, 8]) f →
              Restriction.Aff (image (matApplyVec 10 (getSym i).rows) (outFam o05F [1, 2, 4, 8])) f := by
            rintro _ ⟨_, ⟨m', hm', rfl⟩, rfl⟩
            have h3 : Restriction.Aff (image (matApplyVec 10 A) (outFam o05F [1, 2, 4, 8])) (comb4 Gp m') :=
              affPull (i := id) (by
                rintro _ ⟨m'', hm'', rfl⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm''
                rcases hm'' with rfl | rfl | rfl | rfl
                · have e : Restriction.pull id (comb4 Gp 1) = Gp 0 := funext fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
                  rw [e]; exact hGp_aff 0
                · have e : Restriction.pull id (comb4 Gp 2) = Gp 1 := funext fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
                  rw [e]; exact hGp_aff 1
                · have e : Restriction.pull id (comb4 Gp 4) = Gp 2 := funext fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
                  rw [e]; exact hGp_aff 2
                · have e : Restriction.pull id (comb4 Gp 8) = Gp 3 := funext fun x => by simp [Restriction.pull, comb4, b0, b1, b2, b3]
                  rw [e]; exact hGp_aff 3) (aff_comb4_outFam Gp m')
            exact affPull (i := matApplyVec 10 B) (by
              rintro _ ⟨t, ht, rfl⟩
              refine .base _ ⟨t, ht, funext fun x => ?_⟩
              simp only [Restriction.pull, hrows]
              rw [matApplyVec_compose10 A B hPlen hGlen hGbd x]) h3
          exact affPull (i := id) hstep h2
        exact ⟨hMlen, hMbd, hMsp, ⟨G, hG_pol, hG_aff⟩⟩
  obtain ⟨hMlen, hMbd, hMsp, ⟨G, hG_pol, hG_aff⟩⟩ := hstrong (sid + 1) sid (by omega) hsid
  refine ⟨hMlen, hMbd, hMsp, fun o => ?_⟩
  have hdiff : Restriction.Aff (rawInputs 10) (plus (o05F o) (G o)) := aff_of_same_polar o05F_hasPolar4 hG_pol o
  have heq : o05F o = plus (plus (o05F o) (G o)) (G o) := by
    funext x; simp only [plus]; cases o05F o x <;> cases G o x <;> rfl
  rw [heq]
  exact .add
    (affPull' (B := rawInputs 10) hdiff id (fun f hf => .base f (Or.inl hf)))
    (affPull' (B := image (matApplyVec 10 (getSym sid).rows) (outFam o05F [1, 2, 4, 8]))
      (hG_aff o) id (fun f hf => .base f (Or.inr hf)))

/-- Transport a 10-var oracle program along a symmetry `sid`. -/
private theorem transport_oracle2 {k : Nat} (sid : Nat) (hsid : sid < numUsedSyms)
    (u1 u2 v1 v2 : Nat)
    (h1 : inSpan2 v1 v2 (actMat (getSym sid).rows u1) = true)
    (h2 : inSpan2 v1 v2 (actMat (getSym sid).rows u2) = true)
    (prog : Restriction.Program k (oracleInputs 10 [u1, u2]) (outFam o05F [1, 2, 4, 8])) :
    Restriction.Program k (oracleInputs 10 [v1, v2]) (outFam o05F [1, 2, 4, 8]) := by
  obtain ⟨hMlen, hMbd, _, hMaff⟩ := sym_sound sid hsid
  let M := (getSym sid).rows
  have hp1 : Restriction.Program k (oracleInputs 10 [v1, v2])
      (image (matApplyVec 10 M) (outFam o05F [1, 2, 4, 8])) :=
    programPull prog (matApplyVec 10 M) (C := oracleInputs 10 [v1, v2]) (by
      rintro f (⟨j, rfl⟩ | hinv)
      · exact affPull' (B := rawInputs 10) (matApplyVec_aff 10 M j) id (fun h hh => .base h (Or.inl hh))
      · refine .base _ (Or.inr fun x d hd => ?_)
        have hlin : matApplyVec 10 M (xorVec x d) = xorVec (matApplyVec 10 M x) (matApplyVec 10 M d) := by
          funext i; simp only [matApplyVec, xorVec, dotVec_xor_right]
        simp only [Restriction.pull, hlin]
        apply hinv (matApplyVec 10 M x) (matApplyVec 10 M d)
        have hv1 := hd v1 (.head _); have hv2 := hd v2 (.tail _ (.head _))
        have hsp : ∀ s, inSpan2 v1 v2 s = true → dotVec 10 s d = false := fun s hs => by
          rcases inSpan2_mem hs with rfl | rfl | rfl
          · exact hv1
          · exact hv2
          · rw [dotVec_xor11_left 10 (by omega), hv1, hv2]; rfl
        intro wf hwf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
        rcases hwf with h | h
        · rw [h, dotVec_matApplyVec 10 (by omega) M u1 d hMlen hMbd]; exact hsp _ h1
        · rw [h, dotVec_matApplyVec 10 (by omega) M u2 d hMlen hMbd]; exact hsp _ h2)
  apply decodeWithInputs hp1
  rintro _ ⟨m, hm, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · have e : comb4 o05F 1 = o05F 0 := funext fun x => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact affPull' (hMaff 0) id (by rintro h (hh | hh); exact .base h (Or.inl (Or.inl hh)); exact .base h (Or.inr hh))
  · have e : comb4 o05F 2 = o05F 1 := funext fun x => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact affPull' (hMaff 1) id (by rintro h (hh | hh); exact .base h (Or.inl (Or.inl hh)); exact .base h (Or.inr hh))
  · have e : comb4 o05F 4 = o05F 2 := funext fun x => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact affPull' (hMaff 2) id (by rintro h (hh | hh); exact .base h (Or.inl (Or.inl hh)); exact .base h (Or.inr hh))
  · have e : comb4 o05F 8 = o05F 3 := funext fun x => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact affPull' (hMaff 3) id (by rintro h (hh | hh); exact .base h (Or.inl (Or.inl hh)); exact .base h (Or.inr hh))

/-- Transport a 9-var D1 program along `sid` (raw inputs). -/
private theorem transport_d1_raw {k : Nat} (sid : Nat) (hsid : sid < numUsedSyms)
    (w rep : Nat) (cw : Bool) (hw0 : 0 < w) (hw : w < 1024) (hrep0 : 0 < rep) (hrep : rep < 1024)
    (hact : actMat (getSym sid).rows w = rep)
    (prog : Restriction.Program k (rawInputs 9)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 w cw) (o05F o)) [1, 2, 4, 8])) :
    Restriction.Program k (rawInputs 9)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 rep cw) (o05F o)) [1, 2, 4, 8]) := by
  obtain ⟨hMlen, hMbd, _, hMaff⟩ := sym_sound sid hsid
  let M := (getSym sid).rows
  let emb : Vec 9 → Vec 9 := fun y => dropCoord 10 (ctz11 w) (matApplyVec 10 M (restrictVecEmb 10 rep cw y))
  have hcomp : ∀ y : Vec 9, restrictVecEmb 10 w cw (emb y) = matApplyVec 10 M (restrictVecEmb 10 rep cw y) := fun y => by
    apply restrictVecEmb_dropCoord 10 w (by omega) hw0 hw cw
    rw [dotVec_matApplyVec 10 (by omega) M w (restrictVecEmb 10 rep cw y) hMlen hMbd, hact]
    exact dotVec_restrictVecEmb 10 rep (by omega) hrep0 hrep cw y
  have hp1 : Restriction.Program k (rawInputs 9)
      (image (matApplyVec 10 M ∘ restrictVecEmb 10 rep cw) (outFam o05F [1, 2, 4, 8])) := by
    have hp := programPull prog emb (C := rawInputs 9) (by
      rintro _ ⟨i, rfl⟩
      have h1 : Restriction.Aff (rawInputs 10) (fun x => dropCoord 10 (ctz11 w) (matApplyVec 10 M x) i) :=
        affPull' (B := rawInputs 10) (dropCoord_aff 10 (ctz11 w) i) (matApplyVec 10 M)
          (by rintro _ ⟨j, rfl⟩; exact matApplyVec_aff 10 M j)
      exact affPull' (B := rawInputs 10) h1 (restrictVecEmb 10 rep cw)
        (by rintro _ ⟨j, rfl⟩; exact restrictVecEmb_aff 10 rep cw j))
    apply decode hp
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    refine .base _ ⟨comb4 (fun o => Restriction.pull (restrictVecEmb 10 w cw) (o05F o)) m, ⟨m, hm, rfl⟩, funext fun y => ?_⟩
    simp only [Restriction.pull, Function.comp, comb4, hcomp y]
  apply decodeWithInputs hp1
  rintro _ ⟨m, hm, rfl⟩
  have hpull_o : ∀ o : Fin 4, Restriction.Aff
      (fun h => rawInputs 9 h ∨ image (matApplyVec 10 M ∘ restrictVecEmb 10 rep cw) (outFam o05F [1, 2, 4, 8]) h)
      (Restriction.pull (restrictVecEmb 10 rep cw) (o05F o)) := fun o =>
    affPull' (hMaff o) (restrictVecEmb 10 rep cw) (by
      rintro f (⟨j, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact affPull' (B := rawInputs 9) (restrictVecEmb_aff 10 rep cw j) id (fun h hh => .base h (Or.inl hh))
      · exact .base _ (Or.inr ⟨t, ht, rfl⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · have e : comb4 (fun o => Restriction.pull (restrictVecEmb 10 rep cw) (o05F o)) 1 = Restriction.pull (restrictVecEmb 10 rep cw) (o05F 0) :=
      funext fun y => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact hpull_o 0
  · have e : comb4 (fun o => Restriction.pull (restrictVecEmb 10 rep cw) (o05F o)) 2 = Restriction.pull (restrictVecEmb 10 rep cw) (o05F 1) :=
      funext fun y => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact hpull_o 1
  · have e : comb4 (fun o => Restriction.pull (restrictVecEmb 10 rep cw) (o05F o)) 4 = Restriction.pull (restrictVecEmb 10 rep cw) (o05F 2) :=
      funext fun y => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact hpull_o 2
  · have e : comb4 (fun o => Restriction.pull (restrictVecEmb 10 rep cw) (o05F o)) 8 = Restriction.pull (restrictVecEmb 10 rep cw) (o05F 3) :=
      funext fun y => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact hpull_o 3

/-- Transport a 9-var D1 program with `s`-plane oracle `[restrictForm 10 w 4, restrictForm 10 w 9]` along `sid`. -/
private theorem transport_d1_oracle {k : Nat} (sid : Nat) (hsid : sid < numUsedSyms)
    (w rep : Nat) (cw : Bool) (hw0 : 0 < w) (hw : w < 1024) (hrep0 : 0 < rep) (hrep : rep < 1024)
    (hact : actMat (getSym sid).rows w = rep)
    (prog : Restriction.Program k (oracleInputs 9 [restrictForm 10 w 4, restrictForm 10 w 9])
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 w cw) (o05F o)) [1, 2, 4, 8])) :
    Restriction.Program k (oracleInputs 9 [restrictForm 10 rep 4, restrictForm 10 rep 9])
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 rep cw) (o05F o)) [1, 2, 4, 8]) := by
  obtain ⟨hMlen, hMbd, ⟨hMa, hMb, _⟩, hMaff⟩ := sym_sound sid hsid
  let M := (getSym sid).rows
  let emb : Vec 9 → Vec 9 := fun y => dropCoord 10 (ctz11 w) (matApplyVec 10 M (restrictVecEmb 10 rep cw y))
  have hcomp : ∀ y : Vec 9, restrictVecEmb 10 w cw (emb y) = matApplyVec 10 M (restrictVecEmb 10 rep cw y) := fun y => by
    apply restrictVecEmb_dropCoord 10 w (by omega) hw0 hw cw
    rw [dotVec_matApplyVec 10 (by omega) M w (restrictVecEmb 10 rep cw y) hMlen hMbd, hact]
    exact dotVec_restrictVecEmb 10 rep (by omega) hrep0 hrep cw y
  have hcomp_lin : ∀ y d : Vec 9,
      emb (xorVec y d) = xorVec (emb y) (dropCoord 10 (ctz11 w) (matApplyVec 10 M (restrictVecEmb 10 rep false d))) := fun y d => by
    have hre : restrictVecEmb 10 rep cw (xorVec y d) =
        xorVec (restrictVecEmb 10 rep cw y) (restrictVecEmb 10 rep false d) := by
      have h1 : dotVec 10 rep (xorVec (restrictVecEmb 10 rep cw y) (restrictVecEmb 10 rep false d)) = cw := by
        rw [dotVec_xor_right, dotVec_restrictVecEmb 10 rep (by omega) hrep0 hrep cw y,
            dotVec_restrictVecEmb 10 rep (by omega) hrep0 hrep false d, Bool.xor_false]
      have h2 : dropCoord 10 (ctz11 rep) (xorVec (restrictVecEmb 10 rep cw y) (restrictVecEmb 10 rep false d)) = xorVec y d := by
        funext i; unfold dropCoord xorVec restrictVecEmb
        have hi := i.isLt
        have ⟨hp_lt, _⟩ := bit11_ctz11 10 rep (by omega) hrep0 hrep
        by_cases hlt : i.val < ctz11 rep
        · have hne : (i.val == ctz11 rep) = false := beq_false_of_ne (by omega)
          simp [hlt, hne, hi]
        · have hne : (i.val + 1 == ctz11 rep) = false := beq_false_of_ne (by omega)
          have hnot : ¬ (i.val + 1 < ctz11 rep) := by omega
          simp [hlt, hne, hnot, hi]
      rw [← h2, restrictVecEmb_dropCoord 10 rep (by omega) hrep0 hrep cw _ h1]
    have hmlin : ∀ u v : Vec 10, matApplyVec 10 M (xorVec u v) = xorVec (matApplyVec 10 M u) (matApplyVec 10 M v) := fun u v => by
      funext i; simp only [matApplyVec, xorVec, dotVec_xor_right]
    funext i; dsimp only [emb]; rw [hre, hmlin]; rfl
  have hp1 : Restriction.Program k (oracleInputs 9 [restrictForm 10 rep 4, restrictForm 10 rep 9])
      (image (matApplyVec 10 M ∘ restrictVecEmb 10 rep cw) (outFam o05F [1, 2, 4, 8])) := by
    have hp := programPull prog emb (C := oracleInputs 9 [restrictForm 10 rep 4, restrictForm 10 rep 9]) (by
      rintro f (⟨i, rfl⟩ | hinv)
      · have h1 : Restriction.Aff (rawInputs 10) (fun x => dropCoord 10 (ctz11 w) (matApplyVec 10 M x) i) :=
          affPull' (B := rawInputs 10) (dropCoord_aff 10 (ctz11 w) i) (matApplyVec 10 M)
            (by rintro _ ⟨j, rfl⟩; exact matApplyVec_aff 10 M j)
        exact affPull' (B := rawInputs 9)
          (affPull' (B := rawInputs 10) h1 (restrictVecEmb 10 rep cw) (by rintro _ ⟨j, rfl⟩; exact restrictVecEmb_aff 10 rep cw j))
          id (fun h hh => .base h (Or.inl hh))
      · refine .base _ (Or.inr fun y d hd => ?_)
        simp only [Restriction.pull, hcomp_lin y d]
        apply hinv (emb y) (dropCoord 10 (ctz11 w) (matApplyVec 10 M (restrictVecEmb 10 rep false d)))
        have hd4 := hd (restrictForm 10 rep 4) (.head _)
        have hd9 := hd (restrictForm 10 rep 9) (.tail _ (.head _))
        have hd0 : ∀ s, inSpan2 4 9 s = true → dotVec 10 s (restrictVecEmb 10 rep false d) = false := fun s hs => by
          rcases inSpan2_mem hs with rfl | rfl | rfl
          · have e := dotVec_pull_restrictVecEmb 10 rep 4 (by omega) hrep0 hrep false d
            rw [Bool.and_false, Bool.false_xor] at e; rw [e, hd4]
          · have e := dotVec_pull_restrictVecEmb 10 rep 9 (by omega) hrep0 hrep false d
            rw [Bool.and_false, Bool.false_xor] at e; rw [e, hd9]
          · have e4 := dotVec_pull_restrictVecEmb 10 rep 4 (by omega) hrep0 hrep false d
            have e9 := dotVec_pull_restrictVecEmb 10 rep 9 (by omega) hrep0 hrep false d
            rw [Bool.and_false, Bool.false_xor] at e4 e9
            rw [dotVec_xor11_left 10 (by omega) 4 9, e4, e9, hd4, hd9]; rfl
        have hdot_w : dotVec 10 w (matApplyVec 10 M (restrictVecEmb 10 rep false d)) = false := by
          rw [dotVec_matApplyVec 10 (by omega) M w _ hMlen hMbd, hact]
          exact dotVec_restrictVecEmb 10 rep (by omega) hrep0 hrep false d
        have hrest_d : restrictVecEmb 10 w false (dropCoord 10 (ctz11 w) (matApplyVec 10 M (restrictVecEmb 10 rep false d))) =
            matApplyVec 10 M (restrictVecEmb 10 rep false d) :=
          restrictVecEmb_dropCoord 10 w (by omega) hw0 hw false _ hdot_w
        intro wf hwf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
        rcases hwf with rfl | rfl
        · have e := dotVec_pull_restrictVecEmb 10 w 4 (by omega) hw0 hw false (dropCoord 10 (ctz11 w) (matApplyVec 10 M (restrictVecEmb 10 rep false d)))
          rw [Bool.and_false, Bool.false_xor, hrest_d, dotVec_matApplyVec 10 (by omega) M 4 _ hMlen hMbd] at e
          rw [← e]; exact hd0 _ hMa
        · have e := dotVec_pull_restrictVecEmb 10 w 9 (by omega) hw0 hw false (dropCoord 10 (ctz11 w) (matApplyVec 10 M (restrictVecEmb 10 rep false d)))
          rw [Bool.and_false, Bool.false_xor, hrest_d, dotVec_matApplyVec 10 (by omega) M 9 _ hMlen hMbd] at e
          rw [← e]; exact hd0 _ hMb)
    apply decode hp
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    refine .base _ ⟨comb4 (fun o => Restriction.pull (restrictVecEmb 10 w cw) (o05F o)) m, ⟨m, hm, rfl⟩, funext fun y => ?_⟩
    simp only [Restriction.pull, Function.comp, comb4, hcomp y]
  apply decodeWithInputs hp1
  rintro _ ⟨m, hm, rfl⟩
  have hpull_o : ∀ o : Fin 4, Restriction.Aff
      (fun h => oracleInputs 9 [restrictForm 10 rep 4, restrictForm 10 rep 9] h ∨
        image (matApplyVec 10 M ∘ restrictVecEmb 10 rep cw) (outFam o05F [1, 2, 4, 8]) h)
      (Restriction.pull (restrictVecEmb 10 rep cw) (o05F o)) := fun o =>
    affPull' (hMaff o) (restrictVecEmb 10 rep cw) (by
      rintro f (⟨j, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact affPull' (B := rawInputs 9) (restrictVecEmb_aff 10 rep cw j) id (fun h hh => .base h (Or.inl (Or.inl hh)))
      · exact .base _ (Or.inr ⟨t, ht, rfl⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · have e : comb4 (fun o => Restriction.pull (restrictVecEmb 10 rep cw) (o05F o)) 1 = Restriction.pull (restrictVecEmb 10 rep cw) (o05F 0) :=
      funext fun y => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact hpull_o 0
  · have e : comb4 (fun o => Restriction.pull (restrictVecEmb 10 rep cw) (o05F o)) 2 = Restriction.pull (restrictVecEmb 10 rep cw) (o05F 1) :=
      funext fun y => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact hpull_o 1
  · have e : comb4 (fun o => Restriction.pull (restrictVecEmb 10 rep cw) (o05F o)) 4 = Restriction.pull (restrictVecEmb 10 rep cw) (o05F 2) :=
      funext fun y => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact hpull_o 2
  · have e : comb4 (fun o => Restriction.pull (restrictVecEmb 10 rep cw) (o05F o)) 8 = Restriction.pull (restrictVecEmb 10 rep cw) (o05F 3) :=
      funext fun y => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact hpull_o 3

/-- Transport a 2-hyperplane (8-var) D2 program along symmetry `sid`. -/
private theorem transport_d2 {k : Nat} (sid : Nat) (hsid : sid < numUsedSyms)
    (w1 w2 a b b9 : Nat) (c1 c2 : Bool)
    (hw10 : 0 < w1) (hw1 : w1 < 1024) (hw20 : 0 < w2) (hw2 : w2 < 512)
    (ha0 : 0 < a) (ha : a < 1024) (_hb0 : 0 < b) (_hb : b < 1024)
    (hb9eq : b9 = restrictForm 10 a b) (hb90 : 0 < b9) (hb9 : b9 < 512)
    (h1 : inSpan2 a b (actMat (getSym sid).rows w1) = true)
    (h2 : inSpan2 a b (actMat (getSym sid).rows (liftForm 10 w1 w2)) = true)
    (hne : actMat (getSym sid).rows w1 ≠ actMat (getSym sid).rows (liftForm 10 w1 w2))
    (prog : Restriction.Program k (rawInputs 8)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 w1 c1 ∘ restrictVecEmb 9 w2 c2) (o05F o)) [1, 2, 4, 8])) :
    ∃ ca cb : Bool, Restriction.Program k (rawInputs 8)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 a ca ∘ restrictVecEmb 9 b9 cb) (o05F o)) [1, 2, 4, 8]) := by
  obtain ⟨hMlen, hMbd, _, hMaff⟩ := sym_sound sid hsid
  let M := (getSym sid).rows
  let m1 := actMat M w1
  let m2 := actMat M (liftForm 10 w1 w2)
  have hab_ne : a ≠ b := by
    intro heq; subst heq
    have h0 : restrictForm 10 a a = 0 := by
      have hlt := restrictForm_lt 10 a a (by omega) ha0 ha
      apply eq_of_bit11_eq _ _ (by change _ < 512 at hlt; omega) (by decide)
      intro j hj
      have hz : bit11 0 j = false := by match j with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
      rw [hz]
      by_cases hj9 : j < 9
      · rw [← dotVec_basisVec 9 _ ⟨j, hj9⟩]
        have e := dotVec_pull_restrictVecEmb 10 a a (by omega) ha0 ha false (basisVec 9 ⟨j, hj9⟩)
        rw [dotVec_restrictVecEmb 10 a (by omega) ha0 ha false, Bool.and_false, Bool.false_xor] at e
        exact e.symm
      · exact bit11_eq_false_of_lt_pow2 9 _ j (by omega) hlt (by omega)
    rw [h0] at hb9eq; omega
  have h1ab : xor11 a b ≠ a := fun h => by
    have := xor11_cancel_left a b (by omega) (by omega); rw [h, xor11_self_zero a (by omega)] at this; omega
  have h2ab : xor11 a b ≠ b := fun h => by
    have := xor11_cancel_left b a (by omega) (by omega); rw [xor11_comm b a, h, xor11_self_zero b (by omega)] at this; omega
  have hpick : ∀ m1 m2 : Nat, inSpan2 a b m1 = true → inSpan2 a b m2 = true → m1 ≠ m2 →
      ∃ ca cb : Bool,
        (if m1 = a then ca else if m1 = b then cb else xor ca cb) = c1 ∧
        (if m2 = a then ca else if m2 = b then cb else xor ca cb) = c2 := by
    intro m1 m2 hm1 hm2 hne'
    rcases inSpan2_mem hm1 with rfl | rfl | rfl <;> rcases inSpan2_mem hm2 with rfl | rfl | rfl
    · exact absurd rfl hne'
    · exact ⟨c1, c2, by rw [ite_eq_left rfl], by rw [ite_eq_right (Ne.symm hab_ne), ite_eq_left rfl]⟩
    · refine ⟨c1, xor c1 c2, by rw [ite_eq_left rfl], ?_⟩
      rw [ite_eq_right h1ab, ite_eq_right h2ab]; cases c1 <;> cases c2 <;> rfl
    · exact ⟨c2, c1, by rw [ite_eq_right (Ne.symm hab_ne), ite_eq_left rfl], by rw [ite_eq_left rfl]⟩
    · exact absurd rfl hne'
    · refine ⟨xor c1 c2, c1, by rw [ite_eq_right (Ne.symm hab_ne), ite_eq_left rfl], ?_⟩
      rw [ite_eq_right h1ab, ite_eq_right h2ab]; cases c1 <;> cases c2 <;> rfl
    · refine ⟨c2, xor c1 c2, ?_, by rw [ite_eq_left rfl]⟩
      rw [ite_eq_right h1ab, ite_eq_right h2ab]; cases c1 <;> cases c2 <;> rfl
    · refine ⟨xor c1 c2, c2, ?_, by rw [ite_eq_right (Ne.symm hab_ne), ite_eq_left rfl]⟩
      rw [ite_eq_right h1ab, ite_eq_right h2ab]; cases c1 <;> cases c2 <;> rfl
    · exact absurd rfl hne'
  obtain ⟨ca, cb, hc1, hc2⟩ := hpick m1 m2 h1 h2 hne
  let cb9 : Bool := xor cb (bit11 b (ctz11 a) && ca)
  refine ⟨ca, cb9, ?_⟩
  let baseEmb : Vec 8 → Vec 10 := restrictVecEmb 10 a ca ∘ restrictVecEmb 9 b9 cb9
  have hdot_a : ∀ z : Vec 8, dotVec 10 a (baseEmb z) = ca := fun z =>
    dotVec_restrictVecEmb 10 a (by omega) ha0 ha ca (restrictVecEmb 9 b9 cb9 z)
  have hdot_b : ∀ z : Vec 8, dotVec 10 b (baseEmb z) = cb := fun z => by
    have e := dotVec_pull_restrictVecEmb 10 a b (by omega) ha0 ha ca (restrictVecEmb 9 b9 cb9 z)
    rw [← hb9eq, dotVec_restrictVecEmb 9 b9 (by omega) hb90 hb9 cb9 z] at e
    dsimp only [baseEmb, Function.comp, cb9] at e ⊢
    rw [e]; cases bit11 b (ctz11 a) <;> cases ca <;> cases cb <;> rfl
  have hdot_sp : ∀ (m : Nat) (hm : inSpan2 a b m = true) (z : Vec 8),
      dotVec 10 m (baseEmb z) = (if m = a then ca else if m = b then cb else xor ca cb) := fun m hm z => by
    rcases inSpan2_mem hm with rfl | rfl | rfl
    · rw [ite_eq_left rfl, hdot_a z]
    · rw [ite_eq_right (Ne.symm hab_ne), ite_eq_left rfl, hdot_b z]
    · rw [ite_eq_right h1ab, ite_eq_right h2ab, dotVec_xor11_left 10 (by omega) a b, hdot_a z, hdot_b z]
  let y9 : Vec 8 → Vec 9 := fun z => dropCoord 10 (ctz11 w1) (matApplyVec 10 M (baseEmb z))
  let emb : Vec 8 → Vec 8 := fun z => dropCoord 9 (ctz11 w2) (y9 z)
  have hcomp1 : ∀ z : Vec 8, restrictVecEmb 10 w1 c1 (y9 z) = matApplyVec 10 M (baseEmb z) := fun z => by
    apply restrictVecEmb_dropCoord 10 w1 (by omega) hw10 hw1 c1
    rw [dotVec_matApplyVec 10 (by omega) M w1 (baseEmb z) hMlen hMbd, hdot_sp m1 h1 z, hc1]
  have hcomp2 : ∀ z : Vec 8, restrictVecEmb 9 w2 c2 (emb z) = y9 z := fun z => by
    apply restrictVecEmb_dropCoord 9 w2 (by omega) hw20 hw2 c2
    rw [← dotVec_liftForm_restrict 10 w1 w2 (by omega) hw10 hw1 c1 (y9 z), hcomp1 z,
        dotVec_matApplyVec 10 (by omega) M (liftForm 10 w1 w2) (baseEmb z) hMlen hMbd, hdot_sp m2 h2 z, hc2]
  have hcomp : ∀ z : Vec 8, (restrictVecEmb 10 w1 c1 ∘ restrictVecEmb 9 w2 c2) (emb z) = matApplyVec 10 M (baseEmb z) :=
    fun z => by simp only [Function.comp, hcomp2 z, hcomp1 z]
  have hp1 : Restriction.Program k (rawInputs 8) (image (matApplyVec 10 M ∘ baseEmb) (outFam o05F [1, 2, 4, 8])) := by
    have hp := programPull prog emb (C := rawInputs 8) (by
      rintro _ ⟨i, rfl⟩
      have h1' : Restriction.Aff (rawInputs 10) (fun x => dropCoord 9 (ctz11 w2) (dropCoord 10 (ctz11 w1) (matApplyVec 10 M x)) i) :=
        affPull' (B := rawInputs 9) (dropCoord_aff 9 (ctz11 w2) i) (fun x => dropCoord 10 (ctz11 w1) (matApplyVec 10 M x))
          (by rintro _ ⟨j, rfl⟩
              exact affPull' (B := rawInputs 10) (dropCoord_aff 10 (ctz11 w1) j) (matApplyVec 10 M)
                (by rintro _ ⟨l, rfl⟩; exact matApplyVec_aff 10 M l))
      exact affPull' (B := rawInputs 9)
        (affPull' (B := rawInputs 10) h1' (restrictVecEmb 10 a ca) (by rintro _ ⟨j, rfl⟩; exact restrictVecEmb_aff 10 a ca j))
        (restrictVecEmb 9 b9 cb9) (by rintro _ ⟨j, rfl⟩; exact restrictVecEmb_aff 9 b9 cb9 j))
    apply decode hp
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    refine .base _ ⟨comb4 (fun o => Restriction.pull (restrictVecEmb 10 w1 c1 ∘ restrictVecEmb 9 w2 c2) (o05F o)) m, ⟨m, hm, rfl⟩, funext fun z => ?_⟩
    simp only [Restriction.pull, Function.comp, comb4] at hcomp ⊢
    rw [hcomp z]
  apply decodeWithInputs hp1
  rintro _ ⟨m, hm, rfl⟩
  have hpull_o : ∀ o : Fin 4, Restriction.Aff
      (fun h => rawInputs 8 h ∨ image (matApplyVec 10 M ∘ baseEmb) (outFam o05F [1, 2, 4, 8]) h)
      (Restriction.pull baseEmb (o05F o)) := fun o =>
    affPull' (hMaff o) baseEmb (by
      rintro f (⟨j, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact affPull' (B := rawInputs 8)
          (affPull' (B := rawInputs 9) (restrictVecEmb_aff 10 a ca j) (restrictVecEmb 9 b9 cb9)
            (by rintro _ ⟨l, rfl⟩; exact restrictVecEmb_aff 9 b9 cb9 l))
          id (fun h hh => .base h (Or.inl hh))
      · exact .base _ (Or.inr ⟨t, ht, rfl⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · have e : comb4 (fun o => Restriction.pull baseEmb (o05F o)) 1 = Restriction.pull baseEmb (o05F 0) :=
      funext fun z => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact hpull_o 0
  · have e : comb4 (fun o => Restriction.pull baseEmb (o05F o)) 2 = Restriction.pull baseEmb (o05F 1) :=
      funext fun z => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact hpull_o 1
  · have e : comb4 (fun o => Restriction.pull baseEmb (o05F o)) 4 = Restriction.pull baseEmb (o05F 2) :=
      funext fun z => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact hpull_o 2
  · have e : comb4 (fun o => Restriction.pull baseEmb (o05F o)) 8 = Restriction.pull baseEmb (o05F 3) :=
      funext fun z => by simp [comb4, b0, b1, b2, b3]
    rw [e]; exact hpull_o 3

/-- Transport a 3-hyperplane (7-var) D3 program along symmetry `sid`. -/
private theorem transport_d3 {k : Nat} (sid : Nat) (hsid : sid < numUsedSyms)
    (a b b9 w a3 b3 c3 b3_9 c3_8 : Nat) (ca cb cw : Bool)
    (ha0 : 0 < a) (ha : a < 1024) (_hb0 : 0 < b) (_hb : b < 1024)
    (hb9eq : b9 = restrictForm 10 a b) (hb90 : 0 < b9) (hb9 : b9 < 512)
    (hw0 : 0 < w) (hw : w < 256)
    (ha30 : 0 < a3) (ha3 : a3 < 1024) (hb30 : 0 < b3) (hb3 : b3 < 1024) (hc30 : 0 < c3) (hc3 : c3 < 1024)
    (hb3_9eq : b3_9 = restrictForm 10 a3 b3) (hb3_90 : 0 < b3_9) (hb3_9 : b3_9 < 512)
    (hc3_8eq : c3_8 = restrictForm 9 b3_9 (restrictForm 10 a3 c3)) (hc3_80 : 0 < c3_8) (hc3_8 : c3_8 < 256)
    (h1 : inSpan3 a3 b3 c3 (actMat (getSym sid).rows a) = true)
    (h2 : inSpan3 a3 b3 c3 (actMat (getSym sid).rows b) = true)
    (h3 : inSpan3 a3 b3 c3 (actMat (getSym sid).rows (liftForm 10 a (liftForm 9 b9 w))) = true)
    (hne12 : actMat (getSym sid).rows a ≠ actMat (getSym sid).rows b)
    (hne31 : actMat (getSym sid).rows (liftForm 10 a (liftForm 9 b9 w)) ≠ actMat (getSym sid).rows a)
    (hne32 : actMat (getSym sid).rows (liftForm 10 a (liftForm 9 b9 w)) ≠ actMat (getSym sid).rows b)
    (hne312 : actMat (getSym sid).rows (liftForm 10 a (liftForm 9 b9 w)) ≠ xor11 (actMat (getSym sid).rows a) (actMat (getSym sid).rows b))
    (prog : Restriction.Program k (rawInputs 7)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 a ca ∘ restrictVecEmb 9 b9 cb ∘ restrictVecEmb 8 w cw) (o05F o)) [1, 2, 4, 8])) :
    ∃ cA cB cC : Bool, Restriction.Program k (rawInputs 7)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 a3 cA ∘ restrictVecEmb 9 b3_9 cB ∘ restrictVecEmb 8 c3_8 cC) (o05F o)) [1, 2, 4, 8]) := by
  obtain ⟨hMlen, hMbd, _, hMaff⟩ := sym_sound sid hsid
  let M := (getSym sid).rows
  let ma := actMat M a
  let mb := actMat M b
  let mw := actMat M (liftForm 10 a (liftForm 9 b9 w))
  let cb10 : Bool := xor cb (bit11 b (ctz11 a) && ca)
  -- Express any m ∈ span3(a3, b3, c3) as a 3-bit code in Fin 7 (1..7):
  let code3 : Nat → Nat := fun m =>
    if m == a3 then 1 else if m == b3 then 2 else if m == xor11 a3 b3 then 3
    else if m == c3 then 4 else if m == xor11 a3 c3 then 5 else if m == xor11 b3 c3 then 6 else 7
  have hcode_eval : ∀ (x y z : Bool) (m : Nat), inSpan3 a3 b3 c3 m = true →
      ∀ v : Vec 10, dotVec 10 a3 v = x → dotVec 10 b3 v = y → dotVec 10 c3 v = z →
        dotVec 10 m v = xor (xor (b0 (code3 m) && x) (b1 (code3 m) && y)) (b2 (code3 m) && z) := by
    intro x y z m hm v hx hy hz
    have hsp : ∀ p q : Nat, dotVec 10 (xor11 p q) v = xor (dotVec 10 p v) (dotVec 10 q v) :=
      fun p q => dotVec_xor11_left 10 (by omega) p q v
    have hlin : ∀ m', m' = a3 ∨ m' = b3 ∨ m' = xor11 a3 b3 ∨ m' = c3 ∨ m' = xor11 a3 c3 ∨ m' = xor11 b3 c3 ∨ m' = xor11 (xor11 a3 b3) c3 →
        dotVec 10 m' v = xor (xor (b0 (code3 m') && x) (b1 (code3 m') && y)) (b2 (code3 m') && z) := by
      intro m' hm'
      dsimp only [code3]
      by_cases h1' : m' = a3
      · subst h1'; simp [b0, b1, b2, hx]
      · simp only [beq_false_of_ne h1', Bool.false_eq_true, ↓reduceIte]
        by_cases h2' : m' = b3
        · subst h2'; simp [b0, b1, b2, hy]
        · simp only [beq_false_of_ne h2', Bool.false_eq_true, ↓reduceIte]
          by_cases h3' : m' = xor11 a3 b3
          · subst h3'; simp [b0, b1, b2, hsp, hx, hy]
          · simp only [beq_false_of_ne h3', Bool.false_eq_true, ↓reduceIte]
            by_cases h4' : m' = c3
            · subst h4'; simp [b0, b1, b2, hz]
            · simp only [beq_false_of_ne h4', Bool.false_eq_true, ↓reduceIte]
              by_cases h5' : m' = xor11 a3 c3
              · subst h5'; simp [b0, b1, b2, hsp, hx, hz]
              · simp only [beq_false_of_ne h5', Bool.false_eq_true, ↓reduceIte]
                by_cases h6' : m' = xor11 b3 c3
                · subst h6'; simp [b0, b1, b2, hsp, hy, hz]
                · simp only [beq_false_of_ne h6', Bool.false_eq_true, ↓reduceIte]
                  rcases hm' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                  · exact absurd rfl h1'
                  · exact absurd rfl h2'
                  · exact absurd rfl h3'
                  · exact absurd rfl h4'
                  · exact absurd rfl h5'
                  · exact absurd rfl h6'
                  · simp [b0, b1, b2, hsp, hx, hy, hz]
    exact hlin m (inSpan3_mem hm)
  -- Since (ma, mb, mw) are linearly independent in span3(a3, b3, c3), their codes in {1..7} are linearly independent in F2^3!
  have hcodes_ind : ∃ x y z : Bool,
      xor (xor (b0 (code3 ma) && x) (b1 (code3 ma) && y)) (b2 (code3 ma) && z) = ca ∧
      xor (xor (b0 (code3 mb) && x) (b1 (code3 mb) && y)) (b2 (code3 mb) && z) = cb10 ∧
      xor (xor (b0 (code3 mw) && x) (b1 (code3 mw) && y)) (b2 (code3 mw) && z) = cw := by
    have hsolve : ∀ c1 c2 c3 : Fin 8,
        c1.val ≠ 0 → c2.val ≠ 0 → c3.val ≠ 0 →
        c1 ≠ c2 → c3 ≠ c1 → c3 ≠ c2 → c3.val ≠ xor11 c1.val c2.val →
        ∀ t1 t2 t3 : Bool, ∃ x y z : Bool,
          xor (xor (b0 c1.val && x) (b1 c1.val && y)) (b2 c1.val && z) = t1 ∧
          xor (xor (b0 c2.val && x) (b1 c2.val && y)) (b2 c2.val && z) = t2 ∧
          xor (xor (b0 c3.val && x) (b1 c3.val && y)) (b2 c3.val && z) = t3 := by decide
    have hlt : ∀ m, code3 m < 8 := fun m => by
      dsimp only [code3]; split; · omega
      split; · omega
      split; · omega
      split; · omega
      split; · omega
      split; · omega
      omega
    have hpos : ∀ m, code3 m ≠ 0 := fun m => by
      dsimp only [code3]; split; · omega
      split; · omega
      split; · omega
      split; · omega
      split; · omega
      split; · omega
      omega
    have hval_eq : ∀ m, inSpan3 a3 b3 c3 m = true →
        m = (if code3 m = 1 then a3 else if code3 m = 2 then b3 else if code3 m = 3 then xor11 a3 b3
             else if code3 m = 4 then c3 else if code3 m = 5 then xor11 a3 c3
             else if code3 m = 6 then xor11 b3 c3 else xor11 (xor11 a3 b3) c3) := by
      intro m hm; dsimp only [code3]
      by_cases h1' : m = a3
      · subst h1'; simp
      · simp only [beq_false_of_ne h1', Bool.false_eq_true, ↓reduceIte]
        by_cases h2' : m = b3
        · subst h2'; simp
        · simp only [beq_false_of_ne h2', Bool.false_eq_true, ↓reduceIte]
          by_cases h3' : m = xor11 a3 b3
          · subst h3'; simp
          · simp only [beq_false_of_ne h3', Bool.false_eq_true, ↓reduceIte]
            by_cases h4' : m = c3
            · subst h4'; simp
            · simp only [beq_false_of_ne h4', Bool.false_eq_true, ↓reduceIte]
              by_cases h5' : m = xor11 a3 c3
              · subst h5'; simp
              · simp only [beq_false_of_ne h5', Bool.false_eq_true, ↓reduceIte]
                by_cases h6' : m = xor11 b3 c3
                · subst h6'; simp
                · simp only [beq_false_of_ne h6', Bool.false_eq_true, ↓reduceIte]
                  rcases inSpan3_mem hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                  · exact absurd rfl h1'
                  · exact absurd rfl h2'
                  · exact absurd rfl h3'
                  · exact absurd rfl h4'
                  · exact absurd rfl h5'
                  · exact absurd rfl h6'
                  · simp
    have hne_c : ∀ u v, inSpan3 a3 b3 c3 u = true → inSpan3 a3 b3 c3 v = true → u ≠ v → code3 u ≠ code3 v := by
      intro u v hu hv huv heq
      have eu := hval_eq u hu; have ev := hval_eq v hv
      rw [heq] at eu; exact huv (eu.trans ev.symm)
    have hxor_code : code3 mw ≠ xor11 (code3 ma) (code3 mb) := by
      intro heq
      have hma_lt : ma < 1024 := actMat_lt_pow2_10 M hMbd a
      have hmb_lt : mb < 1024 := actMat_lt_pow2_10 M hMbd b
      have hmw_lt : mw < 1024 := actMat_lt_pow2_10 M hMbd _
      have heq_bit : ∀ j < 11, bit11 mw j = bit11 (xor11 ma mb) j := fun j hj => by
        by_cases hj10 : j < 10
        · rw [← dotVec_basisVec 10 mw ⟨j, hj10⟩, ← dotVec_basisVec 10 (xor11 ma mb) ⟨j, hj10⟩,
              dotVec_xor11_left 10 (by omega) ma mb,
              hcode_eval _ _ _ ma h1 (basisVec 10 ⟨j, hj10⟩) rfl rfl rfl,
              hcode_eval _ _ _ mb h2 (basisVec 10 ⟨j, hj10⟩) rfl rfl rfl,
              hcode_eval _ _ _ mw h3 (basisVec 10 ⟨j, hj10⟩) rfl rfl rfl, heq]
          have hc_lt1 : code3 ma < 8 := hlt ma; have hc_lt2 : code3 mb < 8 := hlt mb
          have hb0 : b0 (xor11 (code3 ma) (code3 mb)) = xor (b0 (code3 ma)) (b0 (code3 mb)) := bit11_xor11 _ _ 0 (by omega)
          have hb1 : b1 (xor11 (code3 ma) (code3 mb)) = xor (b1 (code3 ma)) (b1 (code3 mb)) := bit11_xor11 _ _ 1 (by omega)
          have hb2 : b2 (xor11 (code3 ma) (code3 mb)) = xor (b2 (code3 ma)) (b2 (code3 mb)) := bit11_xor11 _ _ 2 (by omega)
          rw [hb0, hb1, hb2]
          generalize b0 (code3 ma) = a0; generalize b1 (code3 ma) = a1; generalize b2 (code3 ma) = a2
          generalize b0 (code3 mb) = b0v; generalize b1 (code3 mb) = b1v; generalize b2 (code3 mb) = b2v
          generalize dotVec 10 a3 (basisVec 10 ⟨j, hj10⟩) = x; generalize dotVec 10 b3 (basisVec 10 ⟨j, hj10⟩) = y
          generalize dotVec 10 c3 (basisVec 10 ⟨j, hj10⟩) = z
          have hlin3 : ∀ a0 a1 a2 b0v b1v b2v x y z : Bool,
              xor (xor (xor a0 b0v && x) (xor a1 b1v && y)) (xor a2 b2v && z) =
              xor (xor (xor (a0 && x) (a1 && y)) (a2 && z)) (xor (xor (b0v && x) (b1v && y)) (b2v && z)) := by decide
          exact hlin3 a0 a1 a2 b0v b1v b2v x y z
        · have h10 : j = 10 := by omega
          subst h10
          rw [bit11_eq_false_of_lt_pow2 10 mw 10 (by omega) hmw_lt (Nat.le_refl 10),
              bit11_eq_false_of_lt_pow2 10 (xor11 ma mb) 10 (by omega) (xor11_lt_pow2 10 ma mb (by omega) hma_lt hmb_lt) (Nat.le_refl 10)]
      have hmw_eq : mw = xor11 ma mb := eq_of_bit11_eq mw (xor11 ma mb) (by omega)
        (Nat.lt_of_lt_of_le (xor11_lt_pow2 10 ma mb (by omega) hma_lt hmb_lt) (by decide)) heq_bit
      exact hne312 hmw_eq
    exact hsolve ⟨code3 ma, hlt ma⟩ ⟨code3 mb, hlt mb⟩ ⟨code3 mw, hlt mw⟩
      (hpos ma) (hpos mb) (hpos mw)
      (fun h => hne_c ma mb h1 h2 hne12 (congrArg Fin.val h))
      (fun h => hne_c mw ma h3 h1 hne31 (congrArg Fin.val h))
      (fun h => hne_c mw mb h3 h2 hne32 (congrArg Fin.val h))
      hxor_code ca cb10 cw
  obtain ⟨cA, cB10, cC10, hca, hcb, hcw⟩ := hcodes_ind
  let cB : Bool := xor cB10 (bit11 b3 (ctz11 a3) && cA)
  let c3_9 := restrictForm 10 a3 c3
  let cC9 : Bool := xor cC10 (bit11 c3 (ctz11 a3) && cA)
  let cC : Bool := xor cC9 (bit11 c3_9 (ctz11 b3_9) && cB)
  refine ⟨cA, cB, cC, ?_⟩
  let baseEmb : Vec 7 → Vec 10 := restrictVecEmb 10 a3 cA ∘ restrictVecEmb 9 b3_9 cB ∘ restrictVecEmb 8 c3_8 cC
  have hda3 : ∀ z : Vec 7, dotVec 10 a3 (baseEmb z) = cA := fun z =>
    dotVec_restrictVecEmb 10 a3 (by omega) ha30 ha3 cA _
  have hdb3 : ∀ z : Vec 7, dotVec 10 b3 (baseEmb z) = cB10 := fun z => by
    have e := dotVec_pull_restrictVecEmb 10 a3 b3 (by omega) ha30 ha3 cA (restrictVecEmb 9 b3_9 cB (restrictVecEmb 8 c3_8 cC z))
    rw [← hb3_9eq, dotVec_restrictVecEmb 9 b3_9 (by omega) hb3_90 hb3_9 cB _] at e
    dsimp only [baseEmb, Function.comp, cB] at e ⊢
    rw [e]; cases bit11 b3 (ctz11 a3) <;> cases cA <;> cases cB10 <;> rfl
  have hdc3 : ∀ z : Vec 7, dotVec 10 c3 (baseEmb z) = cC10 := fun z => by
    have e1 := dotVec_pull_restrictVecEmb 10 a3 c3 (by omega) ha30 ha3 cA (restrictVecEmb 9 b3_9 cB (restrictVecEmb 8 c3_8 cC z))
    have e2 := dotVec_pull_restrictVecEmb 9 b3_9 c3_9 (by omega) hb3_90 hb3_9 cB (restrictVecEmb 8 c3_8 cC z)
    rw [← hc3_8eq, dotVec_restrictVecEmb 8 c3_8 (by omega) hc3_80 hc3_8 cC z] at e2
    dsimp only [baseEmb, Function.comp, cC, cC9, c3_9] at e1 e2 ⊢
    rw [e1, e2]
    cases bit11 c3 (ctz11 a3) <;> cases bit11 (restrictForm 10 a3 c3) (ctz11 b3_9) <;> cases cA <;> cases cB <;> cases cC10 <;> rfl
  let y9 : Vec 7 → Vec 9 := fun z => dropCoord 10 (ctz11 a) (matApplyVec 10 M (baseEmb z))
  let y8 : Vec 7 → Vec 8 := fun z => dropCoord 9 (ctz11 b9) (y9 z)
  let emb : Vec 7 → Vec 7 := fun z => dropCoord 8 (ctz11 w) (y8 z)
  have hcomp1 : ∀ z : Vec 7, restrictVecEmb 10 a ca (y9 z) = matApplyVec 10 M (baseEmb z) := fun z => by
    apply restrictVecEmb_dropCoord 10 a (by omega) ha0 ha ca
    rw [dotVec_matApplyVec 10 (by omega) M a (baseEmb z) hMlen hMbd, hcode_eval cA cB10 cC10 ma h1 _ (hda3 z) (hdb3 z) (hdc3 z), hca]
  have hcomp2 : ∀ z : Vec 7, restrictVecEmb 9 b9 cb (y8 z) = y9 z := fun z => by
    apply restrictVecEmb_dropCoord 9 b9 (by omega) hb90 hb9 cb
    have e := dotVec_pull_restrictVecEmb 10 a b (by omega) ha0 ha ca (y9 z)
    rw [← hb9eq, hcomp1 z, dotVec_matApplyVec 10 (by omega) M b (baseEmb z) hMlen hMbd,
        hcode_eval cA cB10 cC10 mb h2 _ (hda3 z) (hdb3 z) (hdc3 z), hcb] at e
    dsimp only [cb10] at e
    revert e; generalize dotVec 9 b9 (y9 z) = d; cases bit11 b (ctz11 a) <;> cases ca <;> cases cb <;> cases d <;> decide
  have hcomp3 : ∀ z : Vec 7, restrictVecEmb 8 w cw (emb z) = y8 z := fun z => by
    apply restrictVecEmb_dropCoord 8 w (by omega) hw0 hw cw
    rw [← dotVec_liftForm_restrict 9 b9 w (by omega) hb90 hb9 cb (y8 z), hcomp2 z,
        ← dotVec_liftForm_restrict 10 a (liftForm 9 b9 w) (by omega) ha0 ha ca (y9 z), hcomp1 z,
        dotVec_matApplyVec 10 (by omega) M (liftForm 10 a (liftForm 9 b9 w)) (baseEmb z) hMlen hMbd,
        hcode_eval cA cB10 cC10 mw h3 _ (hda3 z) (hdb3 z) (hdc3 z), hcw]
  have hcomp : ∀ z : Vec 7, (restrictVecEmb 10 a ca ∘ restrictVecEmb 9 b9 cb ∘ restrictVecEmb 8 w cw) (emb z) =
      matApplyVec 10 M (baseEmb z) := fun z => by
    simp only [Function.comp, hcomp3 z, hcomp2 z, hcomp1 z]
  have hp1 : Restriction.Program k (rawInputs 7) (image (matApplyVec 10 M ∘ baseEmb) (outFam o05F [1, 2, 4, 8])) := by
    have hp := programPull prog emb (C := rawInputs 7) (by
      rintro _ ⟨i, rfl⟩
      have h1' : Restriction.Aff (rawInputs 10)
          (fun x => dropCoord 8 (ctz11 w) (dropCoord 9 (ctz11 b9) (dropCoord 10 (ctz11 a) (matApplyVec 10 M x))) i) :=
        affPull' (B := rawInputs 8) (dropCoord_aff 8 (ctz11 w) i)
          (fun x => dropCoord 9 (ctz11 b9) (dropCoord 10 (ctz11 a) (matApplyVec 10 M x)))
          (by rintro _ ⟨j, rfl⟩
              exact affPull' (B := rawInputs 9) (dropCoord_aff 9 (ctz11 b9) j)
                (fun x => dropCoord 10 (ctz11 a) (matApplyVec 10 M x))
                (by rintro _ ⟨l, rfl⟩
                    exact affPull' (B := rawInputs 10) (dropCoord_aff 10 (ctz11 a) l) (matApplyVec 10 M)
                      (by rintro _ ⟨m, rfl⟩; exact matApplyVec_aff 10 M m)))
      exact affPull' (B := rawInputs 8)
        (affPull' (B := rawInputs 9)
          (affPull' (B := rawInputs 10) h1' (restrictVecEmb 10 a3 cA) (by rintro _ ⟨j, rfl⟩; exact restrictVecEmb_aff 10 a3 cA j))
          (restrictVecEmb 9 b3_9 cB) (by rintro _ ⟨j, rfl⟩; exact restrictVecEmb_aff 9 b3_9 cB j))
        (restrictVecEmb 8 c3_8 cC) (by rintro _ ⟨j, rfl⟩; exact restrictVecEmb_aff 8 c3_8 cC j))
    apply decode hp
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    refine .base _ ⟨comb4 (fun o => Restriction.pull (restrictVecEmb 10 a ca ∘ restrictVecEmb 9 b9 cb ∘ restrictVecEmb 8 w cw) (o05F o)) m,
      ⟨m, hm, rfl⟩, funext fun z => ?_⟩
    simp only [Restriction.pull, Function.comp, comb4] at hcomp ⊢
    rw [hcomp z]
  apply decodeWithInputs hp1
  rintro _ ⟨m, hm, rfl⟩
  have hpull_o : ∀ o : Fin 4, Restriction.Aff
      (fun h => rawInputs 7 h ∨ image (matApplyVec 10 M ∘ baseEmb) (outFam o05F [1, 2, 4, 8]) h)
      (Restriction.pull baseEmb (o05F o)) := fun o =>
    affPull' (hMaff o) baseEmb (by
      rintro f (⟨j, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact affPull' (B := rawInputs 7)
          (affPull' (B := rawInputs 8)
            (affPull' (B := rawInputs 9) (restrictVecEmb_aff 10 a3 cA j) (restrictVecEmb 9 b3_9 cB)
              (by rintro _ ⟨l, rfl⟩; exact restrictVecEmb_aff 9 b3_9 cB l))
            (restrictVecEmb 8 c3_8 cC) (by rintro _ ⟨l, rfl⟩; exact restrictVecEmb_aff 8 c3_8 cC l))
          id (fun h hh => .base h (Or.inl hh))
      · exact .base _ (Or.inr ⟨t, ht, rfl⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · rw [comb4_1]; exact hpull_o 0
  · rw [comb4_2]; exact hpull_o 1
  · rw [comb4_4]; exact hpull_o 2
  · rw [comb4_8]; exact hpull_o 3

/-! ### 4. D3 and D2 Lower Bounds -/

private theorem allD3_ok (i : Nat) (hi : i < numD3Orbs) : checkD3Entry i = true := by
  by_cases h1 : i < 1052
  · exact allD3_ok_1 i (Nat.zero_le i) h1
  · exact allD3_ok_2 i (by omega) hi

private theorem allD2_ok (i : Nat) (hi : i < numD2Orbs) : O05ColCheck.checkD2Entry i = true := by
  by_cases h1 : i < 598
  · exact allD2_ok_1 i (Nat.zero_le i) h1
  · exact allD2_ok_2 i (by omega) hi

theorem o05_d3_lower (id3 : Nat) (hid3 : id3 < numD3Orbs) (ca cb cc : Bool) {k : Nat}
    (prog : Restriction.Program k (rawInputs 7)
      (outFam (fun o => Restriction.pull
        (restrictVecEmb 10 (getD3 id3).a ca ∘ restrictVecEmb 9 (getD3 id3).b9 cb ∘ restrictVecEmb 8 (getD3 id3).c8 cc)
        (o05F o)) [1, 2, 4, 8])) : 5 ≤ k := by
  have hchk := allD3_ok id3 hid3
  unfold checkD3Entry at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hb90⟩, hb9⟩, _⟩, hc80⟩, hc8⟩, hr1⟩, hr2⟩, hr3⟩, hbnd⟩, hcert⟩
  obtain ⟨hpol1, hwf1⟩ := checkRestrictPol_sound 10 (by omega) o05Pol (getD3 id3).q1 (getD3 id3).a ha0 ha o05Pol_wf hr1 o05F o05F_hasPolar4 ca
  obtain ⟨hpol2, hwf2⟩ := checkRestrictPol_sound 9 (by omega) (getD3 id3).q1 (getD3 id3).q2 (getD3 id3).b9 hb90 hb9 hwf1 hr2 _ hpol1 cb
  obtain ⟨hpol3, hwf3⟩ := checkRestrictPol_sound 8 (by omega) (getD3 id3).q2 (getD3 id3).q3 (getD3 id3).c8 hc80 hc8 hwf2 hr3 _ hpol2 cc
  have hlb := checkCert4O_sound 7 (by omega) (getD3 id3).q3 [] (fun _ h => by cases h) _ hpol3 hwf3 4 [1, 2, 4, 8]
    (getD3 id3).cert hcert (program_raw_to_oracle0 prog)
  rw [hbnd] at hlb; exact hlb

theorem o05_d2_lower (id2 : Nat) (hid2 : id2 < numD2Orbs) (ca cb : Bool) {k : Nat}
    (prog : Restriction.Program k (rawInputs 8)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 (getD2 id2).a ca ∘ restrictVecEmb 9 (getD2 id2).b9 cb) (o05F o)) [1, 2, 4, 8])) :
    6 ≤ k := by
  have hchk := allD2_ok id2 hid2
  unfold O05ColCheck.checkD2Entry at hchk
  obtain ⟨hpre, hbody⟩ := Bool.and_eq_true_iff.mp hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre
  rcases hpre with ⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha⟩, hb0⟩, hb⟩, hb9eq⟩, hb90⟩, hb9⟩, hr1⟩, hr2⟩
  obtain ⟨hpol1, hwf1⟩ := checkRestrictPol_sound 10 (by omega) o05Pol (getD2 id2).q1 (getD2 id2).a ha0 ha o05Pol_wf hr1 o05F o05F_hasPolar4 ca
  obtain ⟨hpol2, hwf2⟩ := checkRestrictPol_sound 9 (by omega) (getD2 id2).q1 (getD2 id2).q2 (getD2 id2).b9 hb90 hb9 hwf1 hr2 _ hpol1 cb
  let F2 : Fin 4 → Signal (Vec 8) := fun o => Restriction.pull (restrictVecEmb 10 (getD2 id2).a ca ∘ restrictVecEmb 9 (getD2 id2).b9 cb) (o05F o)
  cases hd0 : (getD2 id2).isD0 with
  | true =>
    rw [hd0] at hbody; rw [ite_eq_left rfl] at hbody
    obtain ⟨hbnd, hcert⟩ := Bool.and_eq_true_iff.mp hbody
    have hlb := checkCert4O_sound 8 (by omega) (getD2 id2).q2 [] (fun _ h => by cases h) F2 hpol2 hwf2 4 [1, 2, 4, 8]
      (getD2 id2).cert hcert (program_raw_to_oracle0 prog)
    rw [beq_iff_eq.mp hbnd] at hlb; exact hlb
  | false =>
    rw [hd0] at hbody; rw [ite_eq_right (by decide)] at hbody
    obtain ⟨h12, hpAll⟩ := Bool.and_eq_true_iff.mp hbody
    obtain ⟨hR2, hPl2⟩ := Bool.and_eq_true_iff.mp h12
    have hpAll' := List.all_eq_true.mp hpAll
    have hKilledW : ∀ (w : Nat) (cw : Bool) {r : Nat}, 0 < w → w < 256 →
        treeLookup (getD2 id2).route2 8 w ≠ 0 →
        Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 w cw) (outFam F2 [1, 2, 4, 8])) →
        5 ≤ r := by
      intro w cw r hw0 hw hnz prW
      have hrw := checkRangeBin_sound (checkRoute2Norm (getD2 id2).a (getD2 id2).b (getD2 id2).b9 (getD2 id2).route2)
        8 1 256 w (by decide) hR2 hw0 hw
      unfold checkRoute2Norm at hrw
      rw [ite_eq_right (by rw [beq_false_of_ne hnz]; decide)] at hrw
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hrw
      rcases hrw with ⟨⟨⟨⟨⟨⟨⟨⟨hid3, hsid⟩, hm1⟩, hm2⟩, hm3⟩, hne12⟩, hne31⟩, hne32⟩, hne312⟩
      let id3 := treeLookup (getD2 id2).route2 8 w / 2048 - 1
      let sid := treeLookup (getD2 id2).route2 8 w % 2048
      have hd3chk := allD3_ok id3 hid3
      unfold checkD3Entry at hd3chk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd3chk
      rcases hd3chk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha30, ha3⟩, hb30⟩, hb3⟩, hc30⟩, hc3⟩, hb3_9eq⟩, hb3_90⟩, hb3_9⟩, hc3_8eq⟩, hc3_80⟩, hc3_8⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      have prW' : Restriction.Program r (rawInputs 7)
          (outFam (fun o => Restriction.pull (restrictVecEmb 10 (getD2 id2).a ca ∘ restrictVecEmb 9 (getD2 id2).b9 cb ∘ restrictVecEmb 8 w cw) (o05F o)) [1, 2, 4, 8]) := by
        apply decode prW
        rintro _ ⟨m, hm, rfl⟩
        exact .base _ ⟨comb4 F2 m, ⟨m, hm, rfl⟩, funext fun z => by simp [F2, Restriction.pull, Function.comp, comb4]⟩
      obtain ⟨cA, cB, cC, pr3⟩ := transport_d3 sid hsid (getD2 id2).a (getD2 id2).b (getD2 id2).b9 w
        (getD3 id3).a (getD3 id3).b (getD3 id3).c (getD3 id3).b9 (getD3 id3).c8 ca cb cw
        ha0 ha hb0 hb hb9eq hb90 hb9 hw0 hw ha30 ha3 hb30 hb3 hc30 hc3 hb3_9eq hb3_90 hb3_9 hc3_8eq hc3_80 hc3_8
        hm1 hm2 hm3 hne12 hne31 hne32 hne312 prW'
      exact o05_d3_lower id3 hid3 cA cB cC pr3
    have hCase : ∀ (u v : Nat) (cu cv : Bool) {r : Nat},
        0 < u → u < v → v < xor11 u v → xor11 u v < 256 →
        Restriction.Program r (oracleInputs 8 [u, v]) (outFam F2 [1, 2, 4, 8]) →
        Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 u cu) (outFam F2 [1, 2, 4, 8])) →
        Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 v cv) (outFam F2 [1, 2, 4, 8])) →
        Restriction.Program r (rawInputs 7) (image (restrictVecEmb 8 (xor11 u v) (xor cu (xor cv true))) (outFam F2 [1, 2, 4, 8])) →
        5 ≤ r := by
      intro u v cu cv r hu0 huv hvuv hltuv pOr pU pV pUV
      by_cases hku : treeLookup (getD2 id2).route2 8 u ≠ 0
      · exact hKilledW u cu hu0 (by omega) hku pU
      · by_cases hkv : treeLookup (getD2 id2).route2 8 v ≠ 0
        · exact hKilledW v cv (by omega) (by omega) hkv pV
        · by_cases hkuv : treeLookup (getD2 id2).route2 8 (xor11 u v) ≠ 0
          · exact hKilledW (xor11 u v) (xor cu (xor cv true)) (by omega) hltuv hkuv pUV
          · have hzu : treeLookup (getD2 id2).route2 8 u = 0 := Classical.not_not.mp hku
            have hzv : treeLookup (getD2 id2).route2 8 v = 0 := Classical.not_not.mp hkv
            have hzuv : treeLookup (getD2 id2).route2 8 (xor11 u v) = 0 := Classical.not_not.mp hkuv
            have hrow := checkRangeBin_sound (checkRoute2PlaneRow (getD2 id2).route2 (getD2 id2).planes2)
              8 1 256 u (by decide) hPl2 hu0 (by omega)
            simp only [checkRoute2PlaneRow, hzu, beq_self_eq_true, ↓reduceIte] at hrow
            have hcell := checkRangeBin_sound _ 8 (u + 1) 256 v (by change 256 - (u + 1) ≤ 256; omega) hrow (by omega) (by omega)
            simp only [show decide (v < xor11 u v) = true from decide_eq_true hvuv,
              hzv, hzuv, beq_self_eq_true, Bool.and_self, ↓reduceIte, hasPlane2, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcell
            obtain ⟨pl, hmem, rfl, rfl⟩ := hcell
            have hpl := hpAll' pl hmem
            obtain ⟨hpl_pre, hpl_body⟩ := Bool.and_eq_true_iff.mp hpl
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hpl_pre
            rcases hpl_pre with ⟨⟨⟨⟨_, hu_lt⟩, _⟩, hv_lt⟩, _⟩
            cases hpr : pl.isPR with
            | true =>
              rw [hpr] at hpl_body; rw [ite_eq_left rfl] at hpl_body
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpl_body
              rcases hpl_body with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hprW0, hprW⟩, hin⟩, _⟩, _⟩, hcm0⟩, hcm⟩, hprC⟩, hres⟩, hbnd⟩, hcert⟩
              have hlb := checkPeelRestrict_elim (by omega) (getD2 id2).q2 pl.prQ F2 hpol2 hwf2
                (Or.inr rfl) (fun h => by cases h) pl.u pl.v pl.prD pl.prW pl.prCm pl.cert
                hu_lt hv_lt hprW0 hprW hin hcm0 hcm hprC hres hbnd hcert pOr
              omega
            | false =>
              rw [hpr] at hpl_body; rw [ite_eq_right (by decide)] at hpl_body
              obtain ⟨hbnd, hcert⟩ := Bool.and_eq_true_iff.mp hpl_body
              have hlb := checkCert4O_sound 8 (by omega) (getD2 id2).q2 [pl.u, pl.v]
                (fun wf hwf' => by simp at hwf'; rcases hwf' with rfl | rfl <;> assumption)
                F2 hpol2 hwf2 4 [1, 2, 4, 8] pl.cert hcert pOr
              rw [beq_iff_eq.mp hbnd] at hlb; exact hlb
    have hprogF2 : Restriction.Program k (rawInputs 8) (outFam F2 [1, 2, 4, 8]) := prog
    clear prog
    induction k with
    | zero =>
      have h0res : ∀ w cw, Restriction.Program 0 (rawInputs 7) (image (restrictVecEmb 8 w cw) (outFam F2 [1, 2, 4, 8])) :=
        fun w cw => programPull hprogF2 (restrictVecEmb 8 w cw) (by rintro _ ⟨i, rfl⟩; exact restrictVecEmb_aff 8 w cw i)
      have h0or : Restriction.Program 0 (oracleInputs 8 [1, 2]) (outFam F2 [1, 2, 4, 8]) :=
        program_image_id (programPull hprogF2 id (fun f hf => .base f (Or.inl hf)))
      have := hCase 1 2 false false (by omega) (by omega) (by decide) (by decide) h0or (h0res 1 false) (h0res 2 false) (h0res 3 true)
      omega
    | succ k' ihk =>
      rcases peel_first_gate_norm 8 (by omega) hprogF2 with hsmall |
        ⟨u, v, cu, cv, hu0, huv, hvuv, hltuv, _, pOr, pU, pV, pUV⟩
      · exact Nat.le_trans (ihk hsmall) (Nat.le_succ k')
      · have := hCase u v cu cv hu0 huv hvuv hltuv pOr pU pV pUV; omega

/-! ### 5. Claim 3B (`s`-plane `[4, 9]` Collapse Lower Bound: `6 ≤ r`) -/

/-- Helper: pull `oracleInputs 9 [restrictForm 10 w 4, restrictForm 10 w 9]` along an embedding
    `emb : A → Vec 10` with `dotVec 10 w (emb q) = cw` into `Mixed m (oracleInputs n [4, 9])`
    whenever `emb` preserves `c = coord 2` as `z 2` and `a ⊕ d = coord 0 ⊕ coord 3` as `z 0 ⊕ z 3`. -/
private theorem pull_s_oracle_to_mixed {m n : Nat} (hn : 6 ≤ n) (hn11 : n ≤ 11)
    (w : Nat) (hw0 : 0 < w) (hw : w < 1024) (cw : Bool)
    (emb : Vec n × Bits m → Vec 10)
    (hdotW : ∀ q, dotVec 10 w (emb q) = cw)
    (hcoord_aff : ∀ i : Fin 10, Restriction.Aff (Mixed m (oracleInputs n [4, 9])) (fun q => emb q i))
    (hc_eq : ∀ q, emb q 2 = q.1 ⟨2, by omega⟩)
    (had_eq : ∀ q, xor (emb q 0) (emb q 3) = xor (q.1 ⟨0, by omega⟩) (q.1 ⟨3, by omega⟩))
    {k : Nat} {T : Family (Vec 10)}
    (prog : Restriction.Program k (oracleInputs 9 [restrictForm 10 w 4, restrictForm 10 w 9])
      (image (restrictVecEmb 10 w cw) T)) :
    Restriction.Program k (Mixed m (oracleInputs n [4, 9])) (image emb T) := by
  let e : Vec n × Bits m → Vec 9 := fun q => dropCoord 10 (ctz11 w) (emb q)
  have hcomp : ∀ q, restrictVecEmb 10 w cw (e q) = emb q := fun q =>
    restrictVecEmb_dropCoord 10 w (by omega) hw0 hw cw (emb q) (hdotW q)
  have hfin10 : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  have hdot10_4 : ∀ x : Vec 10, dotVec 10 4 x = x 2 := fun x => by
    unfold dotVec; rw [hfin10]
    change xor (false && x 0) (xor (false && x 1) (xor (true && x 2) (xor (false && x 3)
      (xor (false && x 4) (xor (false && x 5) (xor (false && x 6) (xor (false && x 7)
        (xor (false && x 8) (xor (false && x 9) false))))))))) = x 2
    simp
  have hdot10_9 : ∀ x : Vec 10, dotVec 10 9 x = xor (x 0) (x 3) := fun x => by
    unfold dotVec; rw [hfin10]
    change xor (true && x 0) (xor (false && x 1) (xor (false && x 2) (xor (true && x 3)
      (xor (false && x 4) (xor (false && x 5) (xor (false && x 6) (xor (false && x 7)
        (xor (false && x 8) (xor (false && x 9) false))))))))) = xor (x 0) (x 3)
    simp
  have hdotn_4 : ∀ z : Vec n, dotVec n 4 z = z ⟨2, by omega⟩ := fun z => by
    have := dotVec_basisVec n 4
    have hsum : ∀ x : Vec n, dotVec n 4 x = x ⟨2, by omega⟩ := fun x => by
      -- Since 4 = pow2 2 and 2 < n:
      have h1 : ∀ i : Fin n, bit11 4 i.val = (i.val == 2) := fun ⟨iv, hiv⟩ => by
        match iv with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
      have hfold : ∀ L : List (Fin n), L.Nodup →
          L.foldr (fun i acc => xor ((i.val == 2) && x i) acc) false =
          if ⟨2, by omega⟩ ∈ L then x ⟨2, by omega⟩ else false := by
        intro L; induction L with
        | nil => intro _; rfl
        | cons a as ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          simp only [List.foldr_cons, ih hnd.2, List.mem_cons]
          by_cases ha : a = ⟨2, by omega⟩
          · subst ha
            have hnot : ¬ (⟨2, by omega⟩ ∈ as) := hnd.1
            simp [hnot]
          · have hne : (a.val == 2) = false := beq_false_of_ne (fun h => ha (Fin.ext h))
            have hne' : ¬ (⟨2, by omega⟩ = a) := Ne.symm ha
            simp [hne, hne']
      unfold dotVec
      have hmap : (List.finRange n).foldr (fun i acc => xor (bit11 4 i.val && x i) acc) false =
          (List.finRange n).foldr (fun i acc => xor ((i.val == 2) && x i) acc) false := by
        congr 1; funext i acc; rw [h1 i]
      rw [hmap, hfold (List.finRange n) (List.nodup_finRange n), ite_eq_left (List.mem_finRange _)]
    exact hsum z
  have hdotn_9 : ∀ z : Vec n, dotVec n 9 z = xor (z ⟨0, by omega⟩) (z ⟨3, by omega⟩) := fun z => by
    have h1 : ∀ i : Fin n, bit11 9 i.val = ((i.val == 0) || (i.val == 3)) := fun ⟨iv, hiv⟩ => by
      match iv with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
    have hfold : ∀ L : List (Fin n), L.Nodup →
        L.foldr (fun i acc => xor (((i.val == 0) || (i.val == 3)) && z i) acc) false =
        xor (if ⟨0, by omega⟩ ∈ L then z ⟨0, by omega⟩ else false)
            (if ⟨3, by omega⟩ ∈ L then z ⟨3, by omega⟩ else false) := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons a as ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        simp only [List.foldr_cons, ih hnd.2, List.mem_cons]
        by_cases ha0 : a = ⟨0, by omega⟩
        · subst ha0
          have hnot0 : ¬ (⟨0, by omega⟩ ∈ as) := hnd.1
          have hne3 : ¬ ((⟨3, by omega⟩ : Fin n) = ⟨0, by omega⟩) := by intro h; have h' := congrArg Fin.val h; dsimp only at h'; omega
          simp only [beq_self_eq_true, Bool.true_or, Bool.true_and, true_or, hne3, false_or, ↓reduceIte, hnot0, Bool.false_xor]
        · by_cases ha3 : a = ⟨3, by omega⟩
          · subst ha3
            have hnot3 : ¬ (⟨3, by omega⟩ ∈ as) := hnd.1
            have hne0 : ¬ ((⟨0, by omega⟩ : Fin n) = ⟨3, by omega⟩) := by intro h; have h' := congrArg Fin.val h; dsimp only at h'; omega
            simp only [beq_self_eq_true, Bool.or_true, Bool.true_and, hne0, false_or, true_or, ↓reduceIte, hnot3, Bool.xor_false]
            cases (if ⟨0, by omega⟩ ∈ as then z ⟨0, by omega⟩ else false) <;> cases z ⟨3, by omega⟩ <;> rfl
          · have hne0 : (a.val == 0) = false := beq_false_of_ne (fun h => ha0 (Fin.ext h))
            have hne3 : (a.val == 3) = false := beq_false_of_ne (fun h => ha3 (Fin.ext h))
            have hne0' : ¬ ((⟨0, by omega⟩ : Fin n) = a) := Ne.symm ha0
            have hne3' : ¬ ((⟨3, by omega⟩ : Fin n) = a) := Ne.symm ha3
            simp [hne0, hne3, hne0', hne3']
    unfold dotVec
    have hmap : (List.finRange n).foldr (fun i acc => xor (bit11 9 i.val && z i) acc) false =
        (List.finRange n).foldr (fun i acc => xor (((i.val == 0) || (i.val == 3)) && z i) acc) false := by
      congr 1; funext i acc; rw [h1 i]
    rw [hmap, hfold (List.finRange n) (List.nodup_finRange n),
        ite_eq_left (List.mem_finRange _), ite_eq_left (List.mem_finRange _)]
  have hinv_e : ∀ (f : Signal (Vec 9)),
      (∀ x d : Vec 9, (∀ wf ∈ [restrictForm 10 w 4, restrictForm 10 w 9], dotVec 9 wf d = false) → f (xorVec x d) = f x) →
      ∀ q1 q2 : Vec n × Bits m,
        q1.1 ⟨2, by omega⟩ = q2.1 ⟨2, by omega⟩ →
        xor (q1.1 ⟨0, by omega⟩) (q1.1 ⟨3, by omega⟩) = xor (q2.1 ⟨0, by omega⟩) (q2.1 ⟨3, by omega⟩) →
        f (e q1) = f (e q2) := by
    intro f hinv q1 q2 hc had
    let d : Vec 9 := xorVec (e q1) (e q2)
    have heq : e q1 = xorVec (e q2) d := by
      funext i; simp only [d, xorVec]; cases e q1 i <;> cases e q2 i <;> rfl
    rw [heq]
    apply hinv (e q2) d
    intro wf hwf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
    rcases hwf with rfl | rfl
    · have e1 := dotVec_pull_restrictVecEmb 10 w 4 (by omega) hw0 hw cw (e q1)
      have e2 := dotVec_pull_restrictVecEmb 10 w 4 (by omega) hw0 hw cw (e q2)
      rw [hcomp q1, hdot10_4, hc_eq q1] at e1
      rw [hcomp q2, hdot10_4, hc_eq q2] at e2
      dsimp only [d]; rw [dotVec_xor_right]
      revert e1 e2; rw [hc]
      generalize (bit11 4 (ctz11 w) && cw) = k0; generalize dotVec 9 (restrictForm 10 w 4) (e q1) = d1
      generalize dotVec 9 (restrictForm 10 w 4) (e q2) = d2; generalize q2.1 ⟨2, by omega⟩ = c0
      cases k0 <;> cases d1 <;> cases d2 <;> cases c0 <;> decide
    · have e1 := dotVec_pull_restrictVecEmb 10 w 9 (by omega) hw0 hw cw (e q1)
      have e2 := dotVec_pull_restrictVecEmb 10 w 9 (by omega) hw0 hw cw (e q2)
      rw [hcomp q1, hdot10_9, had_eq q1] at e1
      rw [hcomp q2, hdot10_9, had_eq q2] at e2
      dsimp only [d]; rw [dotVec_xor_right]
      revert e1 e2; rw [had]
      generalize (bit11 9 (ctz11 w) && cw) = k0; generalize dotVec 9 (restrictForm 10 w 9) (e q1) = d1
      generalize dotVec 9 (restrictForm 10 w 9) (e q2) = d2
      generalize xor (q2.1 ⟨0, by omega⟩) (q2.1 ⟨3, by omega⟩) = ad0
      cases k0 <;> cases d1 <;> cases d2 <;> cases ad0 <;> decide
  have hp := programPull prog e (C := Mixed m (oracleInputs n [4, 9])) (by
    rintro f (⟨j, rfl⟩ | hinv)
    · exact hcoord_aff ⟨if j.val < ctz11 w then j.val else j.val + 1, by have := j.isLt; split <;> omega⟩
    · let z0 : Bits m := by
        clear f hinv prog emb hdotW hcoord_aff hc_eq had_eq e hcomp hinv_e
        induction m with | zero => exact () | succ m' ih => exact (false, ih)
      let fn : Signal (Vec n) := fun z => f (e (z, z0))
      have hfn_or : oracleInputs n [4, 9] fn := Or.inr fun z d hd => by
        have hd4 := hd 4 (.head _); have hd9 := hd 9 (.tail _ (.head _))
        rw [hdotn_4] at hd4; rw [hdotn_9] at hd9
        apply hinv_e f hinv (xorVec z d, z0) (z, z0)
        · simp only [xorVec, hd4, Bool.xor_false]
        · simp only [xorVec]
          revert hd9; generalize z ⟨0, by omega⟩ = a0; generalize d ⟨0, by omega⟩ = da
          generalize z ⟨3, by omega⟩ = d0; generalize d ⟨3, by omega⟩ = dd
          cases a0 <;> cases da <;> cases d0 <;> cases dd <;> decide
      let zeroB : Bits m := z0
      have hdot0 : ∀ b : Bits m, dot m zeroB b = false := by
        clear f hinv prog emb hdotW hcoord_aff hc_eq had_eq e hcomp hinv_e fn hfn_or
        dsimp only [zeroB, z0]
        induction m with
        | zero => intro _; rfl
        | succ m' ih => intro ⟨b0, bs⟩; simp [dot, ih bs]
      refine .base _ ⟨fn, zeroB, .signal hfn_or, funext fun ⟨z, b⟩ => ?_⟩
      simp only [Restriction.pull, mix, hdot0 b, Bool.xor_false, fn]
      exact hinv_e f hinv (z, b) (z, z0) rfl rfl)
  apply decode hp
  rintro _ ⟨t, ht, rfl⟩
  exact .base _ ⟨Restriction.pull (restrictVecEmb 10 w cw) t, ⟨t, ht, rfl⟩, funext fun q => by simp [Restriction.pull, hcomp q]⟩

/-- Helper: split off the last coordinate of `Vec (n + 1)` as a `Bits 1` private variable,
    preserving `oracleInputs [4, 9]` whenever `6 ≤ n ≤ 10`. -/
private theorem oracle_split_last (n : Nat) (hn : 6 ≤ n) (hn10 : n ≤ 10)
    {k : Nat} {T : Family (Vec (n + 1))}
    (prog : Restriction.Program k (oracleInputs (n + 1) [4, 9]) T) :
    let split : Vec n × Bits 1 → Vec (n + 1) := fun ⟨z, (v, _)⟩ i => if h : i.val < n then z ⟨i.val, h⟩ else v
    Restriction.Program k (Mixed 1 (oracleInputs n [4, 9])) (image split T) := by
  intro split
  have hdot_4_eq : ∀ (m : Nat) (hm : 6 ≤ m) (hm11 : m ≤ 11) (z : Vec m), dotVec m 4 z = z ⟨2, by omega⟩ := by
    intro m hm hm11 z
    have h1 : ∀ i : Fin m, bit11 4 i.val = (i.val == 2) := fun ⟨iv, hiv⟩ => by
      match iv with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
    have hfold : ∀ L : List (Fin m), L.Nodup →
        L.foldr (fun i acc => xor ((i.val == 2) && z i) acc) false =
        if ⟨2, by omega⟩ ∈ L then z ⟨2, by omega⟩ else false := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons a as ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        simp only [List.foldr_cons, ih hnd.2, List.mem_cons]
        by_cases ha : a = ⟨2, by omega⟩
        · subst ha; have hnot : ¬ (⟨2, by omega⟩ ∈ as) := hnd.1; simp [hnot]
        · have hne : (a.val == 2) = false := beq_false_of_ne (fun h => ha (Fin.ext h))
          have hne' : ¬ (⟨2, by omega⟩ = a) := Ne.symm ha
          simp [hne, hne']
    unfold dotVec
    rw [show (List.finRange m).foldr (fun i acc => xor (bit11 4 i.val && z i) acc) false =
             (List.finRange m).foldr (fun i acc => xor ((i.val == 2) && z i) acc) false from
          congrFun (congrFun (congrArg List.foldr (by funext i acc; rw [h1 i])) false) (List.finRange m),
        hfold (List.finRange m) (List.nodup_finRange m), ite_eq_left (List.mem_finRange _)]
  have hdot_9_eq : ∀ (m : Nat) (hm : 6 ≤ m) (hm11 : m ≤ 11) (z : Vec m),
      dotVec m 9 z = xor (z ⟨0, by omega⟩) (z ⟨3, by omega⟩) := by
    intro m hm hm11 z
    have h1 : ∀ i : Fin m, bit11 9 i.val = ((i.val == 0) || (i.val == 3)) := fun ⟨iv, hiv⟩ => by
      match iv with | 0|1|2|3|4|5|6|7|8|9|10 => rfl | _+11 => omega
    have hfold : ∀ L : List (Fin m), L.Nodup →
        L.foldr (fun i acc => xor (((i.val == 0) || (i.val == 3)) && z i) acc) false =
        xor (if ⟨0, by omega⟩ ∈ L then z ⟨0, by omega⟩ else false)
            (if ⟨3, by omega⟩ ∈ L then z ⟨3, by omega⟩ else false) := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons a as ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        simp only [List.foldr_cons, ih hnd.2, List.mem_cons]
        by_cases ha0 : a = ⟨0, by omega⟩
        · subst ha0; have hnot0 : ¬ (⟨0, by omega⟩ ∈ as) := hnd.1
          have hne3 : ¬ ((⟨3, by omega⟩ : Fin m) = ⟨0, by omega⟩) := by intro h; have h' := congrArg Fin.val h; dsimp only at h'; omega
          simp only [beq_self_eq_true, Bool.true_or, Bool.true_and, true_or, hne3, false_or, ↓reduceIte, hnot0, Bool.false_xor]
        · by_cases ha3 : a = ⟨3, by omega⟩
          · subst ha3; have hnot3 : ¬ (⟨3, by omega⟩ ∈ as) := hnd.1
            have hne0 : ¬ ((⟨0, by omega⟩ : Fin m) = ⟨3, by omega⟩) := by intro h; have h' := congrArg Fin.val h; dsimp only at h'; omega
            simp only [beq_self_eq_true, Bool.or_true, Bool.true_and, hne0, false_or, true_or, ↓reduceIte, hnot3, Bool.xor_false]
            cases (if ⟨0, by omega⟩ ∈ as then z ⟨0, by omega⟩ else false) <;> cases z ⟨3, by omega⟩ <;> rfl
          · have hne0 : (a.val == 0) = false := beq_false_of_ne (fun h => ha0 (Fin.ext h))
            have hne3 : (a.val == 3) = false := beq_false_of_ne (fun h => ha3 (Fin.ext h))
            have hne0' : ¬ ((⟨0, by omega⟩ : Fin m) = a) := Ne.symm ha0
            have hne3' : ¬ ((⟨3, by omega⟩ : Fin m) = a) := Ne.symm ha3
            simp [hne0, hne3, hne0', hne3']
    unfold dotVec
    rw [show (List.finRange m).foldr (fun i acc => xor (bit11 9 i.val && z i) acc) false =
             (List.finRange m).foldr (fun i acc => xor (((i.val == 0) || (i.val == 3)) && z i) acc) false from
          congrFun (congrFun (congrArg List.foldr (by funext i acc; rw [h1 i])) false) (List.finRange m),
        hfold (List.finRange m) (List.nodup_finRange m), ite_eq_left (List.mem_finRange _), ite_eq_left (List.mem_finRange _)]
  apply programPull prog split
  rintro f (⟨⟨i, hi⟩, rfl⟩ | hinv)
  · by_cases hn' : i < n
    · exact .base _ ⟨fun z => z ⟨i, hn'⟩, (false, ()), .signal (Or.inl ⟨⟨i, hn'⟩, rfl⟩),
        funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, split, hn', mix, dot]⟩
    · exact .base _ ⟨fun _ => false, (true, ()), .const false,
        funext fun ⟨_, (v, ())⟩ => by simp [Restriction.pull, split, hn', mix, dot]⟩
  · let fn : Signal (Vec n) := fun z => f (split (z, (false, ())))
    have hfn_or : oracleInputs n [4, 9] fn := Or.inr fun z d hd => by
      let d1 : Vec (n + 1) := fun i => if h : i.val < n then d ⟨i.val, h⟩ else false
      have heq : split (xorVec z d, (false, ())) = xorVec (split (z, (false, ()))) d1 := by
        funext ⟨i, hi⟩; by_cases hn' : i < n <;> simp [split, d1, xorVec, hn']
      change f (split (xorVec z d, (false, ()))) = f (split (z, (false, ())))
      rw [heq]; apply hinv _ d1
      have hd4 := hd 4 (.head _); have hd9 := hd 9 (.tail _ (.head _))
      rw [hdot_4_eq n hn (by omega) d] at hd4; rw [hdot_9_eq n hn (by omega) d] at hd9
      intro wf hwf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
      rcases hwf with rfl | rfl
      · rw [hdot_4_eq (n + 1) (by omega) (by omega) d1]; simpa [d1, show 2 < n by omega] using hd4
      · rw [hdot_9_eq (n + 1) (by omega) (by omega) d1]; simpa [d1, show 0 < n by omega, show 3 < n by omega] using hd9
    refine .base _ ⟨fn, (false, ()), .signal hfn_or, funext fun ⟨z, (v, ())⟩ => ?_⟩
    simp only [Restriction.pull, mix, dot, Bool.false_and, Bool.xor_false, fn]
    cases v
    · rfl
    · have hb_ne : ∀ (a b : Fin (n + 1)), a.val ≠ b.val → basisVec (n + 1) b a = false :=
        fun a b h => decide_eq_false (fun he => h (congrArg Fin.val he))
      have heq : split (z, (true, ())) = xorVec (split (z, (false, ()))) (basisVec (n + 1) ⟨n, by omega⟩) := by
        funext ⟨i, hi⟩
        by_cases hn' : i < n
        · simp only [split, xorVec, dite_eq_left hn', hb_ne ⟨i, hi⟩ ⟨n, by omega⟩ (by dsimp only; omega), Bool.xor_false]
        · have hieq : i = n := by omega
          subst hieq; simp [split, xorVec, basisVec]
      rw [heq]; apply hinv _ (basisVec (n + 1) ⟨n, by omega⟩)
      intro wf hwf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
      rcases hwf with rfl | rfl
      · rw [hdot_4_eq (n + 1) (by omega) (by omega)]
        exact hb_ne ⟨2, by omega⟩ ⟨n, by omega⟩ (by dsimp only; omega)
      · rw [hdot_9_eq (n + 1) (by omega) (by omega)]
        rw [hb_ne ⟨0, by omega⟩ ⟨n, by omega⟩ (by dsimp only; omega), hb_ne ⟨3, by omega⟩ ⟨n, by omega⟩ (by dsimp only; omega)]; rfl

/-- Helper: drop the last coordinate of `Vec (n + 1)` by setting it to `false`, preserving `oracleInputs [4, 9]`. -/
private theorem oracle_drop_last (n : Nat) (hn : 6 ≤ n) (hn10 : n ≤ 10)
    {k : Nat} {T : Family (Vec (n + 1))}
    (prog : Restriction.Program k (oracleInputs (n + 1) [4, 9]) T) :
    let emb : Vec n → Vec (n + 1) := fun z i => if h : i.val < n then z ⟨i.val, h⟩ else false
    Restriction.Program k (oracleInputs n [4, 9]) (image emb T) := by
  intro emb
  have hp := oracle_split_last n hn hn10 prog
  have hp2 := programPull hp (fun z : Vec n => (z, (false, ()))) (C := oracleInputs n [4, 9]) (by
    rintro _ ⟨g, ⟨b, ⟨⟩⟩, hg, rfl⟩
    have heq : Restriction.pull (fun z : Vec n => (z, (false, ()))) (fun q => mix 1 g (b, ()) q) = g :=
      funext fun z => by simp [Restriction.pull, mix, dot]
    rw [heq]; clear heq
    induction hg with
    | const c => exact .konst c
    | signal h => exact .base _ h
    | add _ _ ih1 ih2 => exact .add ih1 ih2)
  apply decode hp2
  rintro _ ⟨t, ht, rfl⟩
  exact .base _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩

/-- **Algebraic Claim 3B (`w = 8`):** `6 ≤ r`. -/
private theorem o05_claim3B_8 (cw : Bool) {r : Nat}
    (pImg : Restriction.Program r (oracleInputs 9 [restrictForm 10 8 4, restrictForm 10 8 9])
    (image (restrictVecEmb 10 8 cw) (outFam o05F [1, 2, 4, 8]))) : 6 ≤ r := by
  have hfin10 : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  let emb : Vec 6 × Bits 2 → Vec 10 := fun ⟨z, (x0, x1, _)⟩ i =>
    match i.val with
    | 0 => xor (xor (z 0) (z 3)) cw | 1 => z 1 | 2 => z 2 | 3 => cw
    | 4 => xor (z 3) cw | 5 => false | 6 => x0 | 7 => x1 | 8 => z 4 | _ => z 5
  have hdot : ∀ q, dotVec 10 8 (emb q) = cw := fun ⟨z, (x0, x1, _)⟩ => by
    unfold dotVec; rw [hfin10]
    change xor (false && _) (xor (false && _) (xor (false && _) (xor (true && cw)
      (xor (false && _) (xor (false && _) (xor (false && _) (xor (false && _)
        (xor (false && _) (xor (false && _) false))))))))) = cw
    simp
  have haff : ∀ i : Fin 10, Restriction.Aff (Mixed 2 (oracleInputs 6 [4, 9])) (fun q => emb q i) := fun ⟨i, hi⟩ => by
    match i with
    | 0 => exact .base _ ⟨fun z => xor (xor (z 0) (z 3)) cw, (false, false, ()),
             .add (.add (.signal (Or.inl ⟨0, rfl⟩)) (.signal (Or.inl ⟨3, rfl⟩))) (.const cw),
             funext fun ⟨z, (x0, x1, ())⟩ => by change xor (xor (z 0) (z 3)) cw = xor (xor (xor (z 0) (z 3)) cw) (xor (false && x0) (xor (false && x1) false)); simp⟩
    | 1 => exact .base _ ⟨fun z => z 1, (false, false, ()), .signal (Or.inl ⟨1, rfl⟩), funext fun ⟨z, (x0, x1, ())⟩ => by change z 1 = xor (z 1) (xor (false && x0) (xor (false && x1) false)); simp⟩
    | 2 => exact .base _ ⟨fun z => z 2, (false, false, ()), .signal (Or.inl ⟨2, rfl⟩), funext fun ⟨z, (x0, x1, ())⟩ => by change z 2 = xor (z 2) (xor (false && x0) (xor (false && x1) false)); simp⟩
    | 3 => exact .konst cw
    | 4 => exact .base _ ⟨fun z => xor (z 3) cw, (false, false, ()), .add (.signal (Or.inl ⟨3, rfl⟩)) (.const cw), funext fun ⟨z, (x0, x1, ())⟩ => by change xor (z 3) cw = xor (xor (z 3) cw) (xor (false && x0) (xor (false && x1) false)); simp⟩
    | 5 => exact .konst false
    | 6 => exact .base _ ⟨fun _ => false, (true, false, ()), .const false, funext fun ⟨_, (x0, x1, ())⟩ => by change x0 = xor false (xor (true && x0) (xor (false && x1) false)); simp⟩
    | 7 => exact .base _ ⟨fun _ => false, (false, true, ()), .const false, funext fun ⟨_, (x0, x1, ())⟩ => by change x1 = xor false (xor (false && x0) (xor (true && x1) false)); simp⟩
    | 8 => exact .base _ ⟨fun z => z 4, (false, false, ()), .signal (Or.inl ⟨4, rfl⟩), funext fun ⟨z, (x0, x1, ())⟩ => by change z 4 = xor (z 4) (xor (false && x0) (xor (false && x1) false)); simp⟩
    | 9 => exact .base _ ⟨fun z => z 5, (false, false, ()), .signal (Or.inl ⟨5, rfl⟩), funext fun ⟨z, (x0, x1, ())⟩ => by change z 5 = xor (z 5) (xor (false && x0) (xor (false && x1) false)); simp⟩
    | _ + 10 => omega
  have hp1 := pull_s_oracle_to_mixed (by omega) (by omega) 8 (by omega) (by decide) cw emb hdot haff
    (fun ⟨z, _⟩ => rfl) (fun ⟨z, _⟩ => by change xor (xor (xor (z 0) (z 3)) cw) cw = xor (z 0) (z 3); cases z 0 <;> cases z 3 <;> cases cw <;> rfl) pImg
  let g2 : Vec 6 → Bits 2 := fun z => (xor (xor (z 0) (z 3)) cw, z 1, ())
  let outs : List (Vec 6 × Bits 2 → Bool) :=
    [(fun q => target 2 (fun _ => false) g2 q.1 q.2), (fun q => ayF 0 q.1), (fun q => ayF 1 q.1)]
  have hp2 : Restriction.Program r (Mixed 2 (oracleInputs 6 [4, 9])) (fun f => f ∈ outs) := by
    apply decode hp1
    intro f hf; simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine .base _ ⟨comb4 o05F 1, ⟨1, .head _, rfl⟩, funext fun ⟨z, (x0, x1, ())⟩ => ?_⟩
      rw [Restriction.pull, comb4_1]
      change xor false (xor (xor (xor (z 0) (z 3)) cw && x0) (xor (z 1 && x1) false)) =
        xor (xor (xor (z 0) (z 3)) cw && x0) (z 1 && x1)
      simp
    · refine .base _ ⟨comb4 o05F 4, ⟨4, .tail _ (.tail _ (.head _)), rfl⟩, funext fun ⟨z, (x0, x1, ())⟩ => ?_⟩
      rw [Restriction.pull, comb4_4]
      change xor (z 0 && z 4) (z 1 && z 5) =
        xor (xor (xor (xor (z 0) (z 3)) cw) (xor (z 3) cw) && z 4) (xor (z 1) false && z 5)
      cases z 0 <;> cases z 3 <;> cases cw <;> simp
    · refine .base _ ⟨comb4 o05F 8, ⟨8, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩, funext fun ⟨z, (x0, x1, ())⟩ => ?_⟩
      rw [Restriction.pull, comb4_8]
      change xor (z 2 && z 4) (z 3 && z 5) =
        xor (z 2 && z 4) (xor cw (xor (z 3) cw) && z 5)
      cases z 3 <;> cases cw <;> simp
  have hsurj : ∀ t : Bits 2, ∃ z : Vec 6, g2 z = t := fun ⟨t0, t1, ()⟩ =>
    ⟨fun i => match i.val with | 0 => xor t0 cw | 1 => t1 | _ => false, by
      dsimp only [g2]; cases t0 <;> cases cw <;> rfl⟩
  obtain ⟨r', _, hrr, pr'⟩ := eliminate_section r 2 (oracleInputs 6 [4, 9]) (fun _ => false) g2
    hsurj outs (.head _) (program_to_pv hp2)
  have pAy : Restriction.Program r' (oracleInputs 6 [4, 9]) (outFam ayF [1, 2]) := by
    apply decode (pv_to_program pr')
    rintro _ ⟨m, hm, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · rw [comb4_1]; exact .base _ (List.mem_map.mpr ⟨fun q => ayF 0 q.1, .tail _ (.head _), rfl⟩)
    · rw [comb4_2]; exact .base _ (List.mem_map.mpr ⟨fun q => ayF 1 q.1, .tail _ (.tail _ (.head _)), rfl⟩)
  have hlb := o05_single_col_lower pAy
  omega

/-- **Algebraic Claim 3B (`w = 64`):** `6 ≤ r`. -/
private theorem o05_claim3B_64 (cw : Bool) {r : Nat}
    (pImg : Restriction.Program r (oracleInputs 9 [restrictForm 10 64 4, restrictForm 10 64 9])
    (image (restrictVecEmb 10 64 cw) (outFam o05F [1, 2, 4, 8]))) : 6 ≤ r := by
  have hfin10 : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  let emb : Vec 8 × Bits 1 → Vec 10 := fun ⟨z, (b, _)⟩ i =>
    match i.val with
    | 0 => xor (xor (z 0) (z 3)) (z 7) | 1 => b | 2 => z 2 | 3 => z 7
    | 4 => xor (z 3) (z 7) | 5 => xor b (z 1) | 6 => cw | 7 => z 6 | 8 => z 4 | _ => z 5
  have hdot : ∀ q, dotVec 10 64 (emb q) = cw := fun ⟨z, (b, _)⟩ => by
    unfold dotVec; rw [hfin10]
    change xor (false && _) (xor (false && _) (xor (false && _) (xor (false && _)
      (xor (false && _) (xor (false && _) (xor (true && cw) (xor (false && _)
        (xor (false && _) (xor (false && _) false))))))))) = cw
    simp
  have haff : ∀ i : Fin 10, Restriction.Aff (Mixed 1 (oracleInputs 8 [4, 9])) (fun q => emb q i) := fun ⟨i, hi⟩ => by
    match i with
    | 0 => exact .base _ ⟨fun z => xor (xor (z 0) (z 3)) (z 7), (false, ()),
             .add (.add (.signal (Or.inl ⟨0, rfl⟩)) (.signal (Or.inl ⟨3, rfl⟩))) (.signal (Or.inl ⟨7, rfl⟩)),
             funext fun ⟨z, (b, ())⟩ => by change xor (xor (z 0) (z 3)) (z 7) = xor (xor (xor (z 0) (z 3)) (z 7)) (xor (false && b) false); simp⟩
    | 1 => exact .base _ ⟨fun _ => false, (true, ()), .const false, funext fun ⟨_, (b, ())⟩ => by change b = xor false (xor (true && b) false); simp⟩
    | 2 => exact .base _ ⟨fun z => z 2, (false, ()), .signal (Or.inl ⟨2, rfl⟩), funext fun ⟨z, (b, ())⟩ => by change z 2 = xor (z 2) (xor (false && b) false); simp⟩
    | 3 => exact .base _ ⟨fun z => z 7, (false, ()), .signal (Or.inl ⟨7, rfl⟩), funext fun ⟨z, (b, ())⟩ => by change z 7 = xor (z 7) (xor (false && b) false); simp⟩
    | 4 => exact .base _ ⟨fun z => xor (z 3) (z 7), (false, ()), .add (.signal (Or.inl ⟨3, rfl⟩)) (.signal (Or.inl ⟨7, rfl⟩)), funext fun ⟨z, (b, ())⟩ => by change xor (z 3) (z 7) = xor (xor (z 3) (z 7)) (xor (false && b) false); simp⟩
    | 5 => exact .base _ ⟨fun z => z 1, (true, ()), .signal (Or.inl ⟨1, rfl⟩), funext fun ⟨z, (b, ())⟩ => by change xor b (z 1) = xor (z 1) (xor (true && b) false); cases b <;> cases z 1 <;> rfl⟩
    | 6 => exact .konst cw
    | 7 => exact .base _ ⟨fun z => z 6, (false, ()), .signal (Or.inl ⟨6, rfl⟩), funext fun ⟨z, (b, ())⟩ => by change z 6 = xor (z 6) (xor (false && b) false); simp⟩
    | 8 => exact .base _ ⟨fun z => z 4, (false, ()), .signal (Or.inl ⟨4, rfl⟩), funext fun ⟨z, (b, ())⟩ => by change z 4 = xor (z 4) (xor (false && b) false); simp⟩
    | 9 => exact .base _ ⟨fun z => z 5, (false, ()), .signal (Or.inl ⟨5, rfl⟩), funext fun ⟨z, (b, ())⟩ => by change z 5 = xor (z 5) (xor (false && b) false); simp⟩
    | _ + 10 => omega
  have hp1 := pull_s_oracle_to_mixed (by omega) (by omega) 64 (by omega) (by decide) cw emb hdot haff
    (fun ⟨z, _⟩ => rfl) (fun ⟨z, _⟩ => by change xor (xor (xor (z 0) (z 3)) (z 7)) (z 7) = xor (z 0) (z 3); cases z 0 <;> cases z 3 <;> cases z 7 <;> rfl) pImg
  let outs1 : List (Vec 8 × Bits 1 → Bool) :=
    [(fun q => target 1 (fun z => xor (xor (z 0) (z 3)) (z 7) && cw) (fun z => (z 6, ())) q.1 q.2),
     (fun q => xor (q.1 2 && cw) (q.1 7 && q.1 6)),
     (fun q => xor (q.1 0 && q.1 4) (q.1 1 && q.1 5)),
     (fun q => xor (q.1 2 && q.1 4) (q.1 3 && q.1 5))]
  have hp2 : Restriction.Program r (Mixed 1 (oracleInputs 8 [4, 9])) (fun f => f ∈ outs1) := by
    apply decode hp1
    intro f hf; simp only [outs1, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine .base _ ⟨comb4 o05F 1, ⟨1, .head _, rfl⟩, funext fun ⟨z, (b, ())⟩ => ?_⟩
      rw [Restriction.pull, comb4_1]
      change xor (xor (xor (z 0) (z 3)) (z 7) && cw) (xor (z 6 && b) false) =
        xor (xor (xor (z 0) (z 3)) (z 7) && cw) (b && z 6)
      cases z 6 <;> cases b <;> simp
    · refine .base _ ⟨comb4 o05F 2, ⟨2, .tail _ (.head _), rfl⟩, funext fun ⟨z, (_, ())⟩ => ?_⟩
      rw [Restriction.pull, comb4_2]; rfl
    · refine .base _ ⟨comb4 o05F 4, ⟨4, .tail _ (.tail _ (.head _)), rfl⟩, funext fun ⟨z, (b, ())⟩ => ?_⟩
      rw [Restriction.pull, comb4_4]
      change xor (z 0 && z 4) (z 1 && z 5) =
        xor (xor (xor (xor (z 0) (z 3)) (z 7)) (xor (z 3) (z 7)) && z 4) (xor b (xor b (z 1)) && z 5)
      cases z 0 <;> cases z 1 <;> cases z 3 <;> cases z 7 <;> cases b <;> simp
    · refine .base _ ⟨comb4 o05F 8, ⟨8, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩, funext fun ⟨z, (_, ())⟩ => ?_⟩
      rw [Restriction.pull, comb4_8]
      change xor (z 2 && z 4) (z 3 && z 5) =
        xor (z 2 && z 4) (xor (z 7) (xor (z 3) (z 7)) && z 5)
      cases z 3 <;> cases z 7 <;> simp
  have hsurj1 : ∀ t : Bits 1, ∃ z : Vec 8, (z 6, ()) = t := fun ⟨t0, ()⟩ => ⟨fun i => if i.val == 6 then t0 else false, rfl⟩
  obtain ⟨r1, s1, hr1, pr1⟩ := eliminate_section r 1 (oracleInputs 8 [4, 9]) (fun z => xor (xor (z 0) (z 3)) (z 7) && cw)
    (fun z => (z 6, ())) hsurj1 outs1 (.head _) (program_to_pv hp2)
  have hp3 := oracle_split_last 7 (by omega) (by omega) (pv_to_program pr1)
  let outs2 : List (Vec 7 × Bits 1 → Bool) :=
    [(fun q => target 1 (fun z => z 2 && cw) (fun z => (z 6, ())) q.1 q.2),
     (fun q => xor (q.1 0 && q.1 4) (q.1 1 && q.1 5)),
     (fun q => xor (q.1 2 && q.1 4) (q.1 3 && q.1 5))]
  have hp4 : Restriction.Program r1 (Mixed 1 (oracleInputs 7 [4, 9])) (fun f => f ∈ outs2) := by
    apply decode hp3
    intro f hf; simp only [outs2, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine .base _ ⟨_, List.mem_map.mpr ⟨_, .tail _ (.head _), rfl⟩, funext fun ⟨z, (d, ())⟩ => ?_⟩
      change xor (z 2 && cw) (xor (z 6 && d) false) = xor (z 2 && cw) (d && z 6); cases z 6 <;> cases d <;> simp
    · refine .base _ ⟨_, List.mem_map.mpr ⟨_, .tail _ (.tail _ (.head _)), rfl⟩, funext fun ⟨z, (_, ())⟩ => rfl⟩
    · refine .base _ ⟨_, List.mem_map.mpr ⟨_, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩, funext fun ⟨z, (_, ())⟩ => rfl⟩
  have hsurj2 : ∀ t : Bits 1, ∃ z : Vec 7, (z 6, ()) = t := fun ⟨t0, ()⟩ => ⟨fun i => if i.val == 6 then t0 else false, rfl⟩
  obtain ⟨r2, s2, hr2, pr2⟩ := eliminate_section r1 1 (oracleInputs 7 [4, 9]) (fun z => z 2 && cw)
    (fun z => (z 6, ())) hsurj2 outs2 (.head _) (program_to_pv hp4)
  have hp5 := oracle_drop_last 6 (by omega) (by omega) (pv_to_program pr2)
  have pAy : Restriction.Program r2 (oracleInputs 6 [4, 9]) (outFam ayF [1, 2]) := by
    apply decode hp5
    rintro _ ⟨m, hm, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · rw [comb4_1]
      exact .base _ ⟨_, List.mem_map.mpr ⟨_, .tail _ (.head _), rfl⟩, rfl⟩
    · rw [comb4_2]
      exact .base _ ⟨_, List.mem_map.mpr ⟨_, .tail _ (.tail _ (.head _)), rfl⟩, rfl⟩
  have hlb := o05_single_col_lower pAy
  omega

/-- **Algebraic Claim 3B (`w = 65`):** `6 ≤ r`. -/
private theorem o05_claim3B_65 (cw : Bool) {r : Nat}
    (pImg : Restriction.Program r (oracleInputs 9 [restrictForm 10 65 4, restrictForm 10 65 9])
    (image (restrictVecEmb 10 65 cw) (outFam o05F [1, 2, 4, 8]))) : 6 ≤ r := by
  have hfin10 : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  let emb : Vec 8 × Bits 1 → Vec 10 := fun ⟨z, (b, _)⟩ i =>
    match i.val with
    | 0 => xor (xor (z 0) (z 3)) (z 7) | 1 => b | 2 => z 2 | 3 => z 7
    | 4 => xor (z 3) (z 7) | 5 => xor b (z 1)
    | 6 => xor (xor (xor (z 0) (z 3)) (z 7)) cw | 7 => z 6 | 8 => z 4 | _ => z 5
  have hdot : ∀ q, dotVec 10 65 (emb q) = cw := fun ⟨z, (b, _)⟩ => by
    unfold dotVec; rw [hfin10]
    change xor (true && xor (xor (z 0) (z 3)) (z 7)) (xor (false && _) (xor (false && _) (xor (false && _)
      (xor (false && _) (xor (false && _) (xor (true && xor (xor (xor (z 0) (z 3)) (z 7)) cw) (xor (false && _)
        (xor (false && _) (xor (false && _) false))))))))) = cw
    cases z 0 <;> cases z 3 <;> cases z 7 <;> cases cw <;> rfl
  have haff : ∀ i : Fin 10, Restriction.Aff (Mixed 1 (oracleInputs 8 [4, 9])) (fun q => emb q i) := fun ⟨i, hi⟩ => by
    match i with
    | 0 => exact .base _ ⟨fun z => xor (xor (z 0) (z 3)) (z 7), (false, ()),
             .add (.add (.signal (Or.inl ⟨0, rfl⟩)) (.signal (Or.inl ⟨3, rfl⟩))) (.signal (Or.inl ⟨7, rfl⟩)),
             funext fun ⟨z, (b, ())⟩ => by change xor (xor (z 0) (z 3)) (z 7) = xor (xor (xor (z 0) (z 3)) (z 7)) (xor (false && b) false); simp⟩
    | 1 => exact .base _ ⟨fun _ => false, (true, ()), .const false, funext fun ⟨_, (b, ())⟩ => by change b = xor false (xor (true && b) false); simp⟩
    | 2 => exact .base _ ⟨fun z => z 2, (false, ()), .signal (Or.inl ⟨2, rfl⟩), funext fun ⟨z, (b, ())⟩ => by change z 2 = xor (z 2) (xor (false && b) false); simp⟩
    | 3 => exact .base _ ⟨fun z => z 7, (false, ()), .signal (Or.inl ⟨7, rfl⟩), funext fun ⟨z, (b, ())⟩ => by change z 7 = xor (z 7) (xor (false && b) false); simp⟩
    | 4 => exact .base _ ⟨fun z => xor (z 3) (z 7), (false, ()), .add (.signal (Or.inl ⟨3, rfl⟩)) (.signal (Or.inl ⟨7, rfl⟩)), funext fun ⟨z, (b, ())⟩ => by change xor (z 3) (z 7) = xor (xor (z 3) (z 7)) (xor (false && b) false); simp⟩
    | 5 => exact .base _ ⟨fun z => z 1, (true, ()), .signal (Or.inl ⟨1, rfl⟩), funext fun ⟨z, (b, ())⟩ => by change xor b (z 1) = xor (z 1) (xor (true && b) false); cases b <;> cases z 1 <;> rfl⟩
    | 6 => exact .base _ ⟨fun z => xor (xor (xor (z 0) (z 3)) (z 7)) cw, (false, ()),
             .add (.add (.add (.signal (Or.inl ⟨0, rfl⟩)) (.signal (Or.inl ⟨3, rfl⟩))) (.signal (Or.inl ⟨7, rfl⟩))) (.const cw),
             funext fun ⟨z, (b, ())⟩ => by change xor (xor (xor (z 0) (z 3)) (z 7)) cw = xor (xor (xor (xor (z 0) (z 3)) (z 7)) cw) (xor (false && b) false); simp⟩
    | 7 => exact .base _ ⟨fun z => z 6, (false, ()), .signal (Or.inl ⟨6, rfl⟩), funext fun ⟨z, (b, ())⟩ => by change z 6 = xor (z 6) (xor (false && b) false); simp⟩
    | 8 => exact .base _ ⟨fun z => z 4, (false, ()), .signal (Or.inl ⟨4, rfl⟩), funext fun ⟨z, (b, ())⟩ => by change z 4 = xor (z 4) (xor (false && b) false); simp⟩
    | 9 => exact .base _ ⟨fun z => z 5, (false, ()), .signal (Or.inl ⟨5, rfl⟩), funext fun ⟨z, (b, ())⟩ => by change z 5 = xor (z 5) (xor (false && b) false); simp⟩
    | _ + 10 => omega
  have hp1 := pull_s_oracle_to_mixed (by omega) (by omega) 65 (by omega) (by decide) cw emb hdot haff
    (fun ⟨z, _⟩ => rfl) (fun ⟨z, _⟩ => by change xor (xor (xor (z 0) (z 3)) (z 7)) (z 7) = xor (z 0) (z 3); cases z 0 <;> cases z 3 <;> cases z 7 <;> rfl) pImg
  let outs1 : List (Vec 8 × Bits 1 → Bool) :=
    [(fun q => target 1 (fun z => xor (xor (z 0) (z 3)) (z 7) && xor (xor (xor (z 0) (z 3)) (z 7)) cw) (fun z => (z 6, ())) q.1 q.2),
     (fun q => xor (q.1 2 && xor (xor (xor (q.1 0) (q.1 3)) (q.1 7)) cw) (q.1 7 && q.1 6)),
     (fun q => xor (q.1 0 && q.1 4) (q.1 1 && q.1 5)),
     (fun q => xor (q.1 2 && q.1 4) (q.1 3 && q.1 5))]
  have hp2 : Restriction.Program r (Mixed 1 (oracleInputs 8 [4, 9])) (fun f => f ∈ outs1) := by
    apply decode hp1
    intro f hf; simp only [outs1, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine .base _ ⟨comb4 o05F 1, ⟨1, .head _, rfl⟩, funext fun ⟨z, (b, ())⟩ => ?_⟩
      rw [Restriction.pull, comb4_1]
      change xor (xor (xor (z 0) (z 3)) (z 7) && xor (xor (xor (z 0) (z 3)) (z 7)) cw) (xor (z 6 && b) false) =
        xor (xor (xor (z 0) (z 3)) (z 7) && xor (xor (xor (z 0) (z 3)) (z 7)) cw) (b && z 6)
      cases z 6 <;> cases b <;> simp
    · refine .base _ ⟨comb4 o05F 2, ⟨2, .tail _ (.head _), rfl⟩, funext fun ⟨z, (_, ())⟩ => ?_⟩
      rw [Restriction.pull, comb4_2]; rfl
    · refine .base _ ⟨comb4 o05F 4, ⟨4, .tail _ (.tail _ (.head _)), rfl⟩, funext fun ⟨z, (b, ())⟩ => ?_⟩
      rw [Restriction.pull, comb4_4]
      change xor (z 0 && z 4) (z 1 && z 5) =
        xor (xor (xor (xor (z 0) (z 3)) (z 7)) (xor (z 3) (z 7)) && z 4) (xor b (xor b (z 1)) && z 5)
      cases z 0 <;> cases z 1 <;> cases z 3 <;> cases z 7 <;> cases b <;> simp
    · refine .base _ ⟨comb4 o05F 8, ⟨8, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩, funext fun ⟨z, (_, ())⟩ => ?_⟩
      rw [Restriction.pull, comb4_8]
      change xor (z 2 && z 4) (z 3 && z 5) =
        xor (z 2 && z 4) (xor (z 7) (xor (z 3) (z 7)) && z 5)
      cases z 3 <;> cases z 7 <;> simp
  have hsurj1 : ∀ t : Bits 1, ∃ z : Vec 8, (z 6, ()) = t := fun ⟨t0, ()⟩ => ⟨fun i => if i.val == 6 then t0 else false, rfl⟩
  obtain ⟨r1, s1, hr1, pr1⟩ := eliminate_section r 1 (oracleInputs 8 [4, 9]) _ (fun z => (z 6, ())) hsurj1 outs1 (.head _) (program_to_pv hp2)
  have hp3 := oracle_split_last 7 (by omega) (by omega) (pv_to_program pr1)
  let outs2 : List (Vec 7 × Bits 1 → Bool) :=
    [(fun q => target 1 (fun z => z 2 && xor (xor (z 0) (z 3)) cw) (fun z => (xor (z 2) (z 6), ())) q.1 q.2),
     (fun q => xor (q.1 0 && q.1 4) (q.1 1 && q.1 5)),
     (fun q => xor (q.1 2 && q.1 4) (q.1 3 && q.1 5))]
  have hp4 : Restriction.Program r1 (Mixed 1 (oracleInputs 7 [4, 9])) (fun f => f ∈ outs2) := by
    apply decode hp3
    intro f hf; simp only [outs2, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine .base _ ⟨_, List.mem_map.mpr ⟨_, .tail _ (.head _), rfl⟩, funext fun ⟨z, (d, ())⟩ => ?_⟩
      change xor (z 2 && xor (xor (z 0) (z 3)) cw) (xor (xor (z 2) (z 6) && d) false) =
        xor (z 2 && xor (xor (xor (z 0) (z 3)) d) cw) (d && z 6)
      cases z 0 <;> cases z 2 <;> cases z 3 <;> cases z 6 <;> cases d <;> cases cw <;> rfl
    · refine .base _ ⟨_, List.mem_map.mpr ⟨_, .tail _ (.tail _ (.head _)), rfl⟩, funext fun ⟨z, (_, ())⟩ => rfl⟩
    · refine .base _ ⟨_, List.mem_map.mpr ⟨_, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩, funext fun ⟨z, (_, ())⟩ => rfl⟩
  have hsurj2 : ∀ t : Bits 1, ∃ z : Vec 7, (xor (z 2) (z 6), ()) = t := fun ⟨t0, ()⟩ =>
    ⟨fun i => if i.val == 6 then t0 else false, by change (xor false t0, ()) = (t0, ()); simp⟩
  obtain ⟨r2, s2, hr2, pr2⟩ := eliminate_section r1 1 (oracleInputs 7 [4, 9]) (fun z => z 2 && xor (xor (z 0) (z 3)) cw)
    (fun z => (xor (z 2) (z 6), ())) hsurj2 outs2 (.head _) (program_to_pv hp4)
  have hp5 := oracle_drop_last 6 (by omega) (by omega) (pv_to_program pr2)
  have pAy : Restriction.Program r2 (oracleInputs 6 [4, 9]) (outFam ayF [1, 2]) := by
    apply decode hp5
    rintro _ ⟨m, hm, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · rw [comb4_1]
      exact .base _ ⟨_, List.mem_map.mpr ⟨_, .tail _ (.head _), rfl⟩, rfl⟩
    · rw [comb4_2]
      exact .base _ ⟨_, List.mem_map.mpr ⟨_, .tail _ (.tail _ (.head _)), rfl⟩, rfl⟩
  have hlb := o05_single_col_lower pAy
  omega

/-- **Algebraic Claim 3B (`w = 128`):** `6 ≤ r`. -/
private theorem o05_claim3B_128 (cw : Bool) {r : Nat}
    (pImg : Restriction.Program r (oracleInputs 9 [restrictForm 10 128 4, restrictForm 10 128 9])
    (image (restrictVecEmb 10 128 cw) (outFam o05F [1, 2, 4, 8]))) : 6 ≤ r := by
  have hfin10 : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  let emb : Vec 7 × Bits 1 → Vec 10 := fun ⟨z, (d, _)⟩ i =>
    match i.val with
    | 0 => xor (xor (z 0) (z 3)) d | 1 => false | 2 => z 2 | 3 => d
    | 4 => xor (z 3) d | 5 => z 1 | 6 => z 6 | 7 => cw | 8 => z 4 | _ => z 5
  have hdot : ∀ q, dotVec 10 128 (emb q) = cw := fun ⟨z, (d, _)⟩ => by
    unfold dotVec; rw [hfin10]
    change xor (false && _) (xor (false && _) (xor (false && _) (xor (false && _)
      (xor (false && _) (xor (false && _) (xor (false && _) (xor (true && cw)
        (xor (false && _) (xor (false && _) false))))))))) = cw
    simp
  have haff : ∀ i : Fin 10, Restriction.Aff (Mixed 1 (oracleInputs 7 [4, 9])) (fun q => emb q i) := fun ⟨i, hi⟩ => by
    match i with
    | 0 => exact .base _ ⟨fun z => xor (z 0) (z 3), (true, ()), .add (.signal (Or.inl ⟨0, rfl⟩)) (.signal (Or.inl ⟨3, rfl⟩)), funext fun ⟨z, (d, ())⟩ => by change xor (xor (z 0) (z 3)) d = xor (xor (z 0) (z 3)) (xor (true && d) false); simp⟩
    | 1 => exact .konst false
    | 2 => exact .base _ ⟨fun z => z 2, (false, ()), .signal (Or.inl ⟨2, rfl⟩), funext fun ⟨z, (d, ())⟩ => by change z 2 = xor (z 2) (xor (false && d) false); simp⟩
    | 3 => exact .base _ ⟨fun _ => false, (true, ()), .const false, funext fun ⟨_, (d, ())⟩ => by change d = xor false (xor (true && d) false); simp⟩
    | 4 => exact .base _ ⟨fun z => z 3, (true, ()), .signal (Or.inl ⟨3, rfl⟩), funext fun ⟨z, (d, ())⟩ => by change xor (z 3) d = xor (z 3) (xor (true && d) false); simp⟩
    | 5 => exact .base _ ⟨fun z => z 1, (false, ()), .signal (Or.inl ⟨1, rfl⟩), funext fun ⟨z, (d, ())⟩ => by change z 1 = xor (z 1) (xor (false && d) false); simp⟩
    | 6 => exact .base _ ⟨fun z => z 6, (false, ()), .signal (Or.inl ⟨6, rfl⟩), funext fun ⟨z, (d, ())⟩ => by change z 6 = xor (z 6) (xor (false && d) false); simp⟩
    | 7 => exact .konst cw
    | 8 => exact .base _ ⟨fun z => z 4, (false, ()), .signal (Or.inl ⟨4, rfl⟩), funext fun ⟨z, (d, ())⟩ => by change z 4 = xor (z 4) (xor (false && d) false); simp⟩
    | 9 => exact .base _ ⟨fun z => z 5, (false, ()), .signal (Or.inl ⟨5, rfl⟩), funext fun ⟨z, (d, ())⟩ => by change z 5 = xor (z 5) (xor (false && d) false); simp⟩
    | _ + 10 => omega
  have hp1 := pull_s_oracle_to_mixed (by omega) (by omega) 128 (by omega) (by decide) cw emb hdot haff
    (fun ⟨z, _⟩ => rfl) (fun ⟨z, (d, _)⟩ => by change xor (xor (xor (z 0) (z 3)) d) d = xor (z 0) (z 3); cases z 0 <;> cases z 3 <;> cases d <;> rfl) pImg
  let outs1 : List (Vec 7 × Bits 1 → Bool) :=
    [(fun q => target 1 (fun z => xor (z 0) (z 3) && z 6) (fun z => (z 6, ())) q.1 q.2),
     (fun q => q.1 2 && q.1 6),
     (fun q => xor (q.1 0 && q.1 4) (q.1 1 && q.1 5)),
     (fun q => xor (q.1 2 && q.1 4) (q.1 3 && q.1 5))]
  have hp2 : Restriction.Program r (Mixed 1 (oracleInputs 7 [4, 9])) (fun f => f ∈ outs1) := by
    apply decodeWithInputs hp1
    intro f hf; simp only [outs1, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine .base _ (Or.inr ⟨comb4 o05F 1, ⟨1, .head _, rfl⟩, funext fun ⟨z, (d, ())⟩ => ?_⟩)
      rw [Restriction.pull, comb4_1]
      change xor (xor (z 0) (z 3) && z 6) (xor (z 6 && d) false) =
        xor (xor (xor (z 0) (z 3)) d && z 6) (false && cw)
      cases z 0 <;> cases z 3 <;> cases z 6 <;> cases d <;> simp
    · have heq : (fun q : Vec 7 × Bits 1 => q.1 2 && q.1 6) =
          plus (fun q => if cw then q.2.1 else false) (Restriction.pull emb (comb4 o05F 2)) := by
        funext ⟨z, (d, ())⟩
        rw [plus, Restriction.pull, comb4_2]
        change (z 2 && z 6) = xor (if cw then d else false) (xor (z 2 && z 6) (d && cw))
        cases z 2 <;> cases z 6 <;> cases d <;> cases cw <;> rfl
      rw [heq]; refine .add ?_ (.base _ (Or.inr ⟨comb4 o05F 2, ⟨2, .tail _ (.head _), rfl⟩, rfl⟩))
      cases cw
      · exact .konst false
      · exact .base _ (Or.inl ⟨fun _ => false, (true, ()), .const false, funext fun ⟨_, (d, ())⟩ => by simp [mix, dot]⟩)
    · refine .base _ (Or.inr ⟨comb4 o05F 4, ⟨4, .tail _ (.tail _ (.head _)), rfl⟩, funext fun ⟨z, (d, ())⟩ => ?_⟩)
      rw [Restriction.pull, comb4_4]
      change xor (z 0 && z 4) (z 1 && z 5) =
        xor (xor (xor (xor (z 0) (z 3)) d) (xor (z 3) d) && z 4) (xor false (z 1) && z 5)
      cases z 0 <;> cases z 3 <;> cases d <;> simp
    · refine .base _ (Or.inr ⟨comb4 o05F 8, ⟨8, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩, funext fun ⟨z, (d, ())⟩ => ?_⟩)
      rw [Restriction.pull, comb4_8]
      change xor (z 2 && z 4) (z 3 && z 5) =
        xor (z 2 && z 4) (xor d (xor (z 3) d) && z 5)
      cases z 3 <;> cases d <;> simp
  have hsurj1 : ∀ t : Bits 1, ∃ z : Vec 7, (z 6, ()) = t := fun ⟨t0, ()⟩ => ⟨fun i => if i.val == 6 then t0 else false, rfl⟩
  obtain ⟨r1, s1, hr1, pr1⟩ := eliminate_section r 1 (oracleInputs 7 [4, 9]) (fun z => xor (z 0) (z 3) && z 6)
    (fun z => (z 6, ())) hsurj1 outs1 (.head _) (program_to_pv hp2)
  have hp3 := oracle_split_last 6 (by omega) (by omega) (pv_to_program pr1)
  let outs2 : List (Vec 6 × Bits 1 → Bool) :=
    [(fun q => target 1 (fun _ => false) (fun z => (z 2, ())) q.1 q.2),
     (fun q => ayF 0 q.1),
     (fun q => ayF 1 q.1)]
  have hp4 : Restriction.Program r1 (Mixed 1 (oracleInputs 6 [4, 9])) (fun f => f ∈ outs2) := by
    apply decode hp3
    intro f hf; simp only [outs2, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine .base _ ⟨_, List.mem_map.mpr ⟨_, .tail _ (.head _), rfl⟩, funext fun ⟨z, (x0, ())⟩ => ?_⟩
      change xor false (xor (z 2 && x0) false) = (z 2 && x0); simp
    · refine .base _ ⟨_, List.mem_map.mpr ⟨_, .tail _ (.tail _ (.head _)), rfl⟩, funext fun ⟨z, (_, ())⟩ => rfl⟩
    · refine .base _ ⟨_, List.mem_map.mpr ⟨_, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩, funext fun ⟨z, (_, ())⟩ => rfl⟩
  have hsurj2 : ∀ t : Bits 1, ∃ z : Vec 6, (z 2, ()) = t := fun ⟨t0, ()⟩ => ⟨fun i => if i.val == 2 then t0 else false, rfl⟩
  obtain ⟨r2, s2, hr2, pr2⟩ := eliminate_section r1 1 (oracleInputs 6 [4, 9]) (fun _ => false)
    (fun z => (z 2, ())) hsurj2 outs2 (.head _) (program_to_pv hp4)
  have pAy : Restriction.Program r2 (oracleInputs 6 [4, 9]) (outFam ayF [1, 2]) := by
    apply decode (pv_to_program pr2)
    rintro _ ⟨m, hm, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · rw [comb4_1]; exact .base _ (List.mem_map.mpr ⟨fun q => ayF 0 q.1, .tail _ (.head _), rfl⟩)
    · rw [comb4_2]; exact .base _ (List.mem_map.mpr ⟨fun q => ayF 1 q.1, .tail _ (.tail _ (.head _)), rfl⟩)
  have hlb := o05_single_col_lower pAy
  omega

/-- **Algebraic Claim 3B Lower Bound (`rep ∈ {8, 64, 65, 128}`):** `6 ≤ r`. -/
private theorem o05_claim3B_alg_lower (w : Nat) (hw : w = 8 ∨ w = 64 ∨ w = 65 ∨ w = 128) (cw : Bool) {r : Nat}
    (prog : Restriction.Program r (oracleInputs 9 [restrictForm 10 w 4, restrictForm 10 w 9])
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 w cw) (o05F o)) [1, 2, 4, 8])) : 6 ≤ r := by
  have pImg : Restriction.Program r (oracleInputs 9 [restrictForm 10 w 4, restrictForm 10 w 9])
      (image (restrictVecEmb 10 w cw) (outFam o05F [1, 2, 4, 8])) := by
    apply decode prog
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact .base _ ⟨m, hm, funext fun y => by simp [Restriction.pull, comb4]⟩
  rcases hw with rfl | rfl | rfl | rfl
  · exact o05_claim3B_8 cw pImg
  · exact o05_claim3B_64 cw pImg
  · exact o05_claim3B_65 cw pImg
  · exact o05_claim3B_128 cw pImg

/-- Helper: restricting `oracleInputs 9 [r1, r2]` by any `w ∈ span(r1, r2)` (`0 < w < 512`)
    collapses the oracle to rank ≤ 1, hence affine over `rawInputs 8`. -/
private theorem oracle2_restrict_span_to_raw (w r1 r2 : Nat)
    (hw0 : 0 < w) (hw : w < 512) (hin : inSpan2 r1 r2 w = true)
    {r : Nat} {T : Family (Vec 9)}
    (prog : Restriction.Program r (oracleInputs 9 [r1, r2]) T) :
    Restriction.Program r (rawInputs 8) (image (restrictVecEmb 9 w false) T) := by
  have h1bit : ∀ (rKeep : Nat) (f : Signal (Vec 9)),
      (∀ y1 y2 : Vec 8,
        dotVec 9 rKeep (restrictVecEmb 9 w false y1) = dotVec 9 rKeep (restrictVecEmb 9 w false y2) →
        f (restrictVecEmb 9 w false y1) = f (restrictVecEmb 9 w false y2)) →
      Restriction.Aff (rawInputs 8) (Restriction.pull (restrictVecEmb 9 w false) f) := by
    intro rKeep f hdep1
    let s : Signal (Vec 8) := fun y => dotVec 9 rKeep (restrictVecEmb 9 w false y)
    have hs_aff : Restriction.Aff (rawInputs 8) s :=
      affPull' (B := rawInputs 9) (dotVec_aff 9 rKeep) (restrictVecEmb 9 w false)
        (by rintro _ ⟨j, rfl⟩; exact restrictVecEmb_aff 9 w false j)
    by_cases hex1 : ∃ y1 : Vec 8, s y1 = true
    · obtain ⟨y1, hy1⟩ := hex1
      by_cases hex0 : ∃ y0 : Vec 8, s y0 = false
      · obtain ⟨y0, hy0⟩ := hex0
        let c0 := f (restrictVecEmb 9 w false y0)
        let c1 := f (restrictVecEmb 9 w false y1)
        have heq : Restriction.pull (restrictVecEmb 9 w false) f =
            if c0 == c1 then (fun _ => c0) else if c0 then plus (fun _ => true) s else s := by
          funext y
          cases hsy : s y with
          | false =>
            have h0 := hdep1 y y0 (by change s y = s y0; rw [hsy, hy0])
            change f (restrictVecEmb 9 w false y) = (if c0 == c1 then (fun _ => c0) else if c0 then plus (fun _ => true) s else s) y
            rw [h0]
            show c0 = (if c0 == c1 then (fun _ => c0) else if c0 then plus (fun _ => true) s else s) y
            generalize c0 = b0; generalize c1 = b1
            cases b0 <;> cases b1 <;> simp [plus, hsy]
          | true =>
            have h1 := hdep1 y y1 (by change s y = s y1; rw [hsy, hy1])
            change f (restrictVecEmb 9 w false y) = (if c0 == c1 then (fun _ => c0) else if c0 then plus (fun _ => true) s else s) y
            rw [h1]
            show c1 = (if c0 == c1 then (fun _ => c0) else if c0 then plus (fun _ => true) s else s) y
            generalize c0 = b0; generalize c1 = b1
            cases b0 <;> cases b1 <;> simp [plus, hsy]
        rw [heq]; cases c0 <;> cases c1 <;> simp
        · exact .konst false
        · exact hs_aff
        · exact .add (.konst true) hs_aff
        · exact .konst true
      · have hall : ∀ y : Vec 8, s y = true := fun y => by
          cases hsy : s y with | true => rfl | false => exact absurd ⟨y, hsy⟩ hex0
        have heq : Restriction.pull (restrictVecEmb 9 w false) f = fun _ => f (restrictVecEmb 9 w false y1) :=
          funext fun y => hdep1 y y1 (by change s y = s y1; rw [hall y, hy1])
        rw [heq]; exact .konst _
    · have hall : ∀ y : Vec 8, s y = false := fun y => by
        cases hsy : s y with | false => rfl | true => exact absurd ⟨y, hsy⟩ hex1
      have heq : Restriction.pull (restrictVecEmb 9 w false) f = fun _ => f (restrictVecEmb 9 w false (zeroVec 8)) :=
        funext fun y => hdep1 y (zeroVec 8) (by change s y = s (zeroVec 8); rw [hall y, hall (zeroVec 8)])
      rw [heq]; exact .konst _
  apply programPull prog (restrictVecEmb 9 w false)
  rintro f (⟨j, rfl⟩ | hinv)
  · exact restrictVecEmb_aff 9 w false j
  · rcases inSpan2_mem hin with hw1 | hw2 | hw3
    · apply h1bit r2 f; intro y1 y2 hreq
      let x1 := restrictVecEmb 9 w false y1; let x2 := restrictVecEmb 9 w false y2
      let d := xorVec x1 x2
      have hx1 : x1 = xorVec x2 d := by funext i; simp only [d, xorVec]; cases x1 i <;> cases x2 i <;> rfl
      change f x1 = f x2; rw [hx1]; apply hinv x2 d
      have hdw : dotVec 9 w d = false := by
        simp only [d, dotVec_xor_right, x1, x2,
          dotVec_restrictVecEmb 9 w (by omega) hw0 hw false y1,
          dotVec_restrictVecEmb 9 w (by omega) hw0 hw false y2, Bool.xor_self]
      have hdr : dotVec 9 r2 d = false := by simp only [d, dotVec_xor_right, x1, x2, hreq, Bool.xor_self]
      rw [hw1] at hdw
      intro wf hwf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
      rcases hwf with rfl | rfl <;> assumption
    · apply h1bit r1 f; intro y1 y2 hreq
      let x1 := restrictVecEmb 9 w false y1; let x2 := restrictVecEmb 9 w false y2
      let d := xorVec x1 x2
      have hx1 : x1 = xorVec x2 d := by funext i; simp only [d, xorVec]; cases x1 i <;> cases x2 i <;> rfl
      change f x1 = f x2; rw [hx1]; apply hinv x2 d
      have hdw : dotVec 9 w d = false := by
        simp only [d, dotVec_xor_right, x1, x2,
          dotVec_restrictVecEmb 9 w (by omega) hw0 hw false y1,
          dotVec_restrictVecEmb 9 w (by omega) hw0 hw false y2, Bool.xor_self]
      have hdr : dotVec 9 r1 d = false := by simp only [d, dotVec_xor_right, x1, x2, hreq, Bool.xor_self]
      rw [hw2] at hdw
      intro wf hwf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
      rcases hwf with rfl | rfl <;> assumption
    · apply h1bit r1 f; intro y1 y2 hreq
      let x1 := restrictVecEmb 9 w false y1; let x2 := restrictVecEmb 9 w false y2
      let d := xorVec x1 x2
      have hx1 : x1 = xorVec x2 d := by funext i; simp only [d, xorVec]; cases x1 i <;> cases x2 i <;> rfl
      change f x1 = f x2; rw [hx1]; apply hinv x2 d
      have hdw : dotVec 9 w d = false := by
        simp only [d, dotVec_xor_right, x1, x2,
          dotVec_restrictVecEmb 9 w (by omega) hw0 hw false y1,
          dotVec_restrictVecEmb 9 w (by omega) hw0 hw false y2, Bool.xor_self]
      have hdr : dotVec 9 r1 d = false := by simp only [d, dotVec_xor_right, x1, x2, hreq, Bool.xor_self]
      rw [hw3, dotVec_xor11_left 9 (by omega) r1 r2, hdr, Bool.false_xor] at hdw
      intro wf hwf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwf
      rcases hwf with rfl | rfl <;> assumption

/-- **Claim 3B Lower Bound:** For every `0 < w < 1024`, restricting `O05` by `w` with `s`-plane oracle
    `[restrictForm 10 w 4, restrictForm 10 w 9]` requires at least `6` gates. -/
theorem o05_claim3B_lower (w : Nat) (hw0 : 0 < w) (hw : w < 1024) (cw : Bool) {r : Nat}
    (prog : Restriction.Program r (oracleInputs 9 [restrictForm 10 w 4, restrictForm 10 w 9])
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 w cw) (o05F o)) [1, 2, 4, 8])) : 6 ≤ r := by
  have horb := allOrb1_ok w hw0 hw
  unfold checkOrb1Entry at horb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at horb
  rcases horb with ⟨⟨hrid, hsid⟩, hact⟩
  let rid := treeLookup orb1Tree 10 w / 2048
  let sid := treeLookup orb1Tree 10 w % 2048
  have hc3b_ex : ∀ i : Fin 46, ∃ e ∈ claim3BList, e.rid = i.val := by
    have hfin : ∀ i : Fin 46, claim3BList.any (fun e => e.rid == i.val) = true := by decide
    intro i; have h := hfin i; simp only [List.any_eq_true, beq_iff_eq] at h; exact h
  obtain ⟨e, hmem, herid⟩ := hc3b_ex ⟨rid, hrid⟩
  have hchk := List.all_eq_true.mp allClaim3B_ok e hmem
  unfold checkClaim3BEntry at hchk
  obtain ⟨hpre, hbody⟩ := Bool.and_eq_true_iff.mp hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre
  rcases hpre with ⟨⟨⟨⟨_, herep⟩, hrep0⟩, hrep_lt⟩, hres⟩
  have hact' : actMat (getSym sid).rows w = e.rep := by dsimp only [rid] at herid; rw [hact, ← herid, ← herep]
  have pRep := transport_d1_oracle sid hsid w e.rep cw hw0 hw hrep0 hrep_lt hact' prog
  obtain ⟨hpol1, hwf1⟩ := checkRestrictPol_sound 10 (by omega) o05Pol e.q1 e.rep hrep0 hrep_lt o05Pol_wf hres o05F o05F_hasPolar4 cw
  let r1 := restrictForm 10 e.rep 4
  let r2 := restrictForm 10 e.rep 9
  have hr1_lt : r1 < pow2 9 := restrictForm_lt 10 e.rep 4 (by omega) hrep0 hrep_lt
  have hr2_lt : r2 < pow2 9 := restrictForm_lt 10 e.rep 9 (by omega) hrep0 hrep_lt
  by_cases hk0 : e.kind = 0
  · rw [ite_eq_left (beq_iff_eq.mpr hk0)] at hbody
    by_cases hnd : (r1 != 0) && (r2 != 0) && (r1 != r2)
    · rw [ite_eq_left hnd] at hbody
      obtain ⟨hbnd, hcert⟩ := Bool.and_eq_true_iff.mp hbody
      have hlb := checkCert4O_sound 9 (by omega) e.q1 [r1, r2]
        (fun wf hwf' => by simp at hwf'; rcases hwf' with rfl | rfl <;> assumption)
        _ hpol1 hwf1 4 [1, 2, 4, 8] e.cert hcert pRep
      rw [beq_iff_eq.mp hbnd] at hlb; exact hlb
    · rw [ite_eq_right hnd] at hbody
      obtain ⟨hbnd, hcert⟩ := Bool.and_eq_true_iff.mp hbody
      have hdeg : r1 = 0 ∨ r2 = 0 ∨ r1 = r2 := by
        by_cases h1 : r1 = 0
        · exact Or.inl h1
        · by_cases h2 : r2 = 0
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : r1 = r2
            · exact Or.inr (Or.inr h3)
            · exact absurd (by simp [h1, h2, h3]) hnd
      have pRaw := program_raw_to_oracle0 (program_oracle_rank1_to_raw (by omega) r1 r2 hr1_lt hr2_lt hdeg pRep)
      have hlb := checkCert4O_sound 9 (by omega) e.q1 [] (fun _ h => by cases h) _ hpol1 hwf1 4 [1, 2, 4, 8] e.cert hcert pRaw
      rw [beq_iff_eq.mp hbnd] at hlb; exact hlb
  · rw [ite_eq_right (by rw [beq_false_of_ne hk0]; decide)] at hbody
    by_cases hk1 : e.kind = 1
    · rw [ite_eq_left (beq_iff_eq.mpr hk1)] at hbody
      simp only [Bool.or_eq_true, beq_iff_eq] at hbody
      have hwhich : e.rep = 8 ∨ e.rep = 64 ∨ e.rep = 65 ∨ e.rep = 128 := by
        rcases hbody with ((h | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      exact o05_claim3B_alg_lower e.rep hwhich cw pRep
    · rw [ite_eq_right (by rw [beq_false_of_ne hk1]; decide)] at hbody
      by_cases hk3 : e.kind = 3
      · rw [ite_eq_left (beq_iff_eq.mpr hk3)] at hbody
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hbody
        rcases hbody with ⟨⟨⟨⟨⟨⟨⟨hcw0, hcw⟩, hin⟩, hid2⟩, hcsym⟩, hm1⟩, hm2⟩, hne⟩
        have hcol_prog : Restriction.Program r (rawInputs 8)
            (outFam (fun o => Restriction.pull (restrictVecEmb 10 e.rep cw ∘ restrictVecEmb 9 e.colW2 false) (o05F o)) [1, 2, 4, 8]) := by
          apply decode (oracle2_restrict_span_to_raw e.colW2 r1 r2 hcw0 hcw hin pRep)
          rintro _ ⟨m, hm, rfl⟩
          exact .base _ ⟨comb4 (fun o => Restriction.pull (restrictVecEmb 10 e.rep cw) (o05F o)) m,
            ⟨m, hm, rfl⟩, funext fun y => by simp [Restriction.pull, Function.comp, comb4]⟩
        have hd2chk := allD2_ok e.colD2Id hid2
        unfold O05ColCheck.checkD2Entry at hd2chk
        obtain ⟨hd2pre, _⟩ := Bool.and_eq_true_iff.mp hd2chk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd2pre
        rcases hd2pre with ⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha⟩, hb0⟩, hb⟩, hb9eq⟩, hb90⟩, hb9⟩, _⟩, _⟩
        obtain ⟨ca2, cb2, pr2⟩ := transport_d2 e.colSym hcsym e.rep e.colW2
          (getD2 e.colD2Id).a (getD2 e.colD2Id).b (getD2 e.colD2Id).b9 cw false
          hrep0 hrep_lt hcw0 hcw ha0 ha hb0 hb hb9eq hb90 hb9 hm1 hm2 hne hcol_prog
        exact o05_d2_lower e.colD2Id hid2 ca2 cb2 pr2
      · rw [ite_eq_right (by rw [beq_false_of_ne hk3]; decide)] at hbody; cases hbody

/-! ### 6. Algebraic Level-1 Lower Bounds (`0x8` via `S7`, `0x41` via `S8`, `0x2`/`0x6` via `B0`/`aux06`) -/

/-- **Fresh-Product Peel (`fresh_bx1_peel`):** Adding a fresh product `b * x1` to one output `f0`
    of a target family `{f0, f1, f2, f3}` increases unrestricted multiplicative complexity by at least `1`. -/
private theorem fresh_bx1_peel {n : Nat} {f0 f1 f2 f3 : Signal (Vec n)} :
    ∀ (k : Nat) (C : Family (Vec n)),
      (∀ f, C f → ∀ _z : Vec n, ∀ _b _x1 : Bool, True) →
      Restriction.Program k
        (addWire (addWire (image (fun q : Vec n × Bool × Bool => q.1) C) (fun q => q.2.1)) (fun q => q.2.2))
        (fun h => h = (fun q => xor (f0 q.1) (q.2.1 && q.2.2)) ∨ h = (fun q => f1 q.1) ∨ h = (fun q => f2 q.1) ∨ h = (fun q => f3 q.1)) →
      ∃ k', k = k' + 1 ∧ Restriction.Program k' C (fun h => h = f0 ∨ h = f1 ∨ h = f2 ∨ h = f3) := by
  intro k; induction k with
  | zero =>
    intro C _ p0
    cases p0 with
    | done h =>
      have haff := h (fun q => xor (f0 q.1) (q.2.1 && q.2.2)) (Or.inl rfl)
      obtain ⟨ax, r1, hr1, ex⟩ := lastCoeff haff
      obtain ⟨ab, r0, hr0, eb⟩ := lastCoeff hr1
      have hconst_bx : ∀ (g : Signal (Vec n × Bool × Bool)),
          Restriction.Aff (image (fun q : Vec n × Bool × Bool => q.1) C) g →
          ∀ z b1 x1 b2 x2, g (z, b1, x1) = g (z, b2, x2) := by
        intro g hg; induction hg with
        | konst c => intro _ _ _ _ _; rfl
        | base u hu => rcases hu with ⟨u0, _, rfl⟩; intro _ _ _ _ _; rfl
        | add _ _ ih1 ih2 => intro z b1 x1 b2 x2; simp only [plus, ih1 z b1 x1 b2 x2, ih2 z b1 x1 b2 x2]
      let z0 : Vec n := zeroVec n
      have e00 := congrFun ex (z0, false, false); rw [congrFun eb (z0, false, false)] at e00
      have e01 := congrFun ex (z0, false, true); rw [congrFun eb (z0, false, true)] at e01
      have e10 := congrFun ex (z0, true, false); rw [congrFun eb (z0, true, false)] at e10
      have e11 := congrFun ex (z0, true, true); rw [congrFun eb (z0, true, true)] at e11
      rw [hconst_bx r0 hr0 z0 false true false false] at e01
      rw [hconst_bx r0 hr0 z0 true false false false] at e10
      rw [hconst_bx r0 hr0 z0 true true false false] at e11
      revert e00 e01 e10 e11
      generalize f0 z0 = fz; generalize r0 (z0, false, false) = rv
      intro e00 e01 e10 e11
      cases ax <;> cases ab <;> cases fz <;> cases rv <;> simp_all
  | succ k ih =>
    intro C htriv pk
    cases pk with
    | gate hu hv tail =>
      rename_i uG vG
      obtain ⟨ux, u1, hu1, eux⟩ := lastCoeff hu
      obtain ⟨ub, u0, hu0, eub⟩ := lastCoeff hu1
      obtain ⟨vx, v1, hv1, evx⟩ := lastCoeff hv
      obtain ⟨vb, v0, hv0, evb⟩ := lastCoeff hv1
      have hpull_C : ∀ (g : Signal (Vec n × Bool × Bool)),
          Restriction.Aff (image (fun q : Vec n × Bool × Bool => q.1) C) g →
          ∃ g0 : Signal (Vec n), Restriction.Aff C g0 ∧ g = fun q => g0 q.1 := by
        intro g hg; induction hg with
        | konst c => exact ⟨fun _ => c, .konst c, rfl⟩
        | base w hw => rcases hw with ⟨w0, hw0, rfl⟩; exact ⟨w0, .base w0 hw0, rfl⟩
        | add _ _ ih1 ih2 =>
          obtain ⟨a, ha, rfl⟩ := ih1; obtain ⟨b, hb, rfl⟩ := ih2
          exact ⟨plus a b, .add ha hb, rfl⟩
      obtain ⟨uC, huC, hu0_eq⟩ := hpull_C u0 hu0
      obtain ⟨vC, hvC, hv0_eq⟩ := hpull_C v0 hv0
      have hkill : ∀ (emb : Vec n → Vec n × Bool × Bool),
          (∀ z, (emb z).1 = z) →
          (∀ z, ((emb z).2.1 && (emb z).2.2) = false) →
          Restriction.Aff C (fun z => (emb z).2.1) →
          Restriction.Aff C (fun z => (emb z).2.2) →
          (∀ z, mul uG vG (emb z) = false) →
          Restriction.Program k C (fun h => h = f0 ∨ h = f1 ∨ h = f2 ∨ h = f3) := by
        intro emb h1 hbx haffB haffX hmul0
        have hp := programPull tail emb (C := C) (by
          rintro f (((⟨g, hg, rfl⟩ | rfl) | rfl) | rfl)
          · have : Restriction.pull emb (Restriction.pull (fun q : Vec n × Bool × Bool => q.1) g) = g :=
              funext fun z => by simp [Restriction.pull, h1 z]
            rw [this]; exact .base g hg
          · exact haffB
          · exact haffX
          · have : Restriction.pull emb (mul uG vG) = fun _ => false := funext hmul0
            rw [this]; exact .konst false)
        apply decode hp
        rintro _ (rfl | rfl | rfl | rfl)
        · exact .base _ ⟨_, Or.inl rfl, funext fun z => by simp [Restriction.pull, h1 z, hbx z]⟩
        · exact .base _ ⟨_, Or.inr (Or.inl rfl), funext fun z => by simp [Restriction.pull, h1 z]⟩
        · exact .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), funext fun z => by simp [Restriction.pull, h1 z]⟩
        · exact .base _ ⟨_, Or.inr (Or.inr (Or.inr rfl)), funext fun z => by simp [Restriction.pull, h1 z]⟩
      cases ub with
      | true =>
        refine ⟨k, rfl, hkill (fun z => (z, uC z, false)) (fun _ => rfl) (fun _ => Bool.and_false _) huC (.konst false) (fun z => ?_)⟩
        simp only [mul, congrFun eux (z, uC z, false), congrFun eub (z, uC z, false), hu0_eq]
        cases ux <;> cases uC z <;> rfl
      | false =>
        cases ux with
        | true =>
          refine ⟨k, rfl, hkill (fun z => (z, false, uC z)) (fun _ => rfl) (fun _ => rfl) (.konst false) huC (fun z => ?_)⟩
          simp only [mul, congrFun eux (z, false, uC z), congrFun eub (z, false, uC z), hu0_eq]
          cases uC z <;> rfl
        | false =>
          cases vb with
          | true =>
            refine ⟨k, rfl, hkill (fun z => (z, vC z, false)) (fun _ => rfl) (fun _ => Bool.and_false _) hvC (.konst false) (fun z => ?_)⟩
            simp only [mul, congrFun evx (z, vC z, false), congrFun evb (z, vC z, false), hv0_eq]
            cases vx <;> cases vC z <;> simp
          | false =>
            cases vx with
            | true =>
              refine ⟨k, rfl, hkill (fun z => (z, false, vC z)) (fun _ => rfl) (fun _ => rfl) (.konst false) hvC (fun z => ?_)⟩
              simp only [mul, congrFun evx (z, false, vC z), congrFun evb (z, false, vC z), hv0_eq]
              cases vC z <;> simp
            | false =>
              -- Neither u nor v depends on (b, x1): push mul uC vC into C and recurse!
              have hmul_eq : mul uG vG = fun q : Vec n × Bool × Bool => mul uC vC q.1 := by
                funext q; simp only [mul, congrFun eux q, congrFun eub q, congrFun evx q, congrFun evb q, hu0_eq, hv0_eq]
                simp
              have tail' : Restriction.Program k
                  (addWire (addWire (image (fun q : Vec n × Bool × Bool => q.1) (addWire C (mul uC vC))) (fun q => q.2.1)) (fun q => q.2.2))
                  (fun h => h = (fun q => xor (f0 q.1) (q.2.1 && q.2.2)) ∨ h = (fun q => f1 q.1) ∨ h = (fun q => f2 q.1) ∨ h = (fun q => f3 q.1)) := by
                apply program_image_id
                apply programPull tail id
                rintro f (((⟨g, hg, rfl⟩ | rfl) | rfl) | rfl)
                · exact .base _ (Or.inl (Or.inl ⟨g, Or.inl hg, rfl⟩))
                · exact .base _ (Or.inl (Or.inr rfl))
                · exact .base _ (Or.inr rfl)
                · rw [hmul_eq]; exact .base _ (Or.inl (Or.inl ⟨mul uC vC, Or.inr rfl, rfl⟩))
              obtain ⟨k', hk', pC'⟩ := ih (addWire C (mul uC vC)) (fun _ _ _ _ _ => trivial) tail'
              exact ⟨k' + 1, by omega, .gate huC hvC pC'⟩

/-- **Level-1 `w = 8` (`d = cw`) Lower Bound (`7 ≤ r`):** `fresh_bx1_peel` + `s7_lower`. -/
private theorem o05_0x8_lower (cw : Bool) {r : Nat}
    (prog : Restriction.Program r (rawInputs 9)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 8 cw) (o05F o)) [1, 2, 4, 8])) : 7 ≤ r := by
  -- Map (z : Vec 7, b, x1) -> Vec 10 with d = cw:
  -- s7F vars: (0:a, 1:c, 2:α, 3:b', 4:x0, 5:y0, 6:y1)
  let emb : Vec 7 × Bool × Bool → Vec 10 := fun ⟨z, b, x1⟩ i =>
    match i.val with
    | 0 => z 0 | 1 => b | 2 => z 1 | 3 => cw | 4 => z 2 | 5 => xor b (z 3)
    | 6 => z 4 | 7 => x1 | 8 => z 5 | _ => z 6
  have hfin10 : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  have hdot : ∀ q, dotVec 10 8 (emb q) = cw := fun ⟨z, b, x1⟩ => by
    unfold dotVec; rw [hfin10]
    change xor (false && _) (xor (false && _) (xor (false && _) (xor (true && cw)
      (xor (false && _) (xor (false && _) (xor (false && _) (xor (false && _)
        (xor (false && _) (xor (false && _) false))))))))) = cw
    simp
  let e : Vec 7 × Bool × Bool → Vec 9 := fun q => dropCoord 10 (ctz11 8) (emb q)
  have hcomp : ∀ q, restrictVecEmb 10 8 cw (e q) = emb q := fun q =>
    restrictVecEmb_dropCoord 10 8 (by omega) (by omega) (by decide) cw (emb q) (hdot q)
  let Cbx : Family (Vec 7 × Bool × Bool) :=
    addWire (addWire (image (fun q : Vec 7 × Bool × Bool => q.1) (rawInputs 7)) (fun q => q.2.1)) (fun q => q.2.2)
  have hraw : ∀ i : Fin 7, Restriction.Aff Cbx (fun q => q.1 i) := fun i =>
    .base _ (Or.inl (Or.inl ⟨fun z => z i, ⟨i, rfl⟩, rfl⟩))
  have hb : Restriction.Aff Cbx (fun q => q.2.1) := .base _ (Or.inl (Or.inr rfl))
  have hx1 : Restriction.Aff Cbx (fun q => q.2.2) := .base _ (Or.inr rfl)
  have hp1 : Restriction.Program r Cbx (image emb (outFam o05F [1, 2, 4, 8])) := by
    have hp := programPull prog e (C := Cbx) (by
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      match j with
      | 0 => exact hraw 0
      | 1 => exact hb
      | 2 => exact hraw 1
      | 3 => exact hraw 2
      | 4 => exact .add hb (hraw 3)
      | 5 => exact hraw 4
      | 6 => exact hx1
      | 7 => exact hraw 5
      | 8 => exact hraw 6
      | _ + 9 => omega)
    apply decode hp
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact .base _ ⟨comb4 (fun o => Restriction.pull (restrictVecEmb 10 8 cw) (o05F o)) m,
      ⟨m, hm, rfl⟩, funext fun q => by simp [Restriction.pull, comb4, hcomp q]⟩
  have hp2 : Restriction.Program r Cbx
      (fun h => h = (fun q => xor (s7F 0 q.1) (q.2.1 && q.2.2)) ∨ h = (fun q => s7F 1 q.1) ∨ h = (fun q => s7F 2 q.1) ∨ h = (fun q => s7F 3 q.1)) := by
    apply decodeWithInputs hp1
    rintro _ (rfl | rfl | rfl | rfl)
    · refine .base _ (Or.inr ⟨comb4 o05F 1, ⟨1, .head _, rfl⟩, funext fun ⟨z, b, x1⟩ => ?_⟩)
      rw [Restriction.pull, comb4_1]; rfl
    · have heq : (fun q : Vec 7 × Bool × Bool => s7F 1 q.1) =
          plus (fun q => if cw then q.2.2 else false) (Restriction.pull emb (comb4 o05F 2)) := by
        funext ⟨z, b, x1⟩; rw [plus, Restriction.pull, comb4_2]
        change (z 1 && z 4) = xor (if cw then x1 else false) (xor (z 1 && z 4) (cw && x1))
        cases z 1 <;> cases z 4 <;> cases x1 <;> cases cw <;> rfl
      rw [heq]; refine .add ?_ (.base _ (Or.inr ⟨comb4 o05F 2, ⟨2, .tail _ (.head _), rfl⟩, rfl⟩))
      cases cw
      · exact .konst false
      · exact affPull' (B := Cbx) hx1 id (fun f hf => .base f (Or.inl hf))
    · refine .base _ (Or.inr ⟨comb4 o05F 4, ⟨4, .tail _ (.tail _ (.head _)), rfl⟩, funext fun ⟨z, b, x1⟩ => ?_⟩)
      rw [Restriction.pull, comb4_4]
      change xor (xor (z 0) (z 2) && z 5) (z 3 && z 6) = xor (xor (z 0) (z 2) && z 5) (xor b (xor b (z 3)) && z 6)
      cases b <;> cases z 3 <;> rfl
    · have heq : (fun q : Vec 7 × Bool × Bool => s7F 3 q.1) =
          plus (fun q => if cw then q.1 6 else false) (Restriction.pull emb (comb4 o05F 8)) := by
        funext ⟨z, b, x1⟩; rw [plus, Restriction.pull, comb4_8]
        change xor (z 1 && z 5) (z 2 && z 6) = xor (if cw then z 6 else false) (xor (z 1 && z 5) (xor cw (z 2) && z 6))
        cases z 1 <;> cases z 2 <;> cases z 5 <;> cases z 6 <;> cases cw <;> rfl
      rw [heq]; refine .add ?_ (.base _ (Or.inr ⟨comb4 o05F 8, ⟨8, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩, rfl⟩))
      cases cw
      · exact .konst false
      · exact affPull' (B := Cbx) (hraw 6) id (fun f hf => .base f (Or.inl hf))
  obtain ⟨r', hr', pr'⟩ := fresh_bx1_peel r (rawInputs 7) (fun _ _ _ _ _ => trivial) hp2
  have pS7 : Restriction.Program r' (rawInputs 7) (outFam s7F [1, 2, 4, 8]) := by
    apply decode pr'
    rintro _ ⟨m, hm, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact .base _ (Or.inl (funext fun z => by simp [comb4, b0, b1, b2, b3]))
    · exact .base _ (Or.inr (Or.inl (funext fun z => by simp [comb4, b0, b1, b2, b3])))
    · exact .base _ (Or.inr (Or.inr (Or.inl (funext fun z => by simp [comb4, b0, b1, b2, b3]))))
    · exact .base _ (Or.inr (Or.inr (Or.inr (funext fun z => by simp [comb4, b0, b1, b2, b3]))))
  have hlb := s7_lower s7F s7F_hasPolar4 pS7
  omega

/-- **Level-1 `w = 65` (`a ⊕ x0 = cw`) Lower Bound (`7 ≤ r`):** peel private `b` + `s8_lower`. -/
private theorem o05_0x41_lower (cw : Bool) {r : Nat}
    (prog : Restriction.Program r (rawInputs 9)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 65 cw) (o05F o)) [1, 2, 4, 8])) : 7 ≤ r := by
  -- s8F vars: (0:x0, 1:x1, 2:c, 3:d, 4:a', 5:b', 6:y0, 7:y1), priv = (b, ())
  let emb : Vec 8 × Bits 1 → Vec 10 := fun ⟨z, (b, _)⟩ i =>
    match i.val with
    | 0 => xor (z 0) cw | 1 => b | 2 => z 2 | 3 => z 3
    | 4 => xor (xor (z 0) cw) (z 4) | 5 => xor b (z 5)
    | 6 => z 0 | 7 => z 1 | 8 => z 6 | _ => z 7
  have hfin10 : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  have hdot : ∀ q, dotVec 10 65 (emb q) = cw := fun ⟨z, (b, _)⟩ => by
    unfold dotVec; rw [hfin10]
    change xor (true && xor (z 0) cw) (xor (false && _) (xor (false && _) (xor (false && _)
      (xor (false && _) (xor (false && _) (xor (true && z 0) (xor (false && _)
        (xor (false && _) (xor (false && _) false))))))))) = cw
    cases z 0 <;> cases cw <;> rfl
  let e : Vec 8 × Bits 1 → Vec 9 := fun q => dropCoord 10 (ctz11 65) (emb q)
  have hcomp : ∀ q, restrictVecEmb 10 65 cw (e q) = emb q := fun q =>
    restrictVecEmb_dropCoord 10 65 (by omega) (by omega) (by decide) cw (emb q) (hdot q)
  have hp1 : Restriction.Program r (Mixed 1 (rawInputs 8)) (image emb (outFam o05F [1, 2, 4, 8])) := by
    have hp := programPull prog e (C := Mixed 1 (rawInputs 8)) (by
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      match j with
      | 0 => exact .base _ ⟨fun _ => false, (true, ()), .const false, funext fun ⟨_, (b, ())⟩ => by simp [Restriction.pull, e, dropCoord, emb, ctz11, b0, mix, dot]⟩
      | 1 => exact .base _ ⟨fun z => z 2, (false, ()), .signal ⟨2, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, e, dropCoord, emb, ctz11, b0, mix, dot]⟩
      | 2 => exact .base _ ⟨fun z => z 3, (false, ()), .signal ⟨3, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, e, dropCoord, emb, ctz11, b0, mix, dot]⟩
      | 3 => exact .base _ ⟨fun z => xor (xor (z 0) cw) (z 4), (false, ()),
               .add (.add (.signal ⟨0, rfl⟩) (.const cw)) (.signal ⟨4, rfl⟩),
               funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, e, dropCoord, emb, ctz11, b0, mix, dot]; rfl⟩
      | 4 => exact .base _ ⟨fun z => z 5, (true, ()), .signal ⟨5, rfl⟩,
               funext fun ⟨z, (b, ())⟩ => by change xor b (z 5) = xor (z 5) (xor (true && b) false); cases b <;> cases z 5 <;> rfl⟩
      | 5 => exact .base _ ⟨fun z => z 0, (false, ()), .signal ⟨0, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, e, dropCoord, emb, ctz11, b0, mix, dot]; rfl⟩
      | 6 => exact .base _ ⟨fun z => z 1, (false, ()), .signal ⟨1, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, e, dropCoord, emb, ctz11, b0, mix, dot]; rfl⟩
      | 7 => exact .base _ ⟨fun z => z 6, (false, ()), .signal ⟨6, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, e, dropCoord, emb, ctz11, b0, mix, dot]; rfl⟩
      | 8 => exact .base _ ⟨fun z => z 7, (false, ()), .signal ⟨7, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, e, dropCoord, emb, ctz11, b0, mix, dot]⟩
      | _ + 9 => omega)
    apply decode hp
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact .base _ ⟨comb4 (fun o => Restriction.pull (restrictVecEmb 10 65 cw) (o05F o)) m,
      ⟨m, hm, rfl⟩, funext fun q => by simp [Restriction.pull, comb4, hcomp q]⟩
  let outs : List (Vec 8 × Bits 1 → Bool) :=
    [(fun q => target 1 (fun z => xor (z 0) cw && z 0) (fun z => (z 1, ())) q.1 q.2),
     (fun q => s8F 0 q.1), (fun q => s8F 1 q.1), (fun q => s8F 2 q.1)]
  have hp2 : Restriction.Program r (Mixed 1 (rawInputs 8)) (fun f => f ∈ outs) := by
    apply decodeWithInputs hp1
    intro f hf; simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine .base _ (Or.inr ⟨comb4 o05F 1, ⟨1, .head _, rfl⟩, funext fun ⟨z, (b, ())⟩ => ?_⟩)
      rw [Restriction.pull, comb4_1]
      change xor (xor (z 0) cw && z 0) (xor (z 1 && b) false) = xor (xor (z 0) cw && z 0) (b && z 1)
      cases z 1 <;> cases b <;> rfl
    · refine .base _ (Or.inr ⟨comb4 o05F 2, ⟨2, .tail _ (.head _), rfl⟩, funext fun ⟨z, (_, ())⟩ => ?_⟩)
      rw [Restriction.pull, comb4_2]; rfl
    · refine .base _ (Or.inr ⟨comb4 o05F 4, ⟨4, .tail _ (.tail _ (.head _)), rfl⟩, funext fun ⟨z, (b, ())⟩ => ?_⟩)
      rw [Restriction.pull, comb4_4]
      change xor (z 4 && z 6) (z 5 && z 7) = xor (xor (xor (z 0) cw) (xor (xor (z 0) cw) (z 4)) && z 6) (xor b (xor b (z 5)) && z 7)
      cases z 0 <;> cases z 4 <;> cases z 5 <;> cases b <;> cases cw <;> rfl
    · have heq : (fun q : Vec 8 × Bits 1 => s8F 2 q.1) =
          plus (fun q => if cw then q.1 7 else false) (Restriction.pull emb (comb4 o05F 8)) := by
        funext ⟨z, (_, ())⟩
        rw [plus, Restriction.pull, comb4_8]
        change xor (z 2 && z 6) (xor (xor (z 3) (z 4)) (z 0) && z 7) =
          xor (if cw then z 7 else false) (xor (z 2 && z 6) (xor (z 3) (xor (xor (z 0) cw) (z 4)) && z 7))
        cases z 0 <;> cases z 2 <;> cases z 3 <;> cases z 4 <;> cases z 6 <;> cases z 7 <;> cases cw <;> rfl
      rw [heq]; refine .add ?_ (.base _ (Or.inr ⟨comb4 o05F 8, ⟨8, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩, rfl⟩))
      cases cw
      · exact .konst false
      · exact .base _ (Or.inl ⟨fun z => z 7, (false, ()), .signal ⟨7, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [mix, dot]⟩)
  have hsurj : ∀ t : Bits 1, ∃ z : Vec 8, (z 1, ()) = t := fun ⟨t0, ()⟩ => ⟨fun i => if i.val == 1 then t0 else false, rfl⟩
  obtain ⟨r', _, hrr, pr'⟩ := eliminate_section r 1 (rawInputs 8) (fun z => xor (z 0) cw && z 0)
    (fun z => (z 1, ())) hsurj outs (.head _) (program_to_pv hp2)
  have pS8 : Restriction.Program r' (rawInputs 8) (outFam s8F [1, 2, 4]) := by
    apply decode (pv_to_program pr')
    rintro _ ⟨m, hm, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have e : comb4 s8F 1 = s8F 0 := funext fun z => by simp [comb4, b0, b1, b2, b3]
      rw [e]; exact .base _ (List.mem_map.mpr ⟨fun q => s8F 0 q.1, .tail _ (.head _), rfl⟩)
    · have e : comb4 s8F 2 = s8F 1 := funext fun z => by simp [comb4, b0, b1, b2, b3]
      rw [e]; exact .base _ (List.mem_map.mpr ⟨fun q => s8F 1 q.1, .tail _ (.tail _ (.head _)), rfl⟩)
    · have e : comb4 s8F 4 = s8F 2 := funext fun z => by simp [comb4, b0, b1, b2, b3]
      rw [e]; exact .base _ (List.mem_map.mpr ⟨fun q => s8F 2 q.1, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩)
  have hlb := s8_lower s8F s8F_hasPolar4 rfl pS8
  omega

/-- Helper: `O05|_{2}|_{137}` (i.e. `b = c1`, `a ⊕ α ⊕ y0 = c2`) requires `≥ 6` gates (peel `β` + `b0_lower`). -/
private theorem o05_2_137_lower (c1 c2 : Bool) {r : Nat}
    (prog : Restriction.Program r (rawInputs 8)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 2 c1 ∘ restrictVecEmb 9 137 c2) (o05F o)) [1, 2, 4, 8])) :
    6 ≤ r := by
  -- b0Pol vars: (0:a, 1:c, 2:d, 3:x0, 4:x1, 5:y0, 6:y1), priv = (β, ())
  -- With b = c1, α = a ⊕ y0 ⊕ c2:
  --   o0 = a x0 ⊕ c1 x1, o1 = c x0 ⊕ d x1,
  --   o2 = (y0 ⊕ c2) y0 ⊕ (c1 ⊕ β) y1,
  --   o3 = c y0 ⊕ (d ⊕ a ⊕ y0 ⊕ c2) y1
  let emb : Vec 7 × Bits 1 → Vec 10 := fun ⟨z, (β, _)⟩ i =>
    match i.val with
    | 0 => z 0 | 1 => c1 | 2 => z 1 | 3 => z 2
    | 4 => xor (xor (z 0) (z 5)) c2 | 5 => β
    | 6 => z 3 | 7 => z 4 | 8 => z 5 | _ => z 6
  have hfin10 : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  have hdot2 : ∀ q, dotVec 10 2 (emb q) = c1 := fun ⟨z, (β, _)⟩ => by
    unfold dotVec; rw [hfin10]
    change xor (false && _) (xor (true && c1) (xor (false && _) (xor (false && _)
      (xor (false && _) (xor (false && _) (xor (false && _) (xor (false && _)
        (xor (false && _) (xor (false && _) false))))))))) = c1
    simp
  have hdot273 : ∀ q, dotVec 10 273 (emb q) = c2 := fun ⟨z, (β, _)⟩ => by
    unfold dotVec; rw [hfin10]
    change xor (true && z 0) (xor (false && _) (xor (false && _) (xor (false && _)
      (xor (true && xor (xor (z 0) (z 5)) c2) (xor (false && _) (xor (false && _) (xor (false && _)
        (xor (true && z 5) (xor (false && _) false))))))))) = c2
    cases z 0 <;> cases z 5 <;> cases c2 <;> rfl
  let e9 : Vec 7 × Bits 1 → Vec 9 := fun q => dropCoord 10 (ctz11 2) (emb q)
  let e8 : Vec 7 × Bits 1 → Vec 8 := fun q => dropCoord 9 (ctz11 137) (e9 q)
  have hcomp1 : ∀ q, restrictVecEmb 10 2 c1 (e9 q) = emb q := fun q =>
    restrictVecEmb_dropCoord 10 2 (by omega) (by omega) (by decide) c1 (emb q) (hdot2 q)
  have hlift2 : liftForm 10 2 137 = 273 := rfl
  have hcomp2 : ∀ q, restrictVecEmb 9 137 c2 (e8 q) = e9 q := fun q => by
    apply restrictVecEmb_dropCoord 9 137 (by omega) (by omega) (by decide) c2 (e9 q)
    rw [← dotVec_liftForm_restrict 10 2 137 (by omega) (by omega) (by decide) c1 (e9 q),
        hlift2, hcomp1 q, hdot273 q]
  have hcomp : ∀ q, (restrictVecEmb 10 2 c1 ∘ restrictVecEmb 9 137 c2) (e8 q) = emb q := fun q => by
    simp only [Function.comp, hcomp2 q, hcomp1 q]
  have hp1 : Restriction.Program r (Mixed 1 (rawInputs 7)) (image emb (outFam o05F [1, 2, 4, 8])) := by
    have hp := programPull prog e8 (C := Mixed 1 (rawInputs 7)) (by
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      match j with
      | 0 => exact .base _ ⟨fun z => z 1, (false, ()), .signal ⟨1, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, e8, e9, dropCoord, emb, ctz11, b0, b1, mix, dot]⟩
      | 1 => exact .base _ ⟨fun z => z 2, (false, ()), .signal ⟨2, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, e8, e9, dropCoord, emb, ctz11, b0, b1, mix, dot]⟩
      | 2 => exact .base _ ⟨fun z => xor (xor (z 0) (z 5)) c2, (false, ()),
               .add (.add (.signal ⟨0, rfl⟩) (.signal ⟨5, rfl⟩)) (.const c2),
               funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, e8, e9, dropCoord, emb, ctz11, b0, b1, mix, dot]⟩
      | 3 => exact .base _ ⟨fun _ => false, (true, ()), .const false, funext fun ⟨_, (β, ())⟩ => by simp [Restriction.pull, e8, e9, dropCoord, emb, ctz11, b0, b1, mix, dot]; rfl⟩
      | 4 => exact .base _ ⟨fun z => z 3, (false, ()), .signal ⟨3, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, e8, e9, dropCoord, emb, ctz11, b0, b1, mix, dot]; rfl⟩
      | 5 => exact .base _ ⟨fun z => z 4, (false, ()), .signal ⟨4, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, e8, e9, dropCoord, emb, ctz11, b0, b1, mix, dot]; rfl⟩
      | 6 => exact .base _ ⟨fun z => z 5, (false, ()), .signal ⟨5, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, e8, e9, dropCoord, emb, ctz11, b0, b1, mix, dot]; rfl⟩
      | 7 => exact .base _ ⟨fun z => z 6, (false, ()), .signal ⟨6, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [Restriction.pull, e8, e9, dropCoord, emb, ctz11, b0, b1, mix, dot]⟩
      | _ + 8 => omega)
    apply decode hp
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact .base _ ⟨comb4 (fun o => Restriction.pull (restrictVecEmb 10 2 c1 ∘ restrictVecEmb 9 137 c2) (o05F o)) m,
      ⟨m, hm, rfl⟩, funext fun q => by simp only [Restriction.pull, Function.comp, comb4, hcomp2 q, hcomp1 q]⟩
  let b0F : Fin 4 → Signal (Vec 7)
    | ⟨0, _⟩ => fun z => z 0 && z 3
    | ⟨1, _⟩ => fun z => xor (z 1 && z 3) (z 2 && z 4)
    | ⟨2, _⟩ => fun z => xor (z 1 && z 5) (xor (xor (z 2) (z 0)) (z 5) && z 6)
    | ⟨3, _⟩ => fun _ => false
  have hb0_pol : HasPolar4 7 b0Pol b0F := by
    intro b x y
    rcases b with ⟨bv, hbv⟩
    have hfin7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
    have hd : ∀ (r : Nat) (z : Vec 7), dotVec 7 r z =
        xor (b0 r && z 0) (xor (b1 r && z 1) (xor (b2 r && z 2) (xor (b3 r && z 3)
          (xor (b4 r && z 4) (xor (b5 r && z 5) (b6 r && z 6)))))) := fun r z => by
      unfold dotVec; rw [hfin7]; simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]; rfl
    have h2 : ∀ a1 b1 a2 b2 c1 d1 c2 d2 : Bool,
        xor (xor (xor (xor a1 a2 && xor b1 b2) (xor c1 c2 && xor d1 d2)) (xor (a1 && b1) (c1 && d1)))
            (xor (a2 && b2) (c2 && d2)) =
        xor (xor (a1 && b2) (b1 && a2)) (xor (c1 && d2) (d1 && c2)) := by decide
    match bv with
    | 0 =>
      change xor (xor (b0F 0 (xorVec x y)) (b0F 0 x)) (xor (b0F 0 y) (b0F 0 (zeroVec 7))) = polEval 7 b0Pol 1 x y
      simp only [b0F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, b0Pol, b0, b1, b2, b3, b4, b5, b6,
        Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
        Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
      have h1p : ∀ a1 b1 a2 b2 : Bool,
          xor (xor (xor a1 a2 && xor b1 b2) (a1 && b1)) (a2 && b2) = xor (a1 && b2) (b1 && a2) := by decide
      exact h1p (x 0) (x 3) (y 0) (y 3)
    | 1 =>
      change xor (xor (b0F 1 (xorVec x y)) (b0F 1 x)) (xor (b0F 1 y) (b0F 1 (zeroVec 7))) = polEval 7 b0Pol 2 x y
      simp only [b0F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, b0Pol, b0, b1, b2, b3, b4, b5, b6,
        Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
        Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
      rw [h2 (x 1) (x 3) (y 1) (y 3) (x 2) (x 4) (y 2) (y 4)]
      have h4 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor (xor p r) q) s := by decide
      exact h4 _ _ _ _
    | 2 =>
      change xor (xor (b0F 2 (xorVec x y)) (b0F 2 x)) (xor (b0F 2 y) (b0F 2 (zeroVec 7))) = polEval 7 b0Pol 4 x y
      simp only [b0F, xorVec, zeroVec, Bool.false_and, Bool.xor_false, polEval, b0Pol, b0, b1, b2, b3, b4, b5, b6,
        Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
        Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
      have hx3 : xor (xor (xor (x 2) (y 2)) (xor (x 0) (y 0))) (xor (x 5) (y 5)) =
          xor (xor (xor (x 2) (x 0)) (x 5)) (xor (xor (y 2) (y 0)) (y 5)) := by
        have h : ∀ a1 a2 b1 b2 c1 c2 : Bool,
            xor (xor (xor a1 a2) (xor b1 b2)) (xor c1 c2) =
            xor (xor (xor a1 b1) c1) (xor (xor a2 b2) c2) := by decide
        exact h (x 2) (y 2) (x 0) (y 0) (x 5) (y 5)
      rw [hx3, h2 (x 1) (x 5) (y 1) (y 5) (xor (xor (x 2) (x 0)) (x 5)) (x 6) (xor (xor (y 2) (y 0)) (y 5)) (y 6)]
      have h1 : ∀ a b u : Bool, (xor a b && u) = xor (a && u) (b && u) := by decide
      have h1r : ∀ u a b : Bool, (u && xor a b) = xor (u && a) (u && b) := by decide
      have h3 : ∀ a b c : Bool, xor (xor a b) c = xor b (xor a c) := by decide
      have h6 : ∀ p1 p2 p3 p4 p5 p6 : Bool,
          xor (xor p2 p4) (xor (xor (xor p3 p1) p5) p6) =
          xor (xor (xor (xor p1 p2) p3) (xor p4 p5)) p6 := by decide
      rw [h1 (xor (x 2) (x 0)) (x 5) (y 6), h1 (x 2) (x 0) (y 6), h3 (y 2) (y 0) (y 5), h1r _ (y 1) (y 6)]
      exact h6 (x 0 && y 6) (x 1 && y 5) (x 2 && y 6) (x 5 && y 1) (x 5 && y 6) (x 6 && xor (y 0) (xor (y 2) (y 5)))
    | 3 =>
      change xor (xor (b0F 3 (xorVec x y)) (b0F 3 x)) (xor (b0F 3 y) (b0F 3 (zeroVec 7))) = polEval 7 b0Pol 8 x y
      simp only [b0F, Bool.false_and, Bool.xor_false, polEval, b0Pol, b0, b1, b2, b3, b4, b5, b6,
        Bool.true_and, Bool.false_xor, matEval, matEvalAux, hd, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte,
        Nat.reduceMod, Nat.reduceDiv, beq_self_eq_true, Nat.reduceBEq, Bool.and_false]
    | _ + 4 => omega
  let outs : List (Vec 7 × Bits 1 → Bool) :=
    [(fun q => target 1 (fun z => xor (xor (z 5) c2 && z 5) (c1 && z 6)) (fun z => (z 6, ())) q.1 q.2),
     (fun q => b0F 0 q.1), (fun q => b0F 1 q.1), (fun q => b0F 2 q.1)]
  have hp2 : Restriction.Program r (Mixed 1 (rawInputs 7)) (fun f => f ∈ outs) := by
    apply decodeWithInputs hp1
    intro f hf; simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine .base _ (Or.inr ⟨comb4 o05F 4, ⟨4, .tail _ (.tail _ (.head _)), rfl⟩, funext fun ⟨z, (β, ())⟩ => ?_⟩)
      rw [Restriction.pull, comb4_4]
      change xor (xor (xor (z 5) c2 && z 5) (c1 && z 6)) (xor (z 6 && β) false) =
        xor (xor (z 0) (xor (xor (z 0) (z 5)) c2) && z 5) (xor c1 β && z 6)
      cases z 0 <;> cases z 5 <;> cases z 6 <;> cases c1 <;> cases c2 <;> cases β <;> rfl
    · have heq : (fun q : Vec 7 × Bits 1 => b0F 0 q.1) =
          plus (fun q => if c1 then q.1 4 else false) (Restriction.pull emb (comb4 o05F 1)) := by
        funext ⟨z, (_, ())⟩; rw [plus, Restriction.pull, comb4_1]
        change (z 0 && z 3) = xor (if c1 then z 4 else false) (xor (z 0 && z 3) (c1 && z 4))
        cases z 0 <;> cases z 3 <;> cases z 4 <;> cases c1 <;> rfl
      rw [heq]; refine .add ?_ (.base _ (Or.inr ⟨comb4 o05F 1, ⟨1, .head _, rfl⟩, rfl⟩))
      cases c1
      · exact .konst false
      · exact .base _ (Or.inl ⟨fun z => z 4, (false, ()), .signal ⟨4, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [mix, dot]⟩)
    · refine .base _ (Or.inr ⟨comb4 o05F 2, ⟨2, .tail _ (.head _), rfl⟩, funext fun ⟨z, (_, ())⟩ => ?_⟩)
      rw [Restriction.pull, comb4_2]; rfl
    · have heq : (fun q : Vec 7 × Bits 1 => b0F 2 q.1) =
          plus (fun q => if c2 then q.1 6 else false) (Restriction.pull emb (comb4 o05F 8)) := by
        funext ⟨z, (_, ())⟩; rw [plus, Restriction.pull, comb4_8]
        change xor (z 1 && z 5) (xor (xor (z 2) (z 0)) (z 5) && z 6) =
          xor (if c2 then z 6 else false) (xor (z 1 && z 5) (xor (z 2) (xor (xor (z 0) (z 5)) c2) && z 6))
        cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 5 <;> cases z 6 <;> cases c2 <;> rfl
      rw [heq]; refine .add ?_ (.base _ (Or.inr ⟨comb4 o05F 8, ⟨8, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩, rfl⟩))
      cases c2
      · exact .konst false
      · exact .base _ (Or.inl ⟨fun z => z 6, (false, ()), .signal ⟨6, rfl⟩, funext fun ⟨z, (_, ())⟩ => by simp [mix, dot]⟩)
  have hsurj : ∀ t : Bits 1, ∃ z : Vec 7, (z 6, ()) = t := fun ⟨t0, ()⟩ => ⟨fun i => if i.val == 6 then t0 else false, rfl⟩
  obtain ⟨r', _, hrr, pr'⟩ := eliminate_section r 1 (rawInputs 7) _ (fun z => (z 6, ())) hsurj outs (.head _) (program_to_pv hp2)
  have pB0 : Restriction.Program r' (rawInputs 7) (outFam b0F [1, 2, 4]) := by
    apply decode (pv_to_program pr')
    rintro _ ⟨m, hm, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have e : comb4 b0F 1 = b0F 0 := funext fun z => by simp [comb4, b0, b1, b2, b3]
      rw [e]; exact .base _ (List.mem_map.mpr ⟨fun q => b0F 0 q.1, .tail _ (.head _), rfl⟩)
    · have e : comb4 b0F 2 = b0F 1 := funext fun z => by simp [comb4, b0, b1, b2, b3]
      rw [e]; exact .base _ (List.mem_map.mpr ⟨fun q => b0F 1 q.1, .tail _ (.tail _ (.head _)), rfl⟩)
    · have e : comb4 b0F 4 = b0F 2 := funext fun z => by simp [comb4, b0, b1, b2, b3]
      rw [e]; exact .base _ (List.mem_map.mpr ⟨fun q => b0F 2 q.1, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩)
  have hlb := b0_lower b0F hb0_pol rfl pB0
  omega

/-- Helper: `O05|_{6}|_{137}` requires `≥ 6` gates (directly via `aux06_lower`). -/
private theorem o05_6_137_lower (c1 c2 : Bool) {r : Nat}
    (prog : Restriction.Program r (rawInputs 8)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 6 c1 ∘ restrictVecEmb 9 137 c2) (o05F o)) [1, 2, 4, 8])) :
    6 ≤ r := by
  have hres1 : checkRestrictPol 10 o05Pol c1Entry_2.q1 6 = true := by decide
  have hres2 : checkRestrictPol 9 c1Entry_2.q1 aux06Pol 137 = true := by decide
  obtain ⟨hpol1, hwf1⟩ := checkRestrictPol_sound 10 (by omega) o05Pol c1Entry_2.q1 6 (by omega) (by decide) o05Pol_wf hres1 o05F o05F_hasPolar4 c1
  obtain ⟨hpol2, _⟩ := checkRestrictPol_sound 9 (by omega) c1Entry_2.q1 aux06Pol 137 (by omega) (by decide) hwf1 hres2 _ hpol1 c2
  exact aux06_lower _ hpol2 prog

/-! ### 7. Claim 1 Lower Bound (All 42 Killed Orbits: `7 ≤ r`) -/

/-- **Claim 1 Lower Bound:** For every `0 < w < 1024` outside the 9 surviving forms
    `{4, 9, 13, 64, 128, 192, 256, 512, 768}`, restricting `O05` by `w` requires at least `7` gates. -/
theorem o05_claim1_lower (w : Nat) (hw0 : 0 < w) (hw : w < 1024)
    (hns : w ∉ ([4, 9, 13, 64, 128, 192, 256, 512, 768] : List Nat)) (cw : Bool) {r : Nat}
    (prog : Restriction.Program r (rawInputs 9)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 w cw) (o05F o)) [1, 2, 4, 8])) : 7 ≤ r := by
  have horb := allOrb1_ok w hw0 hw
  unfold checkOrb1Entry at horb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at horb
  rcases horb with ⟨⟨hrid, hsid⟩, hact⟩
  let rid := treeLookup orb1Tree 10 w / 2048
  let sid := treeLookup orb1Tree 10 w % 2048
  let rep := reps1.getD rid 0
  have hrep_covers : rep = 8 ∨ rep = 65 ∨ ∃ e ∈ claim1List, e.rid = rid := by
    let chkW : Nat → Bool := fun w0 =>
      if [4, 9, 13, 64, 128, 192, 256, 512, 768].contains w0 then true
      else
        let rid0 := treeLookup orb1Tree 10 w0 / 2048
        let rep0 := reps1.getD rid0 0
        (rep0 == 8) || (rep0 == 65) || claim1List.any (fun e => e.rid == rid0)
    have hall : checkRangeBin chkW 10 1 1024 = true := by decide
    have hw_ok := checkRangeBin_sound chkW 10 1 1024 w (by decide) hall hw0 hw
    have hnc : [4, 9, 13, 64, 128, 192, 256, 512, 768].contains w = false := by
      cases hc : [4, 9, 13, 64, 128, 192, 256, 512, 768].contains w with
      | false => rfl
      | true => exact absurd (List.elem_iff.mp hc) hns
    dsimp only [chkW] at hw_ok
    rw [hnc] at hw_ok
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hw_ok
    rcases hw_ok with (h | h) | ⟨e, hmem, heq⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨e, hmem, heq⟩)
  have hrep_bd : ∀ i : Fin 46, 0 < reps1.getD i.val 0 ∧ reps1.getD i.val 0 < 1024 := by decide
  have ⟨hrep0, hrep_lt⟩ := hrep_bd ⟨rid, hrid⟩
  have pRep : Restriction.Program r (rawInputs 9)
      (outFam (fun o => Restriction.pull (restrictVecEmb 10 rep cw) (o05F o)) [1, 2, 4, 8]) :=
    transport_d1_raw sid hsid w rep cw hw0 hw hrep0 hrep_lt hact prog
  rcases hrep_covers with h8 | h65 | ⟨e, hmem, herid⟩
  · have heq : rep = 8 := h8; rw [heq] at pRep; exact o05_0x8_lower cw pRep
  · have heq : rep = 65 := h65; rw [heq] at pRep; exact o05_0x41_lower cw pRep
  · have hchk := List.all_eq_true.mp allClaim1_ok e hmem
    unfold checkClaim1Entry at hchk
    obtain ⟨hpre, hbody⟩ := Bool.and_eq_true_iff.mp hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre
    rcases hpre with ⟨⟨⟨⟨_, herep⟩, he0⟩, helt⟩, hres⟩
    have hrep_eq : rep = e.rep := by dsimp only [rep]; rw [← herid, ← herep]
    rw [hrep_eq] at pRep
    obtain ⟨hpol1, hwf1⟩ := checkRestrictPol_sound 10 (by omega) o05Pol e.q1 e.rep he0 helt o05Pol_wf hres o05F o05F_hasPolar4 cw
    let F1 : Fin 4 → Signal (Vec 9) := fun o => Restriction.pull (restrictVecEmb 10 e.rep cw) (o05F o)
    cases hd0 : e.isD0 with
    | true =>
      rw [hd0] at hbody; rw [ite_eq_left rfl] at hbody
      obtain ⟨hbnd, hcert⟩ := Bool.and_eq_true_iff.mp hbody
      have hlb := checkCert4O_sound 9 (by omega) e.q1 [] (fun _ h => by cases h) F1 hpol1 hwf1 4 [1, 2, 4, 8]
        e.cert hcert (program_raw_to_oracle0 pRep)
      rw [beq_iff_eq.mp hbnd] at hlb; exact hlb
    | false =>
      rw [hd0] at hbody; rw [ite_eq_right (by decide)] at hbody
      obtain ⟨h12, hpAll⟩ := Bool.and_eq_true_iff.mp hbody
      obtain ⟨hR1, hPl1⟩ := Bool.and_eq_true_iff.mp h12
      have hpAll' := List.all_eq_true.mp hpAll
      have hKilledW : ∀ (w2 : Nat) (cw2 : Bool) {r' : Nat}, 0 < w2 → w2 < 512 →
          treeLookup e.route1 9 w2 ≠ 0 →
          Restriction.Program r' (rawInputs 8) (image (restrictVecEmb 9 w2 cw2) (outFam F1 [1, 2, 4, 8])) →
          6 ≤ r' := by
        intro w2 cw2 r' hw20 hw2 hnz prW2
        have hrw := checkRangeBin_sound (checkRoute1Norm e.rep e.route1) 9 1 512 w2 (by decide) hR1 hw20 hw2
        unfold checkRoute1Norm at hrw
        rw [ite_eq_right (by rw [beq_false_of_ne hnz]; decide)] at hrw
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hrw
        rcases hrw with ⟨⟨⟨⟨hid2, hsid2⟩, hm1⟩, hm2⟩, hne⟩
        let id2 := treeLookup e.route1 9 w2 / 2048 - 1
        let sid2 := treeLookup e.route1 9 w2 % 2048
        have hd2chk := allD2_ok id2 hid2
        unfold O05ColCheck.checkD2Entry at hd2chk
        obtain ⟨hd2pre, _⟩ := Bool.and_eq_true_iff.mp hd2chk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd2pre
        rcases hd2pre with ⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha⟩, hb0⟩, hb⟩, hb9eq⟩, hb90⟩, hb9⟩, _⟩, _⟩
        have prW2' : Restriction.Program r' (rawInputs 8)
            (outFam (fun o => Restriction.pull (restrictVecEmb 10 e.rep cw ∘ restrictVecEmb 9 w2 cw2) (o05F o)) [1, 2, 4, 8]) := by
          apply decode prW2
          rintro _ ⟨m, hm, rfl⟩
          exact .base _ ⟨comb4 F1 m, ⟨m, hm, rfl⟩, funext fun z => by simp [F1, Restriction.pull, Function.comp, comb4]⟩
        obtain ⟨ca2, cb2, pr2⟩ := transport_d2 sid2 hsid2 e.rep w2 (getD2 id2).a (getD2 id2).b (getD2 id2).b9 cw cw2
          he0 helt hw20 hw2 ha0 ha hb0 hb hb9eq hb90 hb9 hm1 hm2 hne prW2'
        exact o05_d2_lower id2 hid2 ca2 cb2 pr2
      have hCase : ∀ (u v : Nat) (cu cv : Bool) {r' : Nat},
          0 < u → u < v → v < xor11 u v → xor11 u v < 512 →
          Restriction.Program r' (oracleInputs 9 [u, v]) (outFam F1 [1, 2, 4, 8]) →
          Restriction.Program r' (rawInputs 8) (image (restrictVecEmb 9 u cu) (outFam F1 [1, 2, 4, 8])) →
          Restriction.Program r' (rawInputs 8) (image (restrictVecEmb 9 v cv) (outFam F1 [1, 2, 4, 8])) →
          Restriction.Program r' (rawInputs 8) (image (restrictVecEmb 9 (xor11 u v) (xor cu (xor cv true))) (outFam F1 [1, 2, 4, 8])) →
          6 ≤ r' := by
        intro u v cu cv r' hu0 huv hvuv hltuv pOr pU pV pUV
        by_cases hku : treeLookup e.route1 9 u ≠ 0
        · exact hKilledW u cu hu0 (by omega) hku pU
        · by_cases hkv : treeLookup e.route1 9 v ≠ 0
          · exact hKilledW v cv (by omega) (by omega) hkv pV
          · by_cases hkuv : treeLookup e.route1 9 (xor11 u v) ≠ 0
            · exact hKilledW (xor11 u v) (xor cu (xor cv true)) (by omega) hltuv hkuv pUV
            · have hzu : treeLookup e.route1 9 u = 0 := Classical.not_not.mp hku
              have hzv : treeLookup e.route1 9 v = 0 := Classical.not_not.mp hkv
              have hzuv : treeLookup e.route1 9 (xor11 u v) = 0 := Classical.not_not.mp hkuv
              have hrow := checkRangeBin_sound (checkRoute1PlaneRow e.route1 e.planes) 9 1 512 u (by decide) hPl1 hu0 (by omega)
              simp only [checkRoute1PlaneRow, hzu, beq_self_eq_true, ↓reduceIte] at hrow
              have hcell := checkRangeBin_sound _ 9 (u + 1) 512 v (by change 512 - (u + 1) ≤ 512; omega) hrow (by omega) (by omega)
              simp only [show decide (v < xor11 u v) = true from decide_eq_true hvuv,
                hzv, hzuv, beq_self_eq_true, Bool.and_self, ↓reduceIte, hasPlane1, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcell
              obtain ⟨pl, hmem_pl, rfl, rfl⟩ := hcell
              have hpl := hpAll' pl hmem_pl
              obtain ⟨hpl_pre, hpl_body⟩ := Bool.and_eq_true_iff.mp hpl
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hpl_pre
              rcases hpl_pre with ⟨⟨⟨⟨_, hu_lt⟩, _⟩, hv_lt⟩, _⟩
              by_cases hk0 : pl.kind = 0
              · rw [ite_eq_left (beq_iff_eq.mpr hk0)] at hpl_body
                obtain ⟨hbnd, hcert⟩ := Bool.and_eq_true_iff.mp hpl_body
                have hlb := checkCert4O_sound 9 (by omega) e.q1 [pl.u, pl.v]
                  (fun wf hwf' => by simp at hwf'; rcases hwf' with rfl | rfl <;> assumption)
                  F1 hpol1 hwf1 4 [1, 2, 4, 8] pl.cert hcert pOr
                rw [beq_iff_eq.mp hbnd] at hlb; exact hlb
              · rw [ite_eq_right (by rw [beq_false_of_ne hk0]; decide)] at hpl_body
                by_cases hk1 : pl.kind = 1
                · rw [ite_eq_left (beq_iff_eq.mpr hk1)] at hpl_body
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpl_body
                  rcases hpl_body with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hprW0, hprW⟩, hin⟩, _⟩, _⟩, hcm0⟩, hcm⟩, hprC⟩, hresPR⟩, hbnd⟩, hcert⟩
                  have hlb := checkPeelRestrict_elim (by omega) e.q1 pl.prQ F1 hpol1 hwf1
                    (Or.inr rfl) (fun h => by cases h) pl.u pl.v pl.prD pl.prW pl.prCm pl.cert
                    hu_lt hv_lt hprW0 hprW hin hcm0 hcm hprC hresPR hbnd hcert pOr
                  omega
                · rw [ite_eq_right (by rw [beq_false_of_ne hk1]; decide)] at hpl_body
                  by_cases hk2 : pl.kind = 2
                  · rw [ite_eq_left (beq_iff_eq.mpr hk2)] at hpl_body
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpl_body
                    rcases hpl_body with ⟨⟨hrep26, hu2⟩, hv137_393⟩
                    have hto8 : ∀ (w2 : Nat) (cw2 : Bool),
                        Restriction.Program r' (rawInputs 8) (image (restrictVecEmb 9 w2 cw2) (outFam F1 [1, 2, 4, 8])) →
                        Restriction.Program r' (rawInputs 8)
                          (outFam (fun o => Restriction.pull (restrictVecEmb 10 e.rep cw ∘ restrictVecEmb 9 w2 cw2) (o05F o)) [1, 2, 4, 8]) := by
                      intro w2 cw2 prW2
                      apply decode prW2
                      rintro _ ⟨m, hm, rfl⟩
                      exact .base _ ⟨comb4 F1 m, ⟨m, hm, rfl⟩, funext fun z => by simp [F1, Restriction.pull, Function.comp, comb4]⟩
                    rcases hv137_393 with hv137 | hv393
                    · -- v = 137: directly apply o05_2_137_lower or o05_6_137_lower on pV!
                      have pV8 := hto8 pl.v cv pV
                      rw [hv137] at pV8
                      rcases hrep26 with hr2 | hr6
                      · rw [hr2] at pV8; exact o05_2_137_lower cw cv pV8
                      · rw [hr6] at pV8; exact o05_6_137_lower cw cv pV8
                    · -- u = 2, v = 393, xor11 u v = 395 -> liftForm 10 rep 395 = 789 (0x315), getSym 11 maps (rep, 0x315) -> (rep, 0x111)!
                      have pUV8 := hto8 (xor11 pl.u pl.v) (xor cu (xor cv true)) pUV
                      have huv_eq : xor11 pl.u pl.v = 395 := by rw [hu2, hv393]; rfl
                      rw [huv_eq] at pUV8
                      rcases hrep26 with hr2 | hr6
                      · rw [hr2] at pUV8
                        obtain ⟨ca2, cb2, pr2⟩ := transport_d2 symSwap311 (by decide) 2 395 2 273 137 cw (xor cu (xor cv true))
                          (by omega) (by decide) (by omega) (by decide) (by omega) (by decide) (by omega) (by decide)
                          rfl (by omega) (by decide) (by decide) (by decide) (by decide) pUV8
                        exact o05_2_137_lower ca2 cb2 pr2
                      · rw [hr6] at pUV8
                        obtain ⟨ca2, cb2, pr2⟩ := transport_d2 symSwap311 (by decide) 6 395 6 273 137 cw (xor cu (xor cv true))
                          (by omega) (by decide) (by omega) (by decide) (by omega) (by decide) (by omega) (by decide)
                          rfl (by omega) (by decide) (by decide) (by decide) (by decide) pUV8
                        exact o05_6_137_lower ca2 cb2 pr2
                  · rw [ite_eq_right (by rw [beq_false_of_ne hk2]; decide)] at hpl_body; cases hpl_body
      have hpF1 : Restriction.Program r (rawInputs 9) (outFam F1 [1, 2, 4, 8]) := pRep
      clear prog pRep
      induction r with
      | zero =>
        have h0res : ∀ w2 cw2, Restriction.Program 0 (rawInputs 8) (image (restrictVecEmb 9 w2 cw2) (outFam F1 [1, 2, 4, 8])) :=
          fun w2 cw2 => programPull hpF1 (restrictVecEmb 9 w2 cw2) (by rintro _ ⟨i, rfl⟩; exact restrictVecEmb_aff 9 w2 cw2 i)
        have h0or : Restriction.Program 0 (oracleInputs 9 [1, 2]) (outFam F1 [1, 2, 4, 8]) :=
          program_image_id (programPull hpF1 id (fun f hf => .base f (Or.inl hf)))
        have := hCase 1 2 false false (by omega) (by omega) (by decide) (by decide) h0or (h0res 1 false) (h0res 2 false) (h0res 3 true)
        omega
      | succ r' ihr =>
        rcases peel_first_gate_norm 9 (by omega) hpF1 with hsmall |
          ⟨u, v, cu, cv, hu0, huv, hvuv, hltuv, _, pOr, pU, pV, pUV⟩
        · exact Nat.le_trans (ihr hsmall) (Nat.le_succ r')
        · have := hCase u v cu cv hu0 huv hvuv hltuv pOr pU pV pUV; omega

/-! ### 8. Main `O05` Lower Bound (`8 ≤ k`), Matching Upper Bound (`k = 8`), and 9-Space Transport -/

/-- **Main Lower Bound (`o05_col_lower`):** Every unrestricted Boolean circuit computing
    `o05F = (A x, A' y)` on `O05` (`Δ ∈ span(I, E12)`) uses at least `8` AND gates. -/
theorem o05_col_lower {k : Nat}
    (prog : Restriction.Program k (rawInputs 10) (outFam o05F [1, 2, 4, 8])) : 8 ≤ k := by
  by_cases hk : 8 ≤ k
  · exact hk
  · exfalso
    have p7 : Restriction.Program 7 (rawInputs 10) (outFam o05F [1, 2, 4, 8]) :=
      O05AuxLower.program_weaken (by omega) prog
    have hbase6 : ¬ Restriction.Program 6 (rawInputs 10) (outFam o05F [1, 2, 4, 8]) := fun p6 => by
      have hlb := checkCert4O_sound 10 (by omega) o05Pol [] (fun _ h => by cases h) o05F o05F_hasPolar4 o05Pol_wf
        4 [1, 2, 4, 8] O05ColCert.certO05Base o05Base_ok.2 (program_raw_to_oracle0 p6)
      rw [o05Base_ok.1] at hlb; omega
    rcases peel_first_gate_norm 10 (by omega) p7 with p6 |
      ⟨a, b, ca, cb, ha0, hab, hbab, hltab, pAW6, pOr6, pA6, pB6, pAB6⟩
    · exact hbase6 p6
    · have hp10 : pow2 10 = 1024 := rfl
      rw [hp10] at hltab
      have hsurv : ∀ w (cw : Bool), 0 < w → w < 1024 →
          Restriction.Program 6 (rawInputs 9) (image (restrictVecEmb 10 w cw) (outFam o05F [1, 2, 4, 8])) →
          w ∈ ([4, 9, 13, 64, 128, 192, 256, 512, 768] : List Nat) := fun w cw hw0 hw pr6 =>
        Classical.byContradiction fun hns => by
          have pr6' : Restriction.Program 6 (rawInputs 9)
              (outFam (fun o => Restriction.pull (restrictVecEmb 10 w cw) (o05F o)) [1, 2, 4, 8]) := by
            apply decode pr6
            rintro _ ⟨m, hm, rfl⟩
            exact .base _ ⟨comb4 o05F m, ⟨m, hm, rfl⟩, funext fun y => by simp [Restriction.pull, comb4]⟩
          have h7 := o05_claim1_lower w hw0 hw hns cw pr6'
          omega
      have ha_s := hsurv a ca ha0 (by omega) pA6
      have hb_s := hsurv b cb (by omega) (by omega) pB6
      have hab_s := hsurv (xor11 a b) (xor ca (xor cb true)) (xor11_pos_of_ne a b (by omega) (by omega) (by omega)) hltab pAB6
      -- The ONLY normalized triples (a < b < a⊕b) in {4, 9, 13, 64, 128, 192, 256, 512, 768} are:
      -- (4, 9), (64, 128), (256, 512)!
      have h3planes : (a = 4 ∧ b = 9) ∨ (a = 64 ∧ b = 128) ∨ (a = 256 ∧ b = 512) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_s hb_s hab_s
        rcases ha_s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases hb_s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        | (exfalso; omega)
        | (exfalso; simp only [xor11] at hbab hab_s; revert hbab hab_s; decide)
      rcases h3planes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- s-plane (4, 9): collapse_second_gate gives either 5-gate oracle on [4, 9] (o05SPlane_ok gives 6 ≤ 5)
        -- OR 5-gate hyperplane collapse (o05_claim3B_lower gives 6 ≤ 5)!
        rcases collapse_second_gate 10 (by omega) 4 9 ca cb pAW6 with pOr5 | ⟨w, cw, hw0, hw, p5⟩
        · have hlb := checkCert4O_sound 10 (by omega) o05Pol [4, 9]
            (fun wf hwf' => by simp at hwf'; rcases hwf' with rfl | rfl <;> decide)
            o05F o05F_hasPolar4 o05Pol_wf 4 [1, 2, 4, 8] certO05SPlane o05SPlane_ok.2 pOr5
          rw [o05SPlane_ok.1] at hlb; omega
        · have p5_F : Restriction.Program 5
              (addWire (rawInputs 9) (Restriction.pull (restrictVecEmb 10 w cw)
                (mul (fun x => xor ca (dotVec 10 4 x)) (fun x => xor cb (dotVec 10 9 x)))))
              (outFam (fun o => Restriction.pull (restrictVecEmb 10 w cw) (o05F o)) [1, 2, 4, 8]) := by
            apply decode p5
            rintro _ ⟨m, hm, rfl⟩
            exact .base _ ⟨comb4 o05F m, ⟨m, hm, rfl⟩, funext fun y => by simp [Restriction.pull, comb4]⟩
          have pOr5_w : Restriction.Program 5
              (oracleInputs 9 [restrictForm 10 w 4, restrictForm 10 w 9])
              (outFam (fun o => Restriction.pull (restrictVecEmb 10 w cw) (o05F o)) [1, 2, 4, 8]) := by
            apply program_image_id
            apply programPull p5_F id (C := oracleInputs 9 [restrictForm 10 w 4, restrictForm 10 w 9])
            rintro f (hf | rfl)
            · exact .base f (Or.inl hf)
            · refine .base _ (Or.inr fun y d hd => ?_)
              have hd1 := hd (restrictForm 10 w 4) (.head _)
              have hd2 := hd (restrictForm 10 w 9) (.tail _ (.head _))
              simp only [Restriction.pull, id_eq, mul,
                dotVec_pull_restrictVecEmb 10 w 4 (by omega) hw0 hw cw,
                dotVec_pull_restrictVecEmb 10 w 9 (by omega) hw0 hw cw,
                dotVec_xor_right, hd1, hd2, Bool.xor_false]
          have h6 := o05_claim3B_lower w hw0 hw cw pOr5_w
          omega
      · -- x-plane (64, 128): o05XPlane_ok gives 7 ≤ 6!
        have hlb := checkCert4O_sound 10 (by omega) o05Pol [64, 128]
          (fun wf hwf' => by simp at hwf'; rcases hwf' with rfl | rfl <;> decide)
          o05F o05F_hasPolar4 o05Pol_wf 4 [1, 2, 4, 8] certO05XPlane o05XPlane_ok.2 pOr6
        rw [o05XPlane_ok.1] at hlb; omega
      · -- y-plane (256, 512): transport to (64, 128) via getSym 3, then o05XPlane_ok gives 7 ≤ 6!
        have pOr6x := transport_oracle2 3 (by decide) 256 512 64 128 (by decide) (by decide) pOr6
        have hlb := checkCert4O_sound 10 (by omega) o05Pol [64, 128]
          (fun wf hwf' => by simp at hwf'; rcases hwf' with rfl | rfl <;> decide)
          o05F o05F_hasPolar4 o05Pol_wf 4 [1, 2, 4, 8] certO05XPlane o05XPlane_ok.2 pOr6x
        rw [o05XPlane_ok.1] at hlb; omega

/-- Matching `8`-gate upper bound for `(A x, A' y)` on `O05` (naive two `4`-gate products). -/
theorem o05_col_upper :
    Restriction.Program 8 (rawInputs 10) (outFam o05F [1, 2, 4, 8]) := by
  have r : ∀ i : Fin 10, Restriction.Aff (rawInputs 10) (fun z : Vec 10 => z i) :=
    fun i => .base _ ⟨i, rfl⟩
  let g1 : Signal (Vec 10) := mul (fun z => z 0) (fun z => z 6)
  let g2 : Signal (Vec 10) := mul (fun z => z 1) (fun z => z 7)
  let g3 : Signal (Vec 10) := mul (fun z => z 2) (fun z => z 6)
  let g4 : Signal (Vec 10) := mul (fun z => z 3) (fun z => z 7)
  let g5 : Signal (Vec 10) := mul (fun z => xor (z 0) (z 4)) (fun z => z 8)
  let g6 : Signal (Vec 10) := mul (fun z => xor (z 1) (z 5)) (fun z => z 9)
  let g7 : Signal (Vec 10) := mul (fun z => z 2) (fun z => z 8)
  let g8 : Signal (Vec 10) := mul (fun z => xor (z 3) (z 4)) (fun z => z 9)
  refine .gate (r 0) (r 6)
    (.gate (weaken (r 1)) (weaken (r 7))
      (.gate (weaken (weaken (r 2))) (weaken (weaken (r 6)))
        (.gate (weaken (weaken (weaken (r 3)))) (weaken (weaken (weaken (r 7))))
          (.gate (weaken (weaken (weaken (weaken (.add (r 0) (r 4))))))
                 (weaken (weaken (weaken (weaken (r 8)))))
            (.gate (weaken (weaken (weaken (weaken (weaken (.add (r 1) (r 5)))))))
                   (weaken (weaken (weaken (weaken (weaken (r 9))))))
              (.gate (weaken (weaken (weaken (weaken (weaken (weaken (r 2)))))))
                     (weaken (weaken (weaken (weaken (weaken (weaken (r 8)))))))
                (.gate (weaken (weaken (weaken (weaken (weaken (weaken (weaken (.add (r 3) (r 4)))))))))
                       (weaken (weaken (weaken (weaken (weaken (weaken (weaken (r 9))))))))
                  (.done ?_))))))))
  rintro f ⟨m, hm, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · have : comb4 o05F 1 = plus g1 g2 := funext (fun z => by simp [comb4, o05F, b0, b1, b2, b3, plus, mul, g1, g2])
    rw [this]; exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))))))
                          (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))))
  · have : comb4 o05F 2 = plus g3 g4 := funext (fun z => by simp [comb4, o05F, b0, b1, b2, b3, plus, mul, g3, g4])
    rw [this]; exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))))
                          (.base _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
  · have : comb4 o05F 4 = plus g5 g6 := funext (fun z => by simp [comb4, o05F, b0, b1, b2, b3, plus, mul, g5, g6])
    rw [this]; exact .add (.base _ (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
                          (.base _ (Or.inl (Or.inl (Or.inr rfl))))
  · have : comb4 o05F 8 = plus g7 g8 := funext (fun z => by simp [comb4, o05F, b0, b1, b2, b3, plus, mul, g7, g8])
    rw [this]; exact .add (.base _ (Or.inl (Or.inr rfl)))
                          (.base _ (Or.inr rfl))

/-- **Exact Unrestricted Multiplicative Complexity 8** for `O05` `(A x, A' y)`. -/
theorem o05_col_exact :
    (∀ {k : Nat}, Restriction.Program k (rawInputs 10) (outFam o05F [1, 2, 4, 8]) → 8 ≤ k) ∧
    Restriction.Program 8 (rawInputs 10) (outFam o05F [1, 2, 4, 8]) :=
  ⟨o05_col_lower, o05_col_upper⟩

/-- Canonical `O05` 2D difference plane `L_O05 = span(I, E12) = {Δ : c = 0 ∧ a = d}`. -/
def o05Plane (Δ : Matrix.M) : Prop :=
  Δ.c = false ∧ Δ.a = Δ.d

/-- **All-9-Spaces `O05` Transport Theorem:**
    Any linear difference space `L` containing a `GL₂ × GL₂`-conjugate of `o05Plane`
    (covering all 9 spaces of `O05` and every superspace) has exact unrestricted
    multiplicative complexity `≥ 8` for `(A x, A' y)`. -/
theorem all_9_O05_spaces_col_lower (L : Matrix.M → Prop)
    (hconj : ∃ P Q : Matrix.M, Matrix.det P = true ∧ Matrix.det Q = true ∧
      ∀ Δ, o05Plane Δ → L (Matrix.multiply (Matrix.multiply P Δ) Q))
    {k : Nat} (p : Restriction.Program k (vecSpaceInputs L) (vecSpaceOutputs L)) : 8 ≤ k := by
  obtain ⟨P, Q, hP, hQ, hsub⟩ := hconj
  have p0 := vec_space_conjugate_lower P Q hP hQ hsub p
  let emb : Vec 10 → VecSpaceDom o05Plane := fun z =>
    { A := ⟨z 0, z 1, z 2, z 3⟩,
      Δ := ⟨z 4, z 5, false, z 4⟩,
      inL := ⟨rfl, rfl⟩,
      x0 := z 6, x1 := z 7, y0 := z 8, y1 := z 9 }
  have hp := programPull p0 emb (C := rawInputs 10) (by
    rintro f (hA | hAp | rfl | rfl | rfl | rfl)
    · rcases hA with rfl | rfl | rfl | rfl
      · exact .base _ ⟨0, rfl⟩
      · exact .base _ ⟨1, rfl⟩
      · exact .base _ ⟨2, rfl⟩
      · exact .base _ ⟨3, rfl⟩
    · rcases hAp with rfl | rfl | rfl | rfl
      · exact .add (.base _ ⟨0, rfl⟩) (.base _ ⟨4, rfl⟩)
      · exact .add (.base _ ⟨1, rfl⟩) (.base _ ⟨5, rfl⟩)
      · have : Restriction.pull emb (fun s : VecSpaceDom o05Plane => (addM s.A s.Δ).c) = fun z => z 2 :=
          funext fun z => by simp [Restriction.pull, emb, addM]
        rw [this]; exact .base _ ⟨2, rfl⟩
      · exact .add (.base _ ⟨3, rfl⟩) (.base _ ⟨4, rfl⟩)
    · exact .base _ ⟨6, rfl⟩
    · exact .base _ ⟨7, rfl⟩
    · exact .base _ ⟨8, rfl⟩
    · exact .base _ ⟨9, rfl⟩)
  apply o05_col_lower
  apply decode hp
  rintro f ⟨m, hm, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · refine .base _ ⟨_, Or.inl rfl, funext (fun z => by simp [Restriction.pull, comb4, o05F, emb, b0, b1, b2, b3])⟩
  · refine .base _ ⟨_, Or.inr (Or.inl rfl), funext (fun z => by simp [Restriction.pull, comb4, o05F, emb, b0, b1, b2, b3])⟩
  · refine .base _ ⟨_, Or.inr (Or.inr (Or.inl rfl)), funext (fun z => by simp [Restriction.pull, comb4, o05F, emb, addM, b0, b1, b2, b3])⟩
  · refine .base _ ⟨_, Or.inr (Or.inr (Or.inr rfl)), funext (fun z => by simp [Restriction.pull, comb4, o05F, emb, addM, b0, b1, b2, b3])⟩

#print axioms o05_d3_lower
#print axioms o05_d2_lower
#print axioms o05_claim3B_lower
#print axioms o05_claim1_lower
#print axioms o05_col_lower
#print axioms o05_col_upper
#print axioms o05_col_exact
#print axioms all_9_O05_spaces_col_lower

end BeyondStrassen.O05ColLower
