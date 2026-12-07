import GuardedErasure
import HardPair

/-! Generic semantic rules for explicit Boolean lower-bound certificates.
    No quadratic restriction is placed on circuit intermediates. -/
namespace BeyondStrassen.ThreeByThreeLowerCore
open Restriction

abbrev Out {X : Type} (L : List (Signal X)) : Family X := fun f => f ∈ L

theorem aff_unbridge {X : Type} {B : Family X} {f : Signal X}
    (h : PrivateVariables.Aff B f) : Aff B f := by
  induction h with
  | const c => exact .konst c
  | signal hf => exact .base _ hf
  | add _ _ ih jh => exact .add ih jh

theorem program_unbridge {X : Type} {k : Nat} {B : Family X} {L : List (Signal X)}
    (p : PrivateVariables.Program k B L) : Program k B (Out L) := by
  induction p with
  | done h => exact .done (fun f hf => aff_unbridge (h f hf))
  | gate hf hg _ ih => exact .gate (aff_unbridge hf) (aff_unbridge hg) ih

/-- A witnessed public/private chart gives an unrestricted lower-bound step. -/
theorem eliminate {X : Type} {k n : Nat} {B T : Family X}
    (extra : Signal X) (G : List (Signal X))
    (sh : X × PrivateVariables.Bits n → X)
    (coeff : X → PrivateVariables.Bits n)
    (hinputs : ∀ f, B f → PrivateVariables.Aff (PrivateVariables.Mixed n B) (pull sh f))
    (hsurj : ∀ t, ∃ x, coeff x = t)
    (heq : ∀ x t, extra (sh (x,t)) =
      PrivateVariables.target n extra coeff x t)
    (hinv : ∀ f ∈ G, ∀ x t, f (sh (x,t)) = f x)
    (hextra : Aff T extra) (hG : ∀ f ∈ G, Aff T f)
    (p : Program k B T) :
    ∃ r, k = n + r ∧ Program r B (Out G) := by
  let all := extra :: G
  have p0 : Program k B (Out all) := by
    apply decode p
    intro f hf
    change f ∈ extra :: G at hf
    cases hf with
    | head => exact hextra
    | tail _ hg => exact hG f hg
  have p1 := programPull p0 sh (C := image sh B) (fun f hf => .base _ ⟨f,hf,rfl⟩)
  let outs := all.map (pull sh)
  have pp : PrivateVariables.Program k (PrivateVariables.Mixed n B) outs := by
    apply HardPair.program_bridge p1 (by rintro _ ⟨f,hf,rfl⟩; exact hinputs f hf) outs
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact ⟨g,hg,rfl⟩
  have hfun : pull sh extra = fun z : X × PrivateVariables.Bits n =>
      PrivateVariables.target n extra coeff z.1 z.2 := funext (fun z => heq z.1 z.2)
  have hmem : (fun z : X × PrivateVariables.Bits n =>
      PrivateVariables.target n extra coeff z.1 z.2) ∈ outs := by
    rw [← hfun]
    exact List.mem_map.mpr ⟨extra,List.mem_cons_self,rfl⟩
  obtain ⟨r,sec,hr,pr⟩ := PrivateVariables.eliminate_section k n B extra coeff hsurj outs hmem pp
  refine ⟨r,hr,?_⟩
  apply decode (program_unbridge pr)
  intro f hf
  apply Aff.base
  apply List.mem_map.mpr
  refine ⟨pull sh f,List.mem_map.mpr ⟨f,List.mem_cons_of_mem _ hf,rfl⟩,?_⟩
  funext x
  exact hinv f hf x (sec x)

/-- A linear input pullback and free output decoder transport any lower bound. -/
theorem transport {X : Type} {k : Nat} {B T G : Family X}
    (p : Program k B T) (sh : X → X)
    (hinputs : ∀ f, B f → Aff B (pull sh f))
    (houtputs : ∀ f, G f → Aff (image sh T) f) : Program k B G :=
  decode (programPull p sh hinputs) houtputs

-- Hyperplanes are lists of actual signals; no encoding is assumed here.
def hpAux {X : Type} (piv : Signal X) : List (Signal X) → Nat → List (Signal X)
  | [], _ => []
  | g::gs,m => (if m % 2 == 1 then plus g piv else g) :: hpAux piv gs (m/2)
def hp {X : Type} : List (Signal X) → Nat → List (Signal X)
  | [],_ => []
  | g::gs,m => if m % 2 == 1 then hpAux g gs (m/2) else g :: hp gs (m/2)
theorem hpAux_decode {X : Type} {C : Family X} (piv : Signal X) (gs : List (Signal X)) (m : Nat)
    (hpiv : Restriction.Aff C (piv)) (hgs : ∀ g ∈ gs, Restriction.Aff C (g)) :
    ∀ h ∈ hpAux piv gs m, Restriction.Aff C (h) := by
  induction gs generalizing m with
  | nil => intro h hh; cases hh
  | cons g gs ih =>
    intro h hh
    simp only [hpAux, List.mem_cons] at hh
    rcases hh with rfl | hmem
    · split
      · have e : (plus g piv) = Restriction.plus (g) (piv) :=
          rfl
        rw [e]; exact .add (hgs g (.head _)) hpiv
      · exact hgs g (.head _)
    · exact ih (m / 2) (fun x hx => hgs x (.tail _ hx)) h hmem

theorem hp_decode {X : Type} {C : Family X} (gens : List (Signal X)) (norm : Nat)
    (hgs : ∀ g ∈ gens, Restriction.Aff C (g)) :
    ∀ h ∈ hp gens norm, Restriction.Aff C (h) := by
  induction gens generalizing norm with
  | nil => intro h hh; cases hh
  | cons g gs ih =>
    intro h hh
    simp only [hp] at hh
    split at hh
    · exact hpAux_decode g gs (norm / 2) (hgs g (.head _))
        (fun x hx => hgs x (.tail _ hx)) h hh
    · simp only [List.mem_cons] at hh
      rcases hh with rfl | hmem
      · exact hgs _ (.head _)
      · exact ih (norm / 2) (fun x hx => hgs x (.tail _ hx)) h hmem

theorem lastCut_aux {X : Type} {C : Family X} {w : Signal X} (piv : Signal X) (bp : Signal X)
    (hbp : Restriction.Aff C bp) (ep : piv = Restriction.plus bp (Restriction.scale true w))
    (gs : List (Signal X))
    (dec : ∀ g ∈ gs, ∃ c b, Restriction.Aff C b ∧ g = Restriction.plus b (Restriction.scale c w)) :
    ∃ m, m < 2 ^ gs.length ∧ ∀ h ∈ hpAux piv gs m, Restriction.Aff C (h) := by
  induction gs with
  | nil => exact ⟨0, by simp, fun h hh => by cases hh⟩
  | cons g gs ih =>
    obtain ⟨c, b, hb, eg⟩ := dec g (.head _)
    obtain ⟨m, hm, hAff⟩ := ih (fun x hx => dec x (.tail _ hx))
    refine ⟨2 * m + (if c then 1 else 0), ?_, ?_⟩
    · simp only [List.length_cons, Nat.pow_succ]; cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · intro h hh
      simp only [hpAux, List.mem_cons] at hh
      have hdiv : (2 * m + (if c then 1 else 0)) / 2 = m := by
        cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      rcases hh with rfl | hmem
      · cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have hmod : ((2 * m) % 2 == 1) = false := by
            have : (2 * m) % 2 = 0 := by omega
            rw [this]; rfl
          simp only [hmod, Bool.false_eq_true, ↓reduceIte]
          have e : g = b := by
            rw [eg]; funext x; simp [Restriction.plus, Restriction.scale]
          rw [e]; exact hb
        · simp only [↓reduceIte]
          have hmod : ((2 * m + 1) % 2 == 1) = true := by
            have : (2 * m + 1) % 2 = 1 := by omega
            rw [this]; rfl
          simp only [hmod, ↓reduceIte]
          have e : (plus g piv) = Restriction.plus b bp := by
            funext x
            change xor (g x) (piv x) = _
            rw [eg, ep]
            simp only [Restriction.plus, Restriction.scale, Bool.true_and]
            cases b x <;> cases bp x <;> cases w x <;> rfl
          rw [e]; exact .add hb hbp
      · rw [hdiv] at hmem
        exact hAff h hmem

theorem lastCut_list {X : Type} {C : Family X} {w : Signal X} (gens : List (Signal X))
    (dec : ∀ g ∈ gens, ∃ c b, Restriction.Aff C b ∧ g = Restriction.plus b (Restriction.scale c w)) :
    (∀ g ∈ gens, Restriction.Aff C (g)) ∨
    ∃ norm, 1 ≤ norm ∧ norm < 2 ^ gens.length ∧
      ∀ h ∈ hp gens norm, Restriction.Aff C (h) := by
  induction gens with
  | nil => exact Or.inl (fun g hg => by cases hg)
  | cons g gs ih =>
    obtain ⟨c, b, hb, eg⟩ := dec g (.head _)
    cases c
    · have hg : Restriction.Aff C (g) := by
        have e : g = b := by rw [eg]; funext x; simp [Restriction.plus, Restriction.scale]
        rw [e]; exact hb
      rcases ih (fun x hx => dec x (.tail _ hx)) with hall | ⟨norm, h1, h2, hAff⟩
      · left
        intro x hx; cases hx with
        | head => exact hg
        | tail _ hm => exact hall x hm
      · right
        refine ⟨2 * norm, by omega, ?_, ?_⟩
        · simp only [List.length_cons, Nat.pow_succ]; omega
        · intro h hh
          have hmod : ((2 * norm) % 2 == 1) = false := by
            have : (2 * norm) % 2 = 0 := by omega
            rw [this]; rfl
          have hdiv : (2 * norm) / 2 = norm := by omega
          simp only [hp, hmod, Bool.false_eq_true, ↓reduceIte, hdiv, List.mem_cons] at hh
          rcases hh with rfl | hmem
          · exact hg
          · exact hAff h hmem
    · right
      obtain ⟨m, hm, hAff⟩ := lastCut_aux g b hb eg gs (fun x hx => dec x (.tail _ hx))
      refine ⟨2 * m + 1, by omega, ?_, ?_⟩
      · simp only [List.length_cons, Nat.pow_succ]; omega
      · intro h hh
        have hmod : ((2 * m + 1) % 2 == 1) = true := by
          have : (2 * m + 1) % 2 = 1 := by omega
          rw [this]; rfl
        have hdiv : (2 * m + 1) / 2 = m := by omega
        simp only [hp, hmod, ↓reduceIte, hdiv] at hh
        exact hAff h hh


/-- All last-gate hyperplanes bounded by b imply a bound b+1. -/
theorem cut {X : Type} {B : Family X} (gs : List (Signal X)) (b : Nat)
    (hb : 1 ≤ b) (hlen : 1 ≤ gs.length)
    (branches : ∀ m, 1 ≤ m → m < 2^gs.length →
      ∀ k, Program k B (Out (hp gs m)) → b ≤ k)
    {k : Nat} (p : Program k B (Out gs)) : b+1 ≤ k := by
  have hpow : 1 < 2^gs.length := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega) hlen
    simp only [Nat.pow_one] at h
    omega
  cases k with
  | zero =>
    have ph : Program 0 B (Out (hp gs 1)) := decode p (fun f hf =>
      hp_decode gs 1 (fun g hg => .base _ hg) f hf)
    have h := branches 1 (by omega) hpow 0 ph
    omega
  | succ k =>
    obtain ⟨C,w,pref,dec⟩ := lastCut p
    rcases lastCut_list gs (fun g hg => dec g hg) with hall | ⟨m,h1,h2,haff⟩
    · have ph : Program k B (Out (hp gs 1)) := decode pref (fun f hf =>
        hp_decode gs 1 hall f hf)
      have h := branches 1 (by omega) hpow k ph
      omega
    · have ph : Program k B (Out (hp gs m)) := decode pref haff
      have h := branches m h1 h2 k ph
      omega

#print axioms eliminate
#print axioms cut
end BeyondStrassen.ThreeByThreeLowerCore
