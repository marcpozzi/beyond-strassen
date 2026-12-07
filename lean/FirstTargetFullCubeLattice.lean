import FirstTargetFourierLattice
import CompatibleBilinearCorrelation

/-! The nine-gate Fourier lattice on the actual full eighteen-input cube.
The initial family consists only of the eighteen raw coordinate bits.
All later AND operands and intermediate wires remain unrestricted.
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
namespace BeyondStrassen.FirstTargetFullCubeLattice
open Restriction CompatibleGlobalDualNorm CompatibleBilinearCorrelation
open FirstTargetFourierLattice

local instance : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

abbrev X := V × V
def input (side : Bool) (i : Fin 9) (x : X) : Bool :=
  if side then x.2.getLsbD i.val else x.1.getLsbD i.val
def inputs : Family X := fun f => ∃ side i, f = input side i

def frequency (alpha beta : V) (x : X) : Bool :=
  xor (dot9 alpha x.1) (dot9 beta x.2)
def affineValue (alpha beta : V) (c : Bool) (x : X) : Bool :=
  xor c (frequency alpha beta x)

private theorem basis_dot : ∀ (i : Fin 9) (a : V),
    dot9 (1 <<< i.val) a = a.getLsbD i.val := by decide

theorem affine_input_representation {f : Signal X} (hf : Aff inputs f) :
    ∃ alpha beta c, f = affineValue alpha beta c := by
  induction hf with
  | base f h =>
    obtain ⟨side,i,rfl⟩ := h
    cases side with
    | false =>
      refine ⟨(1 : V) <<< i.val, 0#9, false, ?_⟩
      funext x
      simp only [input, affineValue, frequency, dot9_zero,
        Bool.false_xor, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
      exact (basis_dot i x.1).symm
    | true =>
      refine ⟨0#9, (1 : V) <<< i.val, false, ?_⟩
      funext x
      simp only [input, affineValue, frequency, dot9_zero,
        Bool.false_xor, ↓reduceIte]
      exact (basis_dot i x.2).symm
  | konst c =>
    refine ⟨0, 0, c, ?_⟩
    funext x
    simp [affineValue, frequency, dot9_zero]
  | @add u v _ _ ihu ihv =>
    obtain ⟨a,b,c,rfl⟩ := ihu
    obtain ⟨d,e,f,rfl⟩ := ihv
    refine ⟨a ^^^ d, b ^^^ e, xor c f, ?_⟩
    funext x
    simp only [affineValue, frequency, plus, dot9_xor_left]
    ac_rfl

private theorem sum_flatMap_int {Y Z : Type} (xs : List Y) (ys : Y → List Z)
    (f : Z → Int) :
    ((xs.flatMap ys).map f).sum = (xs.map (fun x => ((ys x).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_mul_const {Y : Type} (xs : List Y) (f : Y → Int) (m : Int) :
    (xs.map (fun x => f x * m)).sum = (xs.map f).sum * m := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_mul]

theorem affine_full_sum (alpha beta : V) (c : Bool) :
    fullSum pairs9 (affineValue alpha beta c) =
      (character c * (if alpha = 0#9 then 512 else 0)) *
      (if beta = 0#9 then 512 else 0) := by
  have he : ∀ a : V,
      (enum9.map (fun b => character (affineValue alpha beta c (a,b)))).sum =
      character (xor c (dot9 alpha a)) * (if beta = 0#9 then 512 else 0) := by
    intro a
    have h := affine_walsh beta (xor c (dot9 alpha a))
    have hh : (fun b : V => character (affineValue alpha beta c (a,b))) =
        (fun b : V => character (xor (xor c (dot9 alpha a)) (dot9 beta b))) := by
      funext b
      unfold affineValue frequency
      rw [Bool.xor_assoc]
    rw [hh]
    exact h
  simp only [fullSum, pairs9, sum_flatMap_int, List.map_map, Function.comp_def]
  simp only [he]
  rw [sum_mul_const, affine_walsh]

theorem affine_full_divisible (alpha beta : V) (c : Bool) :
    (262144 : Int) ∣ fullSum pairs9 (affineValue alpha beta c) := by
  rw [affine_full_sum]
  by_cases ha : alpha = 0#9 <;> by_cases hb : beta = 0#9 <;>
    cases c <;> simp [ha, hb, character]

/-- Orthogonality of all eighteen raw input characters gives the full
cube-size divisor before any paid gate. -/
theorem initial_correlations_divisible (alpha beta : V)
    (f : Signal X) (hf : Aff inputs f) :
    (262144 : Int) ∣ correlation pairs9 (frequency alpha beta) f := by
  obtain ⟨a,b,c,rfl⟩ := affine_input_representation hf
  have he : (fun x : X => xor (frequency alpha beta x) (affineValue a b c x)) =
      affineValue (alpha ^^^ a) (beta ^^^ b) c := by
    funext x
    simp only [affineValue, frequency, dot9_xor_left]
    ac_rfl
  change (262144 : Int) ∣ fullSum pairs9
    (fun x => xor (frequency alpha beta x) (affineValue a b c x))
  rw [he]
  exact affine_full_divisible _ _ _

/-- Every full-cube Walsh coefficient of every output of a nine-AND
program over the eighteen ordinary input bits is divisible by512. -/
theorem nine_gate_full_cube_lattice {T : Family X} (prog : Program 9 inputs T)
    (alpha beta : V) (f : Signal X) (hf : T f) :
    (512 : Int) ∣ correlation pairs9 (frequency alpha beta) f := by
  exact nine_gate_lattice pairs9 (frequency alpha beta) prog
    (initial_correlations_divisible alpha beta) f hf

#print axioms affine_input_representation
#print axioms affine_full_sum
#print axioms initial_correlations_divisible
#print axioms nine_gate_full_cube_lattice
end BeyondStrassen.FirstTargetFullCubeLattice
