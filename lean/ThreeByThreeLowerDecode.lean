import ThreeByThreeLowerModel

/-! Free XOR decoding and explicit output hyperplanes for the matrix model. -/
namespace BeyondStrassen.ThreeByThreeLower
open Restriction ThreeByThreeLowerCore

def maskSum : List Mask → Nat → Mask
  | [], _ => 0
  | m :: ms, w => if w % 2 == 1 then m ^^^ maskSum ms (w / 2) else maskSum ms (w / 2)

theorem aff_maskSum {B : Family X} (ms : List Mask) (w : Nat)
    (h : ∀ m ∈ ms, Aff B (q m)) : Aff B (q (maskSum ms w)) := by
  induction ms generalizing w with
  | nil => exact aff_qzero
  | cons m ms ih =>
    simp only [maskSum]
    split
    · exact aff_qxor (h m (.head _)) (ih (w / 2) (fun a ha => h a (.tail _ ha)))
    · exact ih (w / 2) (fun a ha => h a (.tail _ ha))

theorem aff_of_masks (ms : List Mask) (m : Mask) (w : Nat)
    (he : maskSum ms w = m) : Aff (outputs ms) (q m) := by
  rw [← he]
  exact aff_maskSum ms w (fun a ha => .base _ (List.mem_map.mpr ⟨a, ha, rfl⟩))

theorem program_decode_masks {k : Nat} {src dst : List Mask}
    (h : ∀ m ∈ dst, ∃ w : Nat, maskSum src w = m)
    (p : Program k inputs (outputs src)) : Program k inputs (outputs dst) := by
  apply decode p
  intro f hf
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
  obtain ⟨w, hw⟩ := h m hm
  exact aff_of_masks src m w hw

def checkDecode (src dst : List Mask) (ws : List Nat) : Bool :=
  (ws.map (maskSum src)) == dst

theorem program_decode_checked {k : Nat} {src dst : List Mask} (ws : List Nat)
    (h : checkDecode src dst ws = true)
    (p : Program k inputs (outputs src)) : Program k inputs (outputs dst) := by
  have he : ws.map (maskSum src) = dst := by simpa [checkDecode] using h
  apply program_decode_masks (p := p)
  intro m hm
  rw [← he] at hm
  obtain ⟨w, _, hw⟩ := List.mem_map.mp hm
  exact ⟨w, hw⟩

def maskHpAux (piv : Mask) : List Mask → Nat → List Mask
  | [], _ => []
  | m :: ms, n => (if n % 2 == 1 then m ^^^ piv else m) :: maskHpAux piv ms (n / 2)

def maskHp : List Mask → Nat → List Mask
  | [], _ => []
  | m :: ms, n => if n % 2 == 1 then maskHpAux m ms (n / 2) else m :: maskHp ms (n / 2)

theorem hpAux_map (piv : Mask) (ms : List Mask) (n : Nat) :
    hpAux (q piv) (ms.map q) n = (maskHpAux piv ms n).map q := by
  induction ms generalizing n with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, hpAux, maskHpAux, ih]
    split <;> simp only [q_xor]

theorem hp_map (ms : List Mask) (n : Nat) :
    hp (ms.map q) n = (maskHp ms n).map q := by
  induction ms generalizing n with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, hp, maskHp]
    split
    · exact hpAux_map m ms (n / 2)
    · simpa only [List.map_cons] using congrArg (List.cons (q m)) (ih (n / 2))

theorem program_hp {k : Nat} (ms : List Mask) (n : Nat)
    (p : Program k inputs (Out (hp (ms.map q) n))) :
    Program k inputs (outputs (maskHp ms n)) := by
  simpa only [hp_map, outputs] using p

#print axioms program_decode_checked
#print axioms program_hp
end BeyondStrassen.ThreeByThreeLower
