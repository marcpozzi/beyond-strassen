import CompatibleBilinearCorrelation

namespace BeyondStrassen.CompatibleLinearCertificates
open CompatibleBilinearCorrelation

def unitRows : List V := [1,2,4,8,16,32,64,128,256]
def high16 : List V := (List.finRange 16).map (fun a => BitVec.ofNat 9 (32*a.val))

theorem matApply_zero (rows : List V) : matApply rows 0#9 = 0#9 := by
  have h := matApply_xor rows 0#9 0#9
  simpa only [BitVec.xor_self] using h

theorem matApplyFrom_map (rows D : List V) (i : Nat) (a : V) :
    matApplyFrom i (rows.map (matApply D)) a = matApply D (matApplyFrom i rows a) := by
  induction rows generalizing i with
  | nil => simp [matApplyFrom, matApply_zero]
  | cons r rs ih =>
    simp only [List.map_cons, matApplyFrom]
    cases h : a.getLsbD i <;>
      simp [h, matApply_xor, matApply_zero, ih]

theorem matApply_map (rows D : List V) (a : V) :
    matApply (rows.map (matApply D)) a = matApply D (matApply rows a) :=
  matApplyFrom_map rows D 0 a

private theorem mask_xor (a b c : V) :
    (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.getLsbD_and, BitVec.getLsbD_xor, Bool.and_xor_distrib_right]

theorem matApplyFrom_mask (rows : List V) (mask : V) (i : Nat) (a : V) :
    matApplyFrom i (rows.map (fun v => v &&& mask)) a = matApplyFrom i rows a &&& mask := by
  induction rows generalizing i with
  | nil => simp [matApplyFrom]
  | cons r rs ih =>
    simp only [List.map_cons, matApplyFrom]
    cases h : a.getLsbD i <;> simp [h, mask_xor, ih]

theorem matApply_mask (rows : List V) (mask : V) (a : V) :
    matApply (rows.map (fun v => v &&& mask)) a = matApply rows a &&& mask :=
  matApplyFrom_mask rows mask 0 a

private theorem units_checked : ∀ a : V, matApply unitRows a = a := by decide
theorem matApply_units (a : V) : matApply unitRows a = a := units_checked a

private theorem high16_checked : ∀ a : V, a &&& 31#9 = 0#9 → a ∈ high16 := by decide
theorem mem_high16 (a : V) (h : a &&& 31#9 = 0#9) : a ∈ high16 := high16_checked a h

/-- Nine checked row images certify an inverse. Nine more checked row images
show that the low five outputs are linear combinations of M's outputs. Thus
the kernel embeds in four free bits, with no enumeration of its512 inputs. -/
theorem kernelSize_le_of_inverse (M K D P : List V)
    (hKD : K.map (matApply D) = unitRows)
    (hKP : K.map (fun v => v &&& 31#9) = M.map (matApply P)) :
    kernelSize M ≤ 16 := by
  apply kernelSize_le_of_cover M (high16.map (matApply D))
  · simp [high16]
  · intro a ha
    have hi : matApply D (matApply K a) = a := by
      rw [← matApply_map, hKD, matApply_units]
    have hl : matApply K a &&& 31#9 = 0#9 := by
      rw [← matApply_mask, hKP, matApply_map, ha]
      exact matApply_zero P
    exact List.mem_map.mpr ⟨matApply K a, mem_high16 _ hl, hi⟩

#print axioms matApply_map
#print axioms matApply_mask
#print axioms kernelSize_le_of_inverse
end BeyondStrassen.CompatibleLinearCertificates
