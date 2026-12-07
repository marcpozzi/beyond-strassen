import ThreeByThreeLowerDecode
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
namespace BeyondStrassen.ThreeByThreeUnconditional18
open Restriction ThreeByThreeLowerCore ThreeByThreeLower
open PrivateVariables (Bits)
private theorem bne_comm_u18 (a b : Bool) : (a != b) = (b != a) := by cases a <;> cases b <;> rfl
local instance : Std.Commutative (fun (a b : Bool) => a != b) := ⟨bne_comm_u18⟩
private theorem bit_if_u18 (b : Bool) (v : BitVec 18) (i : Nat) :
    (if b then v else 0).getLsbD i = (b && v.getLsbD i) := by cases b <;> simp

namespace ElimU18_1
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 8 else 0) ^^^ (if z.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.1 then 32 else 0) ^^^ (if z.2.2.2.2.1 then 64 else 0) ^^^ (if z.2.2.2.2.2.1 then 128 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 256 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 10,x.getLsbD 13,x.getLsbD 16,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=3),decide (i=4),decide (i=5),decide (i=6),decide (i=7),decide (i=8),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 1024 else 0) ^^^ (if b4 then 8192 else 0) ^^^ (if b5 then 65536 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 160 (sh (x,t)) = PrivateVariables.target 6 (q 160) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp at hf
end ElimU18_1
theorem stepU18_1
    (child : ∀ k, Program k inputs (outputs []) → 0 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [160])) : 6 ≤ k := by
  have pp := program_decode_checked (dst := [160]) [1] (by decide) p
  have h := eliminate (q 160) (([] : List Mask).map q) ElimU18_1.sh ElimU18_1.coeff
    ElimU18_1.hin ElimU18_1.surj ElimU18_1.heq ElimU18_1.inv
    (T := outputs [160])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_4
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 128 else 0) ^^^ (if b2 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 80 (sh (x,t)) = PrivateVariables.target 3 (q 80) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([160] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_4
theorem stepU18_4
    (child : ∀ k, Program k inputs (outputs [160]) → 6 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [80,160])) : 9 ≤ k := by
  have pp := program_decode_checked (dst := [80,160]) [1,2] (by decide) p
  have h := eliminate (q 80) (([160] : List Mask).map q) ElimU18_4.sh ElimU18_4.coeff
    ElimU18_4.hin ElimU18_4.surj ElimU18_4.heq ElimU18_4.inv
    (T := outputs [80,160])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_5
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 512 else 0) ^^^ (if z.2.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 64 else 0) ^^^ (if b4 then 128 else 0) ^^^ (if b5 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 68 (sh (x,t)) = PrivateVariables.target 6 (q 68) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([160] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_5
theorem stepU18_5
    (child : ∀ k, Program k inputs (outputs [160]) → 6 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [68,160])) : 12 ≤ k := by
  have pp := program_decode_checked (dst := [68,160]) [1,2] (by decide) p
  have h := eliminate (q 68) (([160] : List Mask).map q) ElimU18_5.sh ElimU18_5.coeff
    ElimU18_5.hin ElimU18_5.surj ElimU18_5.heq ElimU18_5.inv
    (T := outputs [68,160])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_6
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 1024 else 0) ^^^ (if z.2.2.2.2.2.1 then 8192 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 65536 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 3,x.getLsbD 4,x.getLsbD 5,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=10),decide (i=13),decide (i=16),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 8 else 0) ^^^ (if b4 then 16 else 0) ^^^ (if b5 then 32 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 20 (sh (x,t)) = PrivateVariables.target 6 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([96] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_6
theorem stepU18_6
    (child : ∀ k, Program k inputs (outputs [96]) → 6 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,96])) : 12 ≤ k := by
  have pp := program_decode_checked (dst := [20,96]) [1,2] (by decide) p
  have h := eliminate (q 20) (([96] : List Mask).map q) ElimU18_6.sh ElimU18_6.coeff
    ElimU18_6.hin ElimU18_6.surj ElimU18_6.heq ElimU18_6.inv
    (T := outputs [20,96])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_8
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 128 else 0) ^^^ (if b2 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 64 (sh (x,t)) = PrivateVariables.target 3 (q 64) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_8
theorem stepU18_8
    (child : ∀ k, Program k inputs (outputs [128,256]) → 6 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [64,128,256])) : 9 ≤ k := by
  have pp := program_decode_checked (dst := [64,128,256]) [1,2,4] (by decide) p
  have h := eliminate (q 64) (([128,256] : List Mask).map q) ElimU18_8.sh ElimU18_8.coeff
    ElimU18_8.hin ElimU18_8.surj ElimU18_8.heq ElimU18_8.inv
    (T := outputs [64,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_13
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 2048 else 0) ^^^ (if z.2.2.1 then 16384 else 0) ^^^ (if z.2.2.2.1 then 131072 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 3,x.getLsbD 4,x.getLsbD 5,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=11),decide (i=14),decide (i=17),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 8 else 0) ^^^ (if b1 then 16 else 0) ^^^ (if b2 then 32 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 32 (sh (x,t)) = PrivateVariables.target 3 (q 32) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([80,128] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_13
theorem stepU18_13
    (child : ∀ k, Program k inputs (outputs [80,128]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [32,80,128])) : 12 ≤ k := by
  have pp := program_decode_checked (dst := [32,80,128]) [1,2,4] (by decide) p
  have h := eliminate (q 32) (([80,128] : List Mask).map q) ElimU18_13.sh ElimU18_13.coeff
    ElimU18_13.hin ElimU18_13.surj ElimU18_13.heq ElimU18_13.inv
    (T := outputs [32,80,128])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_15
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 512 else 0) ^^^ (if z.2.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 64 else 0) ^^^ (if b4 then 128 else 0) ^^^ (if b5 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 68 (sh (x,t)) = PrivateVariables.target 6 (q 68) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([160,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_15
theorem stepU18_15
    (child : ∀ k, Program k inputs (outputs [160,256]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [68,160,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [68,160,256]) [1,2,4] (by decide) p
  have h := eliminate (q 68) (([160,256] : List Mask).map q) ElimU18_15.sh ElimU18_15.coeff
    ElimU18_15.hin ElimU18_15.surj ElimU18_15.heq ElimU18_15.inv
    (T := outputs [68,160,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_16
def sh (z : X × Bits 9) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 8 else 0) ^^^ (if z.2.2.2.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32 else 0) ^^^ (if z.2.2.2.2.2.2.2.1 then 512 else 0) ^^^ (if z.2.2.2.2.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.2.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 9 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 10,x.getLsbD 13,x.getLsbD 16,x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 9 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=3),decide (i=4),decide (i=5),decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,b6,b7,b8,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 9, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 1024 else 0) ^^^ (if b4 then 8192 else 0) ^^^ (if b5 then 65536 else 0) ^^^ (if b6 then 64 else 0) ^^^ (if b7 then 128 else 0) ^^^ (if b8 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 9) : q 84 (sh (x,t)) = PrivateVariables.target 9 (q 84) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_16
theorem stepU18_16
    (child : ∀ k, Program k inputs (outputs [128,256]) → 6 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [84,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [84,128,256]) [1,2,4] (by decide) p
  have h := eliminate (q 84) (([128,256] : List Mask).map q) ElimU18_16.sh ElimU18_16.coeff
    ElimU18_16.hin ElimU18_16.surj ElimU18_16.heq ElimU18_16.inv
    (T := outputs [84,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_17
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 512 else 0) ^^^ (if z.2.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 64 else 0) ^^^ (if b4 then 128 else 0) ^^^ (if b5 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 84 (sh (x,t)) = PrivateVariables.target 6 (q 84) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([160,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_17
theorem stepU18_17
    (child : ∀ k, Program k inputs (outputs [160,256]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [84,160,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [84,160,256]) [1,2,4] (by decide) p
  have h := eliminate (q 84) (([160,256] : List Mask).map q) ElimU18_17.sh ElimU18_17.coeff
    ElimU18_17.hin ElimU18_17.surj ElimU18_17.heq ElimU18_17.inv
    (T := outputs [84,160,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_18
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 1024 else 0) ^^^ (if z.2.2.2.2.2.1 then 8192 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 65536 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 3,x.getLsbD 4,x.getLsbD 5,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=10),decide (i=13),decide (i=16),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 8 else 0) ^^^ (if b4 then 16 else 0) ^^^ (if b5 then 32 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 20 (sh (x,t)) = PrivateVariables.target 6 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([96,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_18
theorem stepU18_18
    (child : ∀ k, Program k inputs (outputs [96,256]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,96,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [20,96,256]) [1,2,4] (by decide) p
  have h := eliminate (q 20) (([96,256] : List Mask).map q) ElimU18_18.sh ElimU18_18.coeff
    ElimU18_18.hin ElimU18_18.surj ElimU18_18.heq ElimU18_18.inv
    (T := outputs [20,96,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_19
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 512 else 0) ^^^ (if z.2.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 64 else 0) ^^^ (if b4 then 128 else 0) ^^^ (if b5 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 68 (sh (x,t)) = PrivateVariables.target 6 (q 68) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,160] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_19
theorem stepU18_19
    (child : ∀ k, Program k inputs (outputs [16,160]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [16,68,160])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [68,16,160]) [2,1,4] (by decide) p
  have h := eliminate (q 68) (([16,160] : List Mask).map q) ElimU18_19.sh ElimU18_19.coeff
    ElimU18_19.hin ElimU18_19.surj ElimU18_19.heq ElimU18_19.inv
    (T := outputs [68,16,160])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_21
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 128 else 0) ^^^ (if b2 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 96 (sh (x,t)) = PrivateVariables.target 3 (q 96) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([132,272] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_21
theorem stepU18_21
    (child : ∀ k, Program k inputs (outputs [132,272]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [96,132,272])) : 12 ≤ k := by
  have pp := program_decode_checked (dst := [96,132,272]) [1,2,4] (by decide) p
  have h := eliminate (q 96) (([132,272] : List Mask).map q) ElimU18_21.sh ElimU18_21.coeff
    ElimU18_21.hin ElimU18_21.surj ElimU18_21.heq ElimU18_21.inv
    (T := outputs [96,132,272])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_22
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([80,160] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_22
theorem stepU18_22
    (child : ∀ k, Program k inputs (outputs [80,160]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,80,160])) : 12 ≤ k := by
  have pp := program_decode_checked (dst := [12,80,160]) [1,2,4] (by decide) p
  have h := eliminate (q 12) (([80,160] : List Mask).map q) ElimU18_22.sh ElimU18_22.coeff
    ElimU18_22.hin ElimU18_22.surj ElimU18_22.heq ElimU18_22.inv
    (T := outputs [12,80,160])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_31
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 8 else 0) ^^^ (if z.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.1 then 32 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=3),decide (i=4),decide (i=5),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 32 (sh (x,t)) = PrivateVariables.target 3 (q 32) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([64,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_31
theorem stepU18_31
    (child : ∀ k, Program k inputs (outputs [64,128,256]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [32,64,128,256])) : 12 ≤ k := by
  have pp := program_decode_checked (dst := [32,64,128,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 32) (([64,128,256] : List Mask).map q) ElimU18_31.sh ElimU18_31.coeff
    ElimU18_31.hin ElimU18_31.surj ElimU18_31.heq ElimU18_31.inv
    (T := outputs [32,64,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_38
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 8 else 0) ^^^ (if z.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.1 then 32 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=3),decide (i=4),decide (i=5),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 32 (sh (x,t)) = PrivateVariables.target 3 (q 32) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([68,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_38
theorem stepU18_38
    (child : ∀ k, Program k inputs (outputs [68,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [32,68,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [32,68,128,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 32) (([68,128,256] : List Mask).map q) ElimU18_38.sh ElimU18_38.coeff
    ElimU18_38.hin ElimU18_38.surj ElimU18_38.heq ElimU18_38.inv
    (T := outputs [32,68,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_39
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 8 else 0) ^^^ (if z.2.2.2.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 10,x.getLsbD 13,x.getLsbD 16,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=3),decide (i=4),decide (i=5),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 1024 else 0) ^^^ (if b4 then 8192 else 0) ^^^ (if b5 then 65536 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 20 (sh (x,t)) = PrivateVariables.target 6 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([64,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_39
theorem stepU18_39
    (child : ∀ k, Program k inputs (outputs [64,128,256]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,64,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [20,64,128,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 20) (([64,128,256] : List Mask).map q) ElimU18_39.sh ElimU18_39.coeff
    ElimU18_39.hin ElimU18_39.surj ElimU18_39.heq ElimU18_39.inv
    (T := outputs [20,64,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_41
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 20 (sh (x,t)) = PrivateVariables.target 3 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([96,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_41
theorem stepU18_41
    (child : ∀ k, Program k inputs (outputs [96,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,96,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [20,96,128,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 20) (([96,128,256] : List Mask).map q) ElimU18_41.sh ElimU18_41.coeff
    ElimU18_41.hin ElimU18_41.surj ElimU18_41.heq ElimU18_41.inv
    (T := outputs [20,96,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_42
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 1024 else 0) ^^^ (if z.2.2.2.2.2.1 then 8192 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 65536 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 3,x.getLsbD 4,x.getLsbD 5,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=10),decide (i=13),decide (i=16),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 8 else 0) ^^^ (if b4 then 16 else 0) ^^^ (if b5 then 32 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 20 (sh (x,t)) = PrivateVariables.target 6 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([32,64,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_42
theorem stepU18_42
    (child : ∀ k, Program k inputs (outputs [32,64,256]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,32,64,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [20,32,64,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 20) (([32,64,256] : List Mask).map q) ElimU18_42.sh ElimU18_42.coeff
    ElimU18_42.hin ElimU18_42.surj ElimU18_42.heq ElimU18_42.inv
    (T := outputs [20,32,64,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_43
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 20 (sh (x,t)) = PrivateVariables.target 3 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([64,160,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_43
theorem stepU18_43
    (child : ∀ k, Program k inputs (outputs [64,160,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,64,160,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [20,64,160,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 20) (([64,160,256] : List Mask).map q) ElimU18_43.sh ElimU18_43.coeff
    ElimU18_43.hin ElimU18_43.surj ElimU18_43.heq ElimU18_43.inv
    (T := outputs [20,64,160,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_44
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 128 else 0) ^^^ (if b2 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 64 (sh (x,t)) = PrivateVariables.target 3 (q 64) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([20,32,128] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_44
theorem stepU18_44
    (child : ∀ k, Program k inputs (outputs [20,32,128]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,32,64,128])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [64,20,32,128]) [4,1,2,8] (by decide) p
  have h := eliminate (q 64) (([20,32,128] : List Mask).map q) ElimU18_44.sh ElimU18_44.coeff
    ElimU18_44.hin ElimU18_44.surj ElimU18_44.heq ElimU18_44.inv
    (T := outputs [64,20,32,128])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_45
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 8 else 0) ^^^ (if z.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.1 then 32 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 10,x.getLsbD 13,x.getLsbD 16,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=3),decide (i=4),decide (i=5),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 1024 else 0) ^^^ (if b1 then 8192 else 0) ^^^ (if b2 then 65536 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 20 (sh (x,t)) = PrivateVariables.target 3 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([68,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_45
theorem stepU18_45
    (child : ∀ k, Program k inputs (outputs [68,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,68,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [20,68,128,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 20) (([68,128,256] : List Mask).map q) ElimU18_45.sh ElimU18_45.coeff
    ElimU18_45.hin ElimU18_45.surj ElimU18_45.heq ElimU18_45.inv
    (T := outputs [20,68,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_46
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 8 else 0) ^^^ (if z.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.1 then 32 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 10,x.getLsbD 13,x.getLsbD 16,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=3),decide (i=4),decide (i=5),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 1024 else 0) ^^^ (if b1 then 8192 else 0) ^^^ (if b2 then 65536 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 16 (sh (x,t)) = PrivateVariables.target 3 (q 16) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([64,132,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_46
theorem stepU18_46
    (child : ∀ k, Program k inputs (outputs [64,132,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [16,64,132,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [16,64,132,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 16) (([64,132,256] : List Mask).map q) ElimU18_46.sh ElimU18_46.coeff
    ElimU18_46.hin ElimU18_46.surj ElimU18_46.heq ElimU18_46.inv
    (T := outputs [16,64,132,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_48
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 128 else 0) ^^^ (if b2 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 68 (sh (x,t)) = PrivateVariables.target 3 (q 68) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([20,32,128] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_48
theorem stepU18_48
    (child : ∀ k, Program k inputs (outputs [20,32,128]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,32,68,128])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [68,20,32,128]) [4,1,2,8] (by decide) p
  have h := eliminate (q 68) (([20,32,128] : List Mask).map q) ElimU18_48.sh ElimU18_48.coeff
    ElimU18_48.hin ElimU18_48.surj ElimU18_48.heq ElimU18_48.inv
    (T := outputs [68,20,32,128])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_50
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([96,128,272] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_50
theorem stepU18_50
    (child : ∀ k, Program k inputs (outputs [96,128,272]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,96,128,272])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,96,128,272]) [1,2,4,8] (by decide) p
  have h := eliminate (q 4) (([96,128,272] : List Mask).map q) ElimU18_50.sh ElimU18_50.coeff
    ElimU18_50.hin ElimU18_50.surj ElimU18_50.heq ElimU18_50.inv
    (T := outputs [4,96,128,272])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_51
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,96,384] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_51
theorem stepU18_51
    (child : ∀ k, Program k inputs (outputs [16,96,384]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,16,96,384])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,16,96,384]) [1,2,4,8] (by decide) p
  have h := eliminate (q 4) (([16,96,384] : List Mask).map q) ElimU18_51.sh ElimU18_51.coeff
    ElimU18_51.hin ElimU18_51.surj ElimU18_51.heq ElimU18_51.inv
    (T := outputs [4,16,96,384])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_52
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,64,160] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_52
theorem stepU18_52
    (child : ∀ k, Program k inputs (outputs [16,64,160]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,16,64,160])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,16,64,160]) [1,2,4,8] (by decide) p
  have h := eliminate (q 4) (([16,64,160] : List Mask).map q) ElimU18_52.sh ElimU18_52.coeff
    ElimU18_52.hin ElimU18_52.surj ElimU18_52.heq ElimU18_52.inv
    (T := outputs [4,16,64,160])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_53
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([80,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_53
theorem stepU18_53
    (child : ∀ k, Program k inputs (outputs [80,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,80,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,80,128,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 12) (([80,128,256] : List Mask).map q) ElimU18_53.sh ElimU18_53.coeff
    ElimU18_53.hin ElimU18_53.surj ElimU18_53.heq ElimU18_53.inv
    (T := outputs [12,80,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_55
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([64,128,272] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_55
theorem stepU18_55
    (child : ∀ k, Program k inputs (outputs [64,128,272]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,64,128,272])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,64,128,272]) [1,2,4,8] (by decide) p
  have h := eliminate (q 12) (([64,128,272] : List Mask).map q) ElimU18_55.sh ElimU18_55.coeff
    ElimU18_55.hin ElimU18_55.surj ElimU18_55.heq ElimU18_55.inv
    (T := outputs [12,64,128,272])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_56
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([80,160,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_56
theorem stepU18_56
    (child : ∀ k, Program k inputs (outputs [80,160,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,80,160,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,80,160,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 12) (([80,160,256] : List Mask).map q) ElimU18_56.sh ElimU18_56.coeff
    ElimU18_56.hin ElimU18_56.surj ElimU18_56.heq ElimU18_56.inv
    (T := outputs [12,80,160,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_58
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([32,80,128] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_58
theorem stepU18_58
    (child : ∀ k, Program k inputs (outputs [32,80,128]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,32,80,128])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,32,80,128]) [1,2,4,8] (by decide) p
  have h := eliminate (q 12) (([32,80,128] : List Mask).map q) ElimU18_58.sh ElimU18_58.coeff
    ElimU18_58.hin ElimU18_58.surj ElimU18_58.heq ElimU18_58.inv
    (T := outputs [12,32,80,128])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_60
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,96,128] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_60
theorem stepU18_60
    (child : ∀ k, Program k inputs (outputs [16,96,128]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,16,96,128])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,16,96,128]) [1,2,4,8] (by decide) p
  have h := eliminate (q 12) (([16,96,128] : List Mask).map q) ElimU18_60.sh ElimU18_60.coeff
    ElimU18_60.hin ElimU18_60.surj ElimU18_60.heq ElimU18_60.inv
    (T := outputs [12,16,96,128])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_62
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,64,160] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_62
theorem stepU18_62
    (child : ∀ k, Program k inputs (outputs [16,64,160]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,16,64,160])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,16,64,160]) [1,2,4,8] (by decide) p
  have h := eliminate (q 12) (([16,64,160] : List Mask).map q) ElimU18_62.sh ElimU18_62.coeff
    ElimU18_62.hin ElimU18_62.surj ElimU18_62.heq ElimU18_62.inv
    (T := outputs [12,16,64,160])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_64
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 28 (sh (x,t)) = PrivateVariables.target 3 (q 28) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([88,160,264] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_64
theorem stepU18_64
    (child : ∀ k, Program k inputs (outputs [88,160,264]) → 10 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [28,68,160,264])) : 13 ≤ k := by
  have pp := program_decode_checked (dst := [28,88,160,264]) [1,3,4,8] (by decide) p
  have h := eliminate (q 28) (([88,160,264] : List Mask).map q) ElimU18_64.sh ElimU18_64.coeff
    ElimU18_64.hin ElimU18_64.surj ElimU18_64.heq ElimU18_64.inv
    (T := outputs [28,88,160,264])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_74
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 20 (sh (x,t)) = PrivateVariables.target 3 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([32,64,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_74
theorem stepU18_74
    (child : ∀ k, Program k inputs (outputs [32,64,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,32,64,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [20,32,64,128,256]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 20) (([32,64,128,256] : List Mask).map q) ElimU18_74.sh ElimU18_74.coeff
    ElimU18_74.hin ElimU18_74.surj ElimU18_74.heq ElimU18_74.inv
    (T := outputs [20,32,64,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_75
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 512 else 0) ^^^ (if z.2.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 64 else 0) ^^^ (if b4 then 128 else 0) ^^^ (if b5 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 68 (sh (x,t)) = PrivateVariables.target 6 (q 68) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,32,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_75
theorem stepU18_75
    (child : ∀ k, Program k inputs (outputs [16,32,128,256]) → 10 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [16,32,68,128,256])) : 16 ≤ k := by
  have pp := program_decode_checked (dst := [68,16,32,128,256]) [4,1,2,8,16] (by decide) p
  have h := eliminate (q 68) (([16,32,128,256] : List Mask).map q) ElimU18_75.sh ElimU18_75.coeff
    ElimU18_75.hin ElimU18_75.surj ElimU18_75.heq ElimU18_75.inv
    (T := outputs [68,16,32,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_77
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,96,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_77
theorem stepU18_77
    (child : ∀ k, Program k inputs (outputs [16,96,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,16,96,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,16,96,128,256]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 4) (([16,96,128,256] : List Mask).map q) ElimU18_77.sh ElimU18_77.coeff
    ElimU18_77.hin ElimU18_77.surj ElimU18_77.heq ElimU18_77.inv
    (T := outputs [4,16,96,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_78
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,32,64,128] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_78
theorem stepU18_78
    (child : ∀ k, Program k inputs (outputs [16,32,64,128]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,16,32,64,128])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,16,32,64,128]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 4) (([16,32,64,128] : List Mask).map q) ElimU18_78.sh ElimU18_78.coeff
    ElimU18_78.hin ElimU18_78.surj ElimU18_78.heq ElimU18_78.inv
    (T := outputs [4,16,32,64,128])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_79
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,64,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_79
theorem stepU18_79
    (child : ∀ k, Program k inputs (outputs [16,64,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,16,64,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,16,64,128,256]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 12) (([16,64,128,256] : List Mask).map q) ElimU18_79.sh ElimU18_79.coeff
    ElimU18_79.hin ElimU18_79.surj ElimU18_79.heq ElimU18_79.inv
    (T := outputs [12,16,64,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_80
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([32,80,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_80
theorem stepU18_80
    (child : ∀ k, Program k inputs (outputs [32,80,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,32,80,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,32,80,128,256]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 12) (([32,80,128,256] : List Mask).map q) ElimU18_80.sh ElimU18_80.coeff
    ElimU18_80.hin ElimU18_80.surj ElimU18_80.heq ElimU18_80.inv
    (T := outputs [12,32,80,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_81
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,96,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_81
theorem stepU18_81
    (child : ∀ k, Program k inputs (outputs [16,96,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,16,96,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,16,96,128,256]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 12) (([16,96,128,256] : List Mask).map q) ElimU18_81.sh ElimU18_81.coeff
    ElimU18_81.hin ElimU18_81.surj ElimU18_81.heq ElimU18_81.inv
    (T := outputs [12,16,96,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_83
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,64,160,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_83
theorem stepU18_83
    (child : ∀ k, Program k inputs (outputs [16,64,160,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,16,64,160,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,16,64,160,256]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 12) (([16,64,160,256] : List Mask).map q) ElimU18_83.sh ElimU18_83.coeff
    ElimU18_83.hin ElimU18_83.surj ElimU18_83.heq ElimU18_83.inv
    (T := outputs [12,16,64,160,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_84
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,32,64,128] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_84
theorem stepU18_84
    (child : ∀ k, Program k inputs (outputs [16,32,64,128]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,16,32,64,128])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,16,32,64,128]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 12) (([16,32,64,128] : List Mask).map q) ElimU18_84.sh ElimU18_84.coeff
    ElimU18_84.hin ElimU18_84.surj ElimU18_84.heq ElimU18_84.inv
    (T := outputs [12,16,32,64,128])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_86
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([32,88,136,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_86
theorem stepU18_86
    (child : ∀ k, Program k inputs (outputs [32,88,136,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,32,88,136,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,32,88,136,256]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 4) (([32,88,136,256] : List Mask).map q) ElimU18_86.sh ElimU18_86.coeff
    ElimU18_86.hin ElimU18_86.surj ElimU18_86.heq ElimU18_86.inv
    (T := outputs [4,32,88,136,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_89
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,104,128,264] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_89
theorem stepU18_89
    (child : ∀ k, Program k inputs (outputs [16,104,128,264]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,16,104,128,264])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,16,104,128,264]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 4) (([16,104,128,264] : List Mask).map q) ElimU18_89.sh ElimU18_89.coeff
    ElimU18_89.hin ElimU18_89.surj ElimU18_89.heq ElimU18_89.inv
    (T := outputs [4,16,104,128,264])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_90
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([8,112,128,272] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_90
theorem stepU18_90
    (child : ∀ k, Program k inputs (outputs [8,112,128,272]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,8,112,128,272])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,8,112,128,272]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 4) (([8,112,128,272] : List Mask).map q) ElimU18_90.sh ElimU18_90.coeff
    ElimU18_90.hin ElimU18_90.surj ElimU18_90.heq ElimU18_90.inv
    (T := outputs [4,8,112,128,272])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_139
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,32,64,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_139
theorem stepU18_139
    (child : ∀ k, Program k inputs (outputs [16,32,64,128,256]) → 13 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,16,32,64,128,256])) : 16 ≤ k := by
  have pp := program_decode_checked (dst := [4,16,32,64,128,256]) [1,2,4,8,16,32] (by decide) p
  have h := eliminate (q 4) (([16,32,64,128,256] : List Mask).map q) ElimU18_139.sh ElimU18_139.coeff
    ElimU18_139.hin ElimU18_139.surj ElimU18_139.heq ElimU18_139.inv
    (T := outputs [4,16,32,64,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_140
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,32,64,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_140
theorem stepU18_140
    (child : ∀ k, Program k inputs (outputs [16,32,64,128,256]) → 13 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,16,32,64,128,256])) : 16 ≤ k := by
  have pp := program_decode_checked (dst := [12,16,32,64,128,256]) [1,2,4,8,16,32] (by decide) p
  have h := eliminate (q 12) (([16,32,64,128,256] : List Mask).map q) ElimU18_140.sh ElimU18_140.coeff
    ElimU18_140.hin ElimU18_140.surj ElimU18_140.heq ElimU18_140.inv
    (T := outputs [12,16,32,64,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_141
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 20 (sh (x,t)) = PrivateVariables.target 3 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([8,32,80,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_141
theorem stepU18_141
    (child : ∀ k, Program k inputs (outputs [8,32,80,128,256]) → 13 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [8,20,32,68,128,256])) : 16 ≤ k := by
  have pp := program_decode_checked (dst := [20,8,32,80,128,256]) [2,1,4,10,16,32] (by decide) p
  have h := eliminate (q 20) (([8,32,80,128,256] : List Mask).map q) ElimU18_141.sh ElimU18_141.coeff
    ElimU18_141.hin ElimU18_141.surj ElimU18_141.heq ElimU18_141.inv
    (T := outputs [20,8,32,80,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_142
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([8,16,96,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_142
theorem stepU18_142
    (child : ∀ k, Program k inputs (outputs [8,16,96,128,256]) → 13 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,8,16,96,128,256])) : 16 ≤ k := by
  have pp := program_decode_checked (dst := [4,8,16,96,128,256]) [1,2,4,8,16,32] (by decide) p
  have h := eliminate (q 4) (([8,16,96,128,256] : List Mask).map q) ElimU18_142.sh ElimU18_142.coeff
    ElimU18_142.hin ElimU18_142.surj ElimU18_142.heq ElimU18_142.inv
    (T := outputs [4,8,16,96,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

namespace ElimU18_159
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if_u18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if_u18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([8,16,32,64,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if_u18] <;> simp
end ElimU18_159
theorem stepU18_159
    (child : ∀ k, Program k inputs (outputs [8,16,32,64,128,256]) → 14 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,8,16,32,64,128,256])) : 17 ≤ k := by
  have pp := program_decode_checked (dst := [4,8,16,32,64,128,256]) [1,2,4,8,16,32,64] (by decide) p
  have h := eliminate (q 4) (([8,16,32,64,128,256] : List Mask).map q) ElimU18_159.sh ElimU18_159.coeff
    ElimU18_159.hin ElimU18_159.surj ElimU18_159.heq ElimU18_159.inv
    (T := outputs [4,8,16,32,64,128,256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      exact List.mem_cons_of_mem _ hm) pp
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega

end BeyondStrassen.ThreeByThreeUnconditional18
