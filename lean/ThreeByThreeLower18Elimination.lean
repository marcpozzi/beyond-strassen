import ThreeByThreeLowerDecode
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
namespace BeyondStrassen.ThreeByThreeLower
open Restriction ThreeByThreeLowerCore
open PrivateVariables (Bits)
private theorem bne_comm18 (a b : Bool) : (a != b) = (b != a) := by cases a <;> cases b <;> rfl
local instance : Std.Commutative (fun (a b : Bool) => a != b) := ⟨bne_comm18⟩
private theorem bit_if18 (b : Bool) (v : BitVec 18) (i : Nat) :
    (if b then v else 0).getLsbD i = (b && v.getLsbD i) := by cases b <;> simp

namespace Elim18_1
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 8 else 0) ^^^ (if z.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.1 then 32 else 0) ^^^ (if z.2.2.2.2.1 then 64 else 0) ^^^ (if z.2.2.2.2.2.1 then 128 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 256 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 10,x.getLsbD 13,x.getLsbD 16,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=3),decide (i=4),decide (i=5),decide (i=6),decide (i=7),decide (i=8),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 1024 else 0) ^^^ (if b4 then 8192 else 0) ^^^ (if b5 then 65536 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 160 (sh (x,t)) = PrivateVariables.target 6 (q 160) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp at hf
end Elim18_1
theorem step18_1
    (child : ∀ k, Program k inputs (outputs []) → 0 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [160])) : 6 ≤ k := by
  have pp := program_decode_checked (dst := [160]) [1] (by decide) p
  have h := eliminate (q 160) (([] : List Mask).map q) Elim18_1.sh Elim18_1.coeff
    Elim18_1.hin Elim18_1.surj Elim18_1.heq Elim18_1.inv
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

namespace Elim18_4
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 128 else 0) ^^^ (if b2 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 80 (sh (x,t)) = PrivateVariables.target 3 (q 80) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([160] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_4
theorem step18_4
    (child : ∀ k, Program k inputs (outputs [160]) → 6 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [80,160])) : 9 ≤ k := by
  have pp := program_decode_checked (dst := [80,160]) [1,2] (by decide) p
  have h := eliminate (q 80) (([160] : List Mask).map q) Elim18_4.sh Elim18_4.coeff
    Elim18_4.hin Elim18_4.surj Elim18_4.heq Elim18_4.inv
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

namespace Elim18_5
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 512 else 0) ^^^ (if z.2.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 64 else 0) ^^^ (if b4 then 128 else 0) ^^^ (if b5 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 68 (sh (x,t)) = PrivateVariables.target 6 (q 68) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([160] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_5
theorem step18_5
    (child : ∀ k, Program k inputs (outputs [160]) → 6 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [68,160])) : 12 ≤ k := by
  have pp := program_decode_checked (dst := [68,160]) [1,2] (by decide) p
  have h := eliminate (q 68) (([160] : List Mask).map q) Elim18_5.sh Elim18_5.coeff
    Elim18_5.hin Elim18_5.surj Elim18_5.heq Elim18_5.inv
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

namespace Elim18_6
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 1024 else 0) ^^^ (if z.2.2.2.2.2.1 then 8192 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 65536 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 3,x.getLsbD 4,x.getLsbD 5,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=10),decide (i=13),decide (i=16),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 8 else 0) ^^^ (if b4 then 16 else 0) ^^^ (if b5 then 32 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 20 (sh (x,t)) = PrivateVariables.target 6 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([96] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_6
theorem step18_6
    (child : ∀ k, Program k inputs (outputs [96]) → 6 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,96])) : 12 ≤ k := by
  have pp := program_decode_checked (dst := [20,96]) [1,2] (by decide) p
  have h := eliminate (q 20) (([96] : List Mask).map q) Elim18_6.sh Elim18_6.coeff
    Elim18_6.hin Elim18_6.surj Elim18_6.heq Elim18_6.inv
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

namespace Elim18_8
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 128 else 0) ^^^ (if b2 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 64 (sh (x,t)) = PrivateVariables.target 3 (q 64) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_8
theorem step18_8
    (child : ∀ k, Program k inputs (outputs [128,256]) → 6 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [64,128,256])) : 9 ≤ k := by
  have pp := program_decode_checked (dst := [64,128,256]) [1,2,4] (by decide) p
  have h := eliminate (q 64) (([128,256] : List Mask).map q) Elim18_8.sh Elim18_8.coeff
    Elim18_8.hin Elim18_8.surj Elim18_8.heq Elim18_8.inv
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

namespace Elim18_13
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 2048 else 0) ^^^ (if z.2.2.1 then 16384 else 0) ^^^ (if z.2.2.2.1 then 131072 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 3,x.getLsbD 4,x.getLsbD 5,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=11),decide (i=14),decide (i=17),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 8 else 0) ^^^ (if b1 then 16 else 0) ^^^ (if b2 then 32 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 32 (sh (x,t)) = PrivateVariables.target 3 (q 32) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([80,128] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_13
theorem step18_13
    (child : ∀ k, Program k inputs (outputs [80,128]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [32,80,128])) : 12 ≤ k := by
  have pp := program_decode_checked (dst := [32,80,128]) [1,2,4] (by decide) p
  have h := eliminate (q 32) (([80,128] : List Mask).map q) Elim18_13.sh Elim18_13.coeff
    Elim18_13.hin Elim18_13.surj Elim18_13.heq Elim18_13.inv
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

namespace Elim18_15
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 512 else 0) ^^^ (if z.2.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 64 else 0) ^^^ (if b4 then 128 else 0) ^^^ (if b5 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 68 (sh (x,t)) = PrivateVariables.target 6 (q 68) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([160,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_15
theorem step18_15
    (child : ∀ k, Program k inputs (outputs [160,256]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [68,160,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [68,160,256]) [1,2,4] (by decide) p
  have h := eliminate (q 68) (([160,256] : List Mask).map q) Elim18_15.sh Elim18_15.coeff
    Elim18_15.hin Elim18_15.surj Elim18_15.heq Elim18_15.inv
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

namespace Elim18_16
def sh (z : X × Bits 9) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 8 else 0) ^^^ (if z.2.2.2.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32 else 0) ^^^ (if z.2.2.2.2.2.2.2.1 then 512 else 0) ^^^ (if z.2.2.2.2.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.2.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 9 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 10,x.getLsbD 13,x.getLsbD 16,x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 9 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=3),decide (i=4),decide (i=5),decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,b6,b7,b8,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 9, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 1024 else 0) ^^^ (if b4 then 8192 else 0) ^^^ (if b5 then 65536 else 0) ^^^ (if b6 then 64 else 0) ^^^ (if b7 then 128 else 0) ^^^ (if b8 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 9) : q 84 (sh (x,t)) = PrivateVariables.target 9 (q 84) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_16
theorem step18_16
    (child : ∀ k, Program k inputs (outputs [128,256]) → 6 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [84,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [84,128,256]) [1,2,4] (by decide) p
  have h := eliminate (q 84) (([128,256] : List Mask).map q) Elim18_16.sh Elim18_16.coeff
    Elim18_16.hin Elim18_16.surj Elim18_16.heq Elim18_16.inv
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

namespace Elim18_17
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 512 else 0) ^^^ (if z.2.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 64 else 0) ^^^ (if b4 then 128 else 0) ^^^ (if b5 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 84 (sh (x,t)) = PrivateVariables.target 6 (q 84) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([160,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_17
theorem step18_17
    (child : ∀ k, Program k inputs (outputs [160,256]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [84,160,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [84,160,256]) [1,2,4] (by decide) p
  have h := eliminate (q 84) (([160,256] : List Mask).map q) Elim18_17.sh Elim18_17.coeff
    Elim18_17.hin Elim18_17.surj Elim18_17.heq Elim18_17.inv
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

namespace Elim18_18
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 1024 else 0) ^^^ (if z.2.2.2.2.2.1 then 8192 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 65536 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 3,x.getLsbD 4,x.getLsbD 5,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=10),decide (i=13),decide (i=16),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 8 else 0) ^^^ (if b4 then 16 else 0) ^^^ (if b5 then 32 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 20 (sh (x,t)) = PrivateVariables.target 6 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([96,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_18
theorem step18_18
    (child : ∀ k, Program k inputs (outputs [96,256]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,96,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [20,96,256]) [1,2,4] (by decide) p
  have h := eliminate (q 20) (([96,256] : List Mask).map q) Elim18_18.sh Elim18_18.coeff
    Elim18_18.hin Elim18_18.surj Elim18_18.heq Elim18_18.inv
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

namespace Elim18_19
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 512 else 0) ^^^ (if z.2.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 64 else 0) ^^^ (if b4 then 128 else 0) ^^^ (if b5 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 68 (sh (x,t)) = PrivateVariables.target 6 (q 68) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,160] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_19
theorem step18_19
    (child : ∀ k, Program k inputs (outputs [16,160]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [16,68,160])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [68,16,160]) [2,1,4] (by decide) p
  have h := eliminate (q 68) (([16,160] : List Mask).map q) Elim18_19.sh Elim18_19.coeff
    Elim18_19.hin Elim18_19.surj Elim18_19.heq Elim18_19.inv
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

namespace Elim18_21
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 128 else 0) ^^^ (if b2 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 96 (sh (x,t)) = PrivateVariables.target 3 (q 96) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([132,272] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_21
theorem step18_21
    (child : ∀ k, Program k inputs (outputs [132,272]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [96,132,272])) : 12 ≤ k := by
  have pp := program_decode_checked (dst := [96,132,272]) [1,2,4] (by decide) p
  have h := eliminate (q 96) (([132,272] : List Mask).map q) Elim18_21.sh Elim18_21.coeff
    Elim18_21.hin Elim18_21.surj Elim18_21.heq Elim18_21.inv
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

namespace Elim18_22
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([80,160] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_22
theorem step18_22
    (child : ∀ k, Program k inputs (outputs [80,160]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,80,160])) : 12 ≤ k := by
  have pp := program_decode_checked (dst := [12,80,160]) [1,2,4] (by decide) p
  have h := eliminate (q 12) (([80,160] : List Mask).map q) Elim18_22.sh Elim18_22.coeff
    Elim18_22.hin Elim18_22.surj Elim18_22.heq Elim18_22.inv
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

namespace Elim18_30
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 8 else 0) ^^^ (if z.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.1 then 32 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=3),decide (i=4),decide (i=5),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 32 (sh (x,t)) = PrivateVariables.target 3 (q 32) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([64,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_30
theorem step18_30
    (child : ∀ k, Program k inputs (outputs [64,128,256]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [32,64,128,256])) : 12 ≤ k := by
  have pp := program_decode_checked (dst := [32,64,128,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 32) (([64,128,256] : List Mask).map q) Elim18_30.sh Elim18_30.coeff
    Elim18_30.hin Elim18_30.surj Elim18_30.heq Elim18_30.inv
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

namespace Elim18_37
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 8 else 0) ^^^ (if z.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.1 then 32 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=3),decide (i=4),decide (i=5),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 32 (sh (x,t)) = PrivateVariables.target 3 (q 32) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([68,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_37
theorem step18_37
    (child : ∀ k, Program k inputs (outputs [68,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [32,68,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [32,68,128,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 32) (([68,128,256] : List Mask).map q) Elim18_37.sh Elim18_37.coeff
    Elim18_37.hin Elim18_37.surj Elim18_37.heq Elim18_37.inv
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

namespace Elim18_38
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 8 else 0) ^^^ (if z.2.2.2.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 10,x.getLsbD 13,x.getLsbD 16,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=3),decide (i=4),decide (i=5),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 1024 else 0) ^^^ (if b4 then 8192 else 0) ^^^ (if b5 then 65536 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 20 (sh (x,t)) = PrivateVariables.target 6 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([64,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_38
theorem step18_38
    (child : ∀ k, Program k inputs (outputs [64,128,256]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,64,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [20,64,128,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 20) (([64,128,256] : List Mask).map q) Elim18_38.sh Elim18_38.coeff
    Elim18_38.hin Elim18_38.surj Elim18_38.heq Elim18_38.inv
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

namespace Elim18_40
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 20 (sh (x,t)) = PrivateVariables.target 3 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([96,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_40
theorem step18_40
    (child : ∀ k, Program k inputs (outputs [96,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,96,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [20,96,128,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 20) (([96,128,256] : List Mask).map q) Elim18_40.sh Elim18_40.coeff
    Elim18_40.hin Elim18_40.surj Elim18_40.heq Elim18_40.inv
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

namespace Elim18_41
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 1024 else 0) ^^^ (if z.2.2.2.2.2.1 then 8192 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 65536 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 3,x.getLsbD 4,x.getLsbD 5,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=10),decide (i=13),decide (i=16),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 8 else 0) ^^^ (if b4 then 16 else 0) ^^^ (if b5 then 32 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 20 (sh (x,t)) = PrivateVariables.target 6 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([32,64,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_41
theorem step18_41
    (child : ∀ k, Program k inputs (outputs [32,64,256]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,32,64,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [20,32,64,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 20) (([32,64,256] : List Mask).map q) Elim18_41.sh Elim18_41.coeff
    Elim18_41.hin Elim18_41.surj Elim18_41.heq Elim18_41.inv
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

namespace Elim18_42
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 20 (sh (x,t)) = PrivateVariables.target 3 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([64,160,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_42
theorem step18_42
    (child : ∀ k, Program k inputs (outputs [64,160,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,64,160,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [20,64,160,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 20) (([64,160,256] : List Mask).map q) Elim18_42.sh Elim18_42.coeff
    Elim18_42.hin Elim18_42.surj Elim18_42.heq Elim18_42.inv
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

namespace Elim18_43
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 128 else 0) ^^^ (if b2 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 64 (sh (x,t)) = PrivateVariables.target 3 (q 64) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([20,32,128] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_43
theorem step18_43
    (child : ∀ k, Program k inputs (outputs [20,32,128]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,32,64,128])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [64,20,32,128]) [4,1,2,8] (by decide) p
  have h := eliminate (q 64) (([20,32,128] : List Mask).map q) Elim18_43.sh Elim18_43.coeff
    Elim18_43.hin Elim18_43.surj Elim18_43.heq Elim18_43.inv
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

namespace Elim18_44
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 8 else 0) ^^^ (if z.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.1 then 32 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 10,x.getLsbD 13,x.getLsbD 16,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=3),decide (i=4),decide (i=5),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 1024 else 0) ^^^ (if b1 then 8192 else 0) ^^^ (if b2 then 65536 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 20 (sh (x,t)) = PrivateVariables.target 3 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([68,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_44
theorem step18_44
    (child : ∀ k, Program k inputs (outputs [68,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,68,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [20,68,128,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 20) (([68,128,256] : List Mask).map q) Elim18_44.sh Elim18_44.coeff
    Elim18_44.hin Elim18_44.surj Elim18_44.heq Elim18_44.inv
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

namespace Elim18_45
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 8 else 0) ^^^ (if z.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.1 then 32 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 10,x.getLsbD 13,x.getLsbD 16,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=3),decide (i=4),decide (i=5),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 1024 else 0) ^^^ (if b1 then 8192 else 0) ^^^ (if b2 then 65536 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 16 (sh (x,t)) = PrivateVariables.target 3 (q 16) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([64,132,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_45
theorem step18_45
    (child : ∀ k, Program k inputs (outputs [64,132,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [16,64,132,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [16,64,132,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 16) (([64,132,256] : List Mask).map q) Elim18_45.sh Elim18_45.coeff
    Elim18_45.hin Elim18_45.surj Elim18_45.heq Elim18_45.inv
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

namespace Elim18_47
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 128 else 0) ^^^ (if b2 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 68 (sh (x,t)) = PrivateVariables.target 3 (q 68) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([20,32,128] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_47
theorem step18_47
    (child : ∀ k, Program k inputs (outputs [20,32,128]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,32,68,128])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [68,20,32,128]) [4,1,2,8] (by decide) p
  have h := eliminate (q 68) (([20,32,128] : List Mask).map q) Elim18_47.sh Elim18_47.coeff
    Elim18_47.hin Elim18_47.surj Elim18_47.heq Elim18_47.inv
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

namespace Elim18_49
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([96,128,272] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_49
theorem step18_49
    (child : ∀ k, Program k inputs (outputs [96,128,272]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,96,128,272])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,96,128,272]) [1,2,4,8] (by decide) p
  have h := eliminate (q 4) (([96,128,272] : List Mask).map q) Elim18_49.sh Elim18_49.coeff
    Elim18_49.hin Elim18_49.surj Elim18_49.heq Elim18_49.inv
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

namespace Elim18_50
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,96,384] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_50
theorem step18_50
    (child : ∀ k, Program k inputs (outputs [16,96,384]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,16,96,384])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,16,96,384]) [1,2,4,8] (by decide) p
  have h := eliminate (q 4) (([16,96,384] : List Mask).map q) Elim18_50.sh Elim18_50.coeff
    Elim18_50.hin Elim18_50.surj Elim18_50.heq Elim18_50.inv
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

namespace Elim18_51
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,64,160] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_51
theorem step18_51
    (child : ∀ k, Program k inputs (outputs [16,64,160]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,16,64,160])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,16,64,160]) [1,2,4,8] (by decide) p
  have h := eliminate (q 4) (([16,64,160] : List Mask).map q) Elim18_51.sh Elim18_51.coeff
    Elim18_51.hin Elim18_51.surj Elim18_51.heq Elim18_51.inv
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

namespace Elim18_52
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([80,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_52
theorem step18_52
    (child : ∀ k, Program k inputs (outputs [80,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,80,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,80,128,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 12) (([80,128,256] : List Mask).map q) Elim18_52.sh Elim18_52.coeff
    Elim18_52.hin Elim18_52.surj Elim18_52.heq Elim18_52.inv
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

namespace Elim18_54
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([64,128,272] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_54
theorem step18_54
    (child : ∀ k, Program k inputs (outputs [64,128,272]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,64,128,272])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,64,128,272]) [1,2,4,8] (by decide) p
  have h := eliminate (q 12) (([64,128,272] : List Mask).map q) Elim18_54.sh Elim18_54.coeff
    Elim18_54.hin Elim18_54.surj Elim18_54.heq Elim18_54.inv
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

namespace Elim18_55
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([80,160,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_55
theorem step18_55
    (child : ∀ k, Program k inputs (outputs [80,160,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,80,160,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,80,160,256]) [1,2,4,8] (by decide) p
  have h := eliminate (q 12) (([80,160,256] : List Mask).map q) Elim18_55.sh Elim18_55.coeff
    Elim18_55.hin Elim18_55.surj Elim18_55.heq Elim18_55.inv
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

namespace Elim18_57
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([32,80,128] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_57
theorem step18_57
    (child : ∀ k, Program k inputs (outputs [32,80,128]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,32,80,128])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,32,80,128]) [1,2,4,8] (by decide) p
  have h := eliminate (q 12) (([32,80,128] : List Mask).map q) Elim18_57.sh Elim18_57.coeff
    Elim18_57.hin Elim18_57.surj Elim18_57.heq Elim18_57.inv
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

namespace Elim18_59
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,96,128] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_59
theorem step18_59
    (child : ∀ k, Program k inputs (outputs [16,96,128]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,16,96,128])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,16,96,128]) [1,2,4,8] (by decide) p
  have h := eliminate (q 12) (([16,96,128] : List Mask).map q) Elim18_59.sh Elim18_59.coeff
    Elim18_59.hin Elim18_59.surj Elim18_59.heq Elim18_59.inv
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

namespace Elim18_61
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,64,160] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_61
theorem step18_61
    (child : ∀ k, Program k inputs (outputs [16,64,160]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,16,64,160])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,16,64,160]) [1,2,4,8] (by decide) p
  have h := eliminate (q 12) (([16,64,160] : List Mask).map q) Elim18_61.sh Elim18_61.coeff
    Elim18_61.hin Elim18_61.surj Elim18_61.heq Elim18_61.inv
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

namespace Elim18_63
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 28 (sh (x,t)) = PrivateVariables.target 3 (q 28) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([88,160,264] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_63
theorem step18_63
    (child : ∀ k, Program k inputs (outputs [88,160,264]) → 10 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [28,68,160,264])) : 13 ≤ k := by
  have pp := program_decode_checked (dst := [28,88,160,264]) [1,3,4,8] (by decide) p
  have h := eliminate (q 28) (([88,160,264] : List Mask).map q) Elim18_63.sh Elim18_63.coeff
    Elim18_63.hin Elim18_63.surj Elim18_63.heq Elim18_63.inv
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

namespace Elim18_73
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 20 (sh (x,t)) = PrivateVariables.target 3 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([32,64,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_73
theorem step18_73
    (child : ∀ k, Program k inputs (outputs [32,64,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [20,32,64,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [20,32,64,128,256]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 20) (([32,64,128,256] : List Mask).map q) Elim18_73.sh Elim18_73.coeff
    Elim18_73.hin Elim18_73.surj Elim18_73.heq Elim18_73.inv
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

namespace Elim18_74
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0) ^^^ (if z.2.2.2.2.1 then 512 else 0) ^^^ (if z.2.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 64 else 0) ^^^ (if b4 then 128 else 0) ^^^ (if b5 then 256 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 6) : q 68 (sh (x,t)) = PrivateVariables.target 6 (q 68) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,32,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_74
theorem step18_74
    (child : ∀ k, Program k inputs (outputs [16,32,128,256]) → 10 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [16,32,68,128,256])) : 16 ≤ k := by
  have pp := program_decode_checked (dst := [68,16,32,128,256]) [4,1,2,8,16] (by decide) p
  have h := eliminate (q 68) (([16,32,128,256] : List Mask).map q) Elim18_74.sh Elim18_74.coeff
    Elim18_74.hin Elim18_74.surj Elim18_74.heq Elim18_74.inv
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

namespace Elim18_76
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,96,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_76
theorem step18_76
    (child : ∀ k, Program k inputs (outputs [16,96,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,16,96,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,16,96,128,256]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 4) (([16,96,128,256] : List Mask).map q) Elim18_76.sh Elim18_76.coeff
    Elim18_76.hin Elim18_76.surj Elim18_76.heq Elim18_76.inv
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

namespace Elim18_77
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,32,64,128] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_77
theorem step18_77
    (child : ∀ k, Program k inputs (outputs [16,32,64,128]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,16,32,64,128])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,16,32,64,128]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 4) (([16,32,64,128] : List Mask).map q) Elim18_77.sh Elim18_77.coeff
    Elim18_77.hin Elim18_77.surj Elim18_77.heq Elim18_77.inv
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

namespace Elim18_78
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,64,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_78
theorem step18_78
    (child : ∀ k, Program k inputs (outputs [16,64,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,16,64,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,16,64,128,256]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 12) (([16,64,128,256] : List Mask).map q) Elim18_78.sh Elim18_78.coeff
    Elim18_78.hin Elim18_78.surj Elim18_78.heq Elim18_78.inv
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

namespace Elim18_79
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([32,80,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_79
theorem step18_79
    (child : ∀ k, Program k inputs (outputs [32,80,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,32,80,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,32,80,128,256]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 12) (([32,80,128,256] : List Mask).map q) Elim18_79.sh Elim18_79.coeff
    Elim18_79.hin Elim18_79.surj Elim18_79.heq Elim18_79.inv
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

namespace Elim18_80
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,96,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_80
theorem step18_80
    (child : ∀ k, Program k inputs (outputs [16,96,128,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,16,96,128,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,16,96,128,256]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 12) (([16,96,128,256] : List Mask).map q) Elim18_80.sh Elim18_80.coeff
    Elim18_80.hin Elim18_80.surj Elim18_80.heq Elim18_80.inv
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

namespace Elim18_82
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,64,160,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_82
theorem step18_82
    (child : ∀ k, Program k inputs (outputs [16,64,160,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,16,64,160,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,16,64,160,256]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 12) (([16,64,160,256] : List Mask).map q) Elim18_82.sh Elim18_82.coeff
    Elim18_82.hin Elim18_82.surj Elim18_82.heq Elim18_82.inv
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

namespace Elim18_83
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,32,64,128] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_83
theorem step18_83
    (child : ∀ k, Program k inputs (outputs [16,32,64,128]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,16,32,64,128])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [12,16,32,64,128]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 12) (([16,32,64,128] : List Mask).map q) Elim18_83.sh Elim18_83.coeff
    Elim18_83.hin Elim18_83.surj Elim18_83.heq Elim18_83.inv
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

namespace Elim18_85
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([32,88,136,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_85
theorem step18_85
    (child : ∀ k, Program k inputs (outputs [32,88,136,256]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,32,88,136,256])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,32,88,136,256]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 4) (([32,88,136,256] : List Mask).map q) Elim18_85.sh Elim18_85.coeff
    Elim18_85.hin Elim18_85.surj Elim18_85.heq Elim18_85.inv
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

namespace Elim18_88
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,104,128,264] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_88
theorem step18_88
    (child : ∀ k, Program k inputs (outputs [16,104,128,264]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,16,104,128,264])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,16,104,128,264]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 4) (([16,104,128,264] : List Mask).map q) Elim18_88.sh Elim18_88.coeff
    Elim18_88.hin Elim18_88.surj Elim18_88.heq Elim18_88.inv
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

namespace Elim18_89
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([8,112,128,272] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_89
theorem step18_89
    (child : ∀ k, Program k inputs (outputs [8,112,128,272]) → 12 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,8,112,128,272])) : 15 ≤ k := by
  have pp := program_decode_checked (dst := [4,8,112,128,272]) [1,2,4,8,16] (by decide) p
  have h := eliminate (q 4) (([8,112,128,272] : List Mask).map q) Elim18_89.sh Elim18_89.coeff
    Elim18_89.hin Elim18_89.surj Elim18_89.heq Elim18_89.inv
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

namespace Elim18_138
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,32,64,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_138
theorem step18_138
    (child : ∀ k, Program k inputs (outputs [16,32,64,128,256]) → 13 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,16,32,64,128,256])) : 16 ≤ k := by
  have pp := program_decode_checked (dst := [4,16,32,64,128,256]) [1,2,4,8,16,32] (by decide) p
  have h := eliminate (q 4) (([16,32,64,128,256] : List Mask).map q) Elim18_138.sh Elim18_138.coeff
    Elim18_138.hin Elim18_138.surj Elim18_138.heq Elim18_138.inv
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

namespace Elim18_139
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 12 (sh (x,t)) = PrivateVariables.target 3 (q 12) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16,32,64,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_139
theorem step18_139
    (child : ∀ k, Program k inputs (outputs [16,32,64,128,256]) → 13 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [12,16,32,64,128,256])) : 16 ≤ k := by
  have pp := program_decode_checked (dst := [12,16,32,64,128,256]) [1,2,4,8,16,32] (by decide) p
  have h := eliminate (q 12) (([16,32,64,128,256] : List Mask).map q) Elim18_139.sh Elim18_139.coeff
    Elim18_139.hin Elim18_139.surj Elim18_139.heq Elim18_139.inv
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

namespace Elim18_140
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 20 (sh (x,t)) = PrivateVariables.target 3 (q 20) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([8,32,80,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_140
theorem step18_140
    (child : ∀ k, Program k inputs (outputs [8,32,80,128,256]) → 13 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [8,20,32,68,128,256])) : 16 ≤ k := by
  have pp := program_decode_checked (dst := [20,8,32,80,128,256]) [2,1,4,10,16,32] (by decide) p
  have h := eliminate (q 20) (([8,32,80,128,256] : List Mask).map q) Elim18_140.sh Elim18_140.coeff
    Elim18_140.hin Elim18_140.surj Elim18_140.heq Elim18_140.inv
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

namespace Elim18_141
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([8,16,96,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_141
theorem step18_141
    (child : ∀ k, Program k inputs (outputs [8,16,96,128,256]) → 13 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,8,16,96,128,256])) : 16 ≤ k := by
  have pp := program_decode_checked (dst := [4,8,16,96,128,256]) [1,2,4,8,16,32] (by decide) p
  have h := eliminate (q 4) (([8,16,96,128,256] : List Mask).map q) Elim18_141.sh Elim18_141.coeff
    Elim18_141.hin Elim18_141.surj Elim18_141.heq Elim18_141.inv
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

namespace Elim18_158
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1 else 0) ^^^ (if z.2.2.1 then 2 else 0) ^^^ (if z.2.2.2.1 then 4 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=0),decide (i=1),decide (i=2),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input,BitVec.getLsbD_xor,bit_if18] <;> simp
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  simp only [coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
private theorem heq (x : X) (t : Bits 3) : q 4 (sh (x,t)) = PrivateVariables.target 3 (q 4) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  simp only [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff,BitVec.getLsbD_xor,bit_if18]
  all_goals simp
  all_goals
    simp only [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_comm, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([8,16,32,64,128,256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    simp only [q,qAux,port,sh,BitVec.getLsbD_xor,bit_if18] <;> simp
end Elim18_158
theorem step18_158
    (child : ∀ k, Program k inputs (outputs [8,16,32,64,128,256]) → 14 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [4,8,16,32,64,128,256])) : 17 ≤ k := by
  have pp := program_decode_checked (dst := [4,8,16,32,64,128,256]) [1,2,4,8,16,32,64] (by decide) p
  have h := eliminate (q 4) (([8,16,32,64,128,256] : List Mask).map q) Elim18_158.sh Elim18_158.coeff
    Elim18_158.hin Elim18_158.surj Elim18_158.heq Elim18_158.inv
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

end BeyondStrassen.ThreeByThreeLower
