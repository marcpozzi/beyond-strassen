import ThreeByThreeLowerModel
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
namespace BeyondStrassen.ThreeByThreeLower
open Restriction ThreeByThreeLowerCore
open PrivateVariables (Bits)
private theorem and_neg_id (a b : Bool) : (a && !b) = xor a (a && b) := by cases a <;> cases b <;> rfl
private theorem neg_and_id (a b : Bool) : (!a && b) = xor b (a && b) := by cases a <;> cases b <;> rfl
private theorem bx_comm (a b : Bool) : (a != b) = (b != a) := by cases a <;> cases b <;> rfl
local instance : Std.Commutative (fun (a b : Bool) => a != b) := ⟨bx_comm⟩

namespace Elim1
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 64 else 0) ^^^ (if z.2.2.1 then 128 else 0) ^^^ (if z.2.2.2.1 then 256 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=6),decide (i=7),decide (i=8),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases b0 <;> cases b1 <;> cases b2 <;> simp [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input]
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  cases b0 <;> cases b1 <;> cases b2 <;> rfl
private theorem heq (x : X) (t : Bits 3) : q 256 (sh (x,t)) = PrivateVariables.target 3 (q 256) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  cases b0 <;> cases b1 <;> cases b2 <;>
    simp [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff]
  all_goals
    simp only [and_neg_id, neg_and_id, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp at hf
end Elim1
theorem step1
    (child : ∀ k, Program k inputs (outputs []) → 0 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [256])) : 3 ≤ k := by
  have h := eliminate (q 256) (([] : List Mask).map q) Elim1.sh Elim1.coeff
    Elim1.hin Elim1.surj Elim1.heq Elim1.inv
    (T := outputs [256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      simp at hm) p
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega
#print axioms step1

namespace Elim2
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1024 else 0) ^^^ (if z.2.2.1 then 8192 else 0) ^^^ (if z.2.2.2.1 then 65536 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=10),decide (i=13),decide (i=16),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases b0 <;> cases b1 <;> cases b2 <;> simp [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input]
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 128 else 0) ^^^ (if b2 then 256 else 0), ?_⟩
  cases b0 <;> cases b1 <;> cases b2 <;> rfl
private theorem heq (x : X) (t : Bits 3) : q 128 (sh (x,t)) = PrivateVariables.target 3 (q 128) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  cases b0 <;> cases b1 <;> cases b2 <;>
    simp [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff]
  all_goals
    simp only [and_neg_id, neg_and_id, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    cases b0 <;> cases b1 <;> cases b2 <;> simp [q,qAux,port,sh]
end Elim2
theorem step2
    (child : ∀ k, Program k inputs (outputs [256]) → 3 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [128, 256])) : 6 ≤ k := by
  have h := eliminate (q 128) (([256] : List Mask).map q) Elim2.sh Elim2.coeff
    Elim2.hin Elim2.surj Elim2.heq Elim2.inv
    (T := outputs [128, 256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with rfl <;> simp) p
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega
#print axioms step2

namespace Elim3
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 8 else 0) ^^^ (if z.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.1 then 32 else 0) ^^^ (if z.2.2.2.2.1 then 1024 else 0) ^^^ (if z.2.2.2.2.2.1 then 8192 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 65536 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=3),decide (i=4),decide (i=5),decide (i=10),decide (i=13),decide (i=16),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input]
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 64 else 0) ^^^ (if b4 then 128 else 0) ^^^ (if b5 then 256 else 0), ?_⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
private theorem heq (x : X) (t : Bits 6) : q 160 (sh (x,t)) = PrivateVariables.target 6 (q 160) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff]
  all_goals
    simp only [and_neg_id, neg_and_id, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp [q,qAux,port,sh]
end Elim3
theorem step3
    (child : ∀ k, Program k inputs (outputs [256]) → 3 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [160, 256])) : 9 ≤ k := by
  have h := eliminate (q 160) (([256] : List Mask).map q) Elim3.sh Elim3.coeff
    Elim3.hin Elim3.surj Elim3.heq Elim3.inv
    (T := outputs [160, 256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with rfl <;> simp) p
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega
#print axioms step3

namespace Elim4
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 8 else 0) ^^^ (if z.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.1 then 32 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=3),decide (i=4),decide (i=5),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases b0 <;> cases b1 <;> cases b2 <;> simp [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input]
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0), ?_⟩
  cases b0 <;> cases b1 <;> cases b2 <;> rfl
private theorem heq (x : X) (t : Bits 3) : q 32 (sh (x,t)) = PrivateVariables.target 3 (q 32) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  cases b0 <;> cases b1 <;> cases b2 <;>
    simp [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff]
  all_goals
    simp only [and_neg_id, neg_and_id, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([128, 256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    cases b0 <;> cases b1 <;> cases b2 <;> simp [q,qAux,port,sh]
end Elim4
theorem step4
    (child : ∀ k, Program k inputs (outputs [128, 256]) → 6 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [32, 128, 256])) : 9 ≤ k := by
  have h := eliminate (q 32) (([128, 256] : List Mask).map q) Elim4.sh Elim4.coeff
    Elim4.hin Elim4.surj Elim4.heq Elim4.inv
    (T := outputs [32, 128, 256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with rfl|rfl <;> simp) p
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega
#print axioms step4

namespace Elim5
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 8 else 0) ^^^ (if z.2.2.1 then 16 else 0) ^^^ (if z.2.2.2.1 then 32 else 0) ^^^ (if z.2.2.2.2.1 then 512 else 0) ^^^ (if z.2.2.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 11,x.getLsbD 14,x.getLsbD 17,x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=3),decide (i=4),decide (i=5),decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input]
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 2048 else 0) ^^^ (if b1 then 16384 else 0) ^^^ (if b2 then 131072 else 0) ^^^ (if b3 then 64 else 0) ^^^ (if b4 then 128 else 0) ^^^ (if b5 then 256 else 0), ?_⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
private theorem heq (x : X) (t : Bits 6) : q 96 (sh (x,t)) = PrivateVariables.target 6 (q 96) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff]
  all_goals
    simp only [and_neg_id, neg_and_id, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([128, 256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp [q,qAux,port,sh]
end Elim5
theorem step5
    (child : ∀ k, Program k inputs (outputs [128, 256]) → 6 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [96, 128, 256])) : 12 ≤ k := by
  have h := eliminate (q 96) (([128, 256] : List Mask).map q) Elim5.sh Elim5.coeff
    Elim5.hin Elim5.surj Elim5.heq Elim5.inv
    (T := outputs [96, 128, 256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with rfl|rfl <;> simp) p
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega
#print axioms step5

namespace Elim7
def sh (z : X × Bits 6) : X := z.1 ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 1024 else 0) ^^^ (if z.2.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.2.1 then 8192 else 0) ^^^ (if z.2.2.2.2.2.1 then 32768 else 0) ^^^ (if z.2.2.2.2.2.2.1 then 65536 else 0)
def coeff (x : X) : Bits 6 := (x.getLsbD 6,x.getLsbD 3,x.getLsbD 7,x.getLsbD 4,x.getLsbD 8,x.getLsbD 5,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 6 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=9),decide (i=10),decide (i=12),decide (i=13),decide (i=15),decide (i=16),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,b3,b4,b5,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input]
private theorem surj : ∀ t : Bits 6, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 8 else 0) ^^^ (if b2 then 128 else 0) ^^^ (if b3 then 16 else 0) ^^^ (if b4 then 256 else 0) ^^^ (if b5 then 32 else 0), ?_⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
private theorem heq (x : X) (t : Bits 6) : q 80 (sh (x,t)) = PrivateVariables.target 6 (q 80) coeff x t := by
  rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff]
  all_goals
    simp only [and_neg_id, neg_and_id, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([32, 256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,b3,b4,b5,⟨⟩⟩ <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp [q,qAux,port,sh]
end Elim7
theorem step7
    (child : ∀ k, Program k inputs (outputs [32, 256]) → 6 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [32, 80, 256])) : 12 ≤ k := by
  have h := eliminate (q 80) (([32, 256] : List Mask).map q) Elim7.sh Elim7.coeff
    Elim7.hin Elim7.surj Elim7.heq Elim7.inv
    (T := outputs [32, 80, 256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with rfl|rfl <;> simp) p
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega
#print axioms step7

namespace Elim8
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases b0 <;> cases b1 <;> cases b2 <;> simp [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input]
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 128 else 0) ^^^ (if b2 then 256 else 0), ?_⟩
  cases b0 <;> cases b1 <;> cases b2 <;> rfl
private theorem heq (x : X) (t : Bits 3) : q 80 (sh (x,t)) = PrivateVariables.target 3 (q 80) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  cases b0 <;> cases b1 <;> cases b2 <;>
    simp [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff]
  all_goals
    simp only [and_neg_id, neg_and_id, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([160, 256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    cases b0 <;> cases b1 <;> cases b2 <;> simp [q,qAux,port,sh]
end Elim8
theorem step8
    (child : ∀ k, Program k inputs (outputs [160, 256]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [80, 160, 256])) : 12 ≤ k := by
  have h := eliminate (q 80) (([160, 256] : List Mask).map q) Elim8.sh Elim8.coeff
    Elim8.hin Elim8.surj Elim8.heq Elim8.inv
    (T := outputs [80, 160, 256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with rfl|rfl <;> simp) p
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega
#print axioms step8

namespace Elim11
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 1024 else 0) ^^^ (if z.2.2.1 then 8192 else 0) ^^^ (if z.2.2.2.1 then 65536 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 3,x.getLsbD 4,x.getLsbD 5,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=10),decide (i=13),decide (i=16),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases b0 <;> cases b1 <;> cases b2 <;> simp [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input]
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 8 else 0) ^^^ (if b1 then 16 else 0) ^^^ (if b2 then 32 else 0), ?_⟩
  cases b0 <;> cases b1 <;> cases b2 <;> rfl
private theorem heq (x : X) (t : Bits 3) : q 16 (sh (x,t)) = PrivateVariables.target 3 (q 16) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  cases b0 <;> cases b1 <;> cases b2 <;>
    simp [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff]
  all_goals
    simp only [and_neg_id, neg_and_id, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([32, 64, 256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    cases b0 <;> cases b1 <;> cases b2 <;> simp [q,qAux,port,sh]
end Elim11
theorem step11
    (child : ∀ k, Program k inputs (outputs [32, 64, 256]) → 9 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [16, 32, 64, 256])) : 12 ≤ k := by
  have h := eliminate (q 16) (([32, 64, 256] : List Mask).map q) Elim11.sh Elim11.coeff
    Elim11.hin Elim11.surj Elim11.heq Elim11.inv
    (T := outputs [16, 32, 64, 256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with rfl|rfl|rfl <;> simp) p
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega
#print axioms step11

namespace Elim15
def sh (z : X × Bits 3) : X := z.1 ^^^ (if z.2.1 then 512 else 0) ^^^ (if z.2.2.1 then 4096 else 0) ^^^ (if z.2.2.2.1 then 32768 else 0)
def coeff (x : X) : Bits 3 := (x.getLsbD 6,x.getLsbD 7,x.getLsbD 8,())
private theorem hin : ∀ f, inputs f → PrivateVariables.Aff (PrivateVariables.Mixed 3 inputs) (pull sh f) := by
  rintro f ⟨i,hi,rfl⟩
  apply PrivateVariables.Aff.signal
  refine ⟨input i, (decide (i=9),decide (i=12),decide (i=15),()), .signal ⟨i,hi,rfl⟩, ?_⟩
  funext ⟨x,b0,b1,b2,⟨⟩⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases b0 <;> cases b1 <;> cases b2 <;> simp [pull,sh,PrivateVariables.mix,PrivateVariables.dot,input]
private theorem surj : ∀ t : Bits 3, ∃ x : X, coeff x = t := by
  rintro ⟨b0,b1,b2,⟨⟩⟩
  refine ⟨(if b0 then 64 else 0) ^^^ (if b1 then 128 else 0) ^^^ (if b2 then 256 else 0), ?_⟩
  cases b0 <;> cases b1 <;> cases b2 <;> rfl
private theorem heq (x : X) (t : Bits 3) : q 64 (sh (x,t)) = PrivateVariables.target 3 (q 64) coeff x t := by
  rcases t with ⟨b0,b1,b2,⟨⟩⟩
  cases b0 <;> cases b1 <;> cases b2 <;>
    simp [q,qAux,port,sh,PrivateVariables.target,PrivateVariables.dot,coeff]
  all_goals
    simp only [and_neg_id, neg_and_id, Bool.xor]
    ac_rfl
private theorem inv : ∀ f ∈ ([16, 32, 128, 256] : List Mask).map q, ∀ x t, f (sh (x,t)) = f x := by
  intro f hf x t
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    rcases t with ⟨b0,b1,b2,⟨⟩⟩ <;>
    cases b0 <;> cases b1 <;> cases b2 <;> simp [q,qAux,port,sh]
end Elim15
theorem step15
    (child : ∀ k, Program k inputs (outputs [16, 32, 128, 256]) → 10 ≤ k)
    {k : Nat} (p : Program k inputs (outputs [16, 32, 64, 128, 256])) : 13 ≤ k := by
  have h := eliminate (q 64) (([16, 32, 128, 256] : List Mask).map q) Elim15.sh Elim15.coeff
    Elim15.hin Elim15.surj Elim15.heq Elim15.inv
    (T := outputs [16, 32, 64, 128, 256])
    (Aff.base _ (by simp [outputs,Out]))
    (by
      intro f hf
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hf
      apply Aff.base
      apply List.mem_map.mpr
      refine ⟨m,?_,rfl⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl <;> simp) p
  obtain ⟨r,hr,pr⟩ := h
  have hb := child r pr
  omega
#print axioms step15

end BeyondStrassen.ThreeByThreeLower
