import ThreeByThreeLowerCore
set_option maxHeartbeats 5000000
namespace BeyondStrassen.ThreeByThreeLower
open Restriction ThreeByThreeLowerCore
abbrev X := BitVec 18
abbrev Mask := BitVec 9
def input (i : Nat) (x : X) : Bool := x.getLsbD i
def inputs : Family X := fun f => ∃ i, i < 18 ∧ f = input i

def parity : List Bool → Bool
  | [] => false
  | b::bs => xor b (parity bs)
def linear (m : X) (x : X) : Bool := parity ((List.range 18).map (fun i => m.getLsbD i && x.getLsbD i))
def port (i j : Nat) (x : X) : Bool :=
  xor (x.getLsbD (3*i) && x.getLsbD (9+j))
    (xor (x.getLsbD (3*i+1) && x.getLsbD (12+j))
      (x.getLsbD (3*i+2) && x.getLsbD (15+j)))
def qAux : Nat → Mask → X → Bool
  | 0,_,_ => false
  | n+1,m,x => xor (m.getLsbD n && port (n/3) (n%3) x) (qAux n m x)
def q (m : Mask) (x : X) : Bool := qAux 9 m x
def outputs (ms : List Mask) : Family X := Out (ms.map q)

theorem qAux_xor (a b : Mask) (x : X) (n : Nat) :
    qAux n (a ^^^ b) x = xor (qAux n a x) (qAux n b x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qAux, BitVec.getLsbD_xor, Bool.and_xor_distrib_right, ih]
    generalize (a.getLsbD n && port (n/3) (n%3) x) = v
    generalize (b.getLsbD n && port (n/3) (n%3) x) = w
    generalize qAux n a x = u
    generalize qAux n b x = z
    cases v <;> cases w <;> cases u <;> cases z <;> rfl

theorem q_xor (a b : Mask) : q (a ^^^ b) = plus (q a) (q b) :=
  funext (fun x => qAux_xor a b x 9)

theorem aff_qxor {B : Family X} {a b : Mask} (ha : Aff B (q a)) (hb : Aff B (q b)) :
    Aff B (q (a ^^^ b)) := by rw [q_xor]; exact .add ha hb

theorem aff_qzero {B : Family X} : Aff B (q 0) := by
  have he : q 0 = fun _ => false := by funext x; simp [q,qAux]
  rw [he]; exact .konst false

theorem aff_parity {B : Family X} (fs : List (Signal X))
    (hf : ∀ f ∈ fs, Aff B f) : Aff B (fun x => parity (fs.map (fun f => f x))) := by
  induction fs with
  | nil => exact .konst false
  | cons f fs ih => exact .add (hf f (.head _)) (ih (fun g hg => hf g (.tail _ hg)))

theorem aff_linear (m : X) : Aff inputs (linear m) := by
  have he : linear m = (fun x => parity (((List.range 18).map (fun i => fun x : X => m.getLsbD i && x.getLsbD i)).map (fun f => f x))) := by
    funext x; simp [linear,List.map_map,Function.comp_def]
  rw [he]
  apply aff_parity
  intro f hf
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
  have hi' : i < 18 := List.mem_range.mp hi
  cases hm : m.getLsbD i with
  | false => simp only [Bool.false_and]; exact .konst false
  | true => simp only [Bool.true_and]; exact .base _ ⟨i,hi',rfl⟩
#print axioms q_xor
end BeyondStrassen.ThreeByThreeLower
