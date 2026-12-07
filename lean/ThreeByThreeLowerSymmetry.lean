import ThreeByThreeLowerModel
set_option maxHeartbeats 3000000
set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false
namespace BeyondStrassen.ThreeByThreeLower
open Restriction ThreeByThreeLowerCore

def maskMove (g : Nat) (m : Mask) : Mask :=
  match g with
  | 0 => BitVec.ofBoolListLE [m.getLsbD 6, m.getLsbD 7, m.getLsbD 8, m.getLsbD 0, m.getLsbD 1, m.getLsbD 2, m.getLsbD 3, m.getLsbD 4, m.getLsbD 5]
  | 1 => BitVec.ofBoolListLE [xor (m.getLsbD 0) (m.getLsbD 3), xor (m.getLsbD 1) (m.getLsbD 4), xor (m.getLsbD 2) (m.getLsbD 5), m.getLsbD 3, m.getLsbD 4, m.getLsbD 5, m.getLsbD 6, m.getLsbD 7, m.getLsbD 8]
  | 2 => BitVec.ofBoolListLE [m.getLsbD 2, m.getLsbD 0, m.getLsbD 1, m.getLsbD 5, m.getLsbD 3, m.getLsbD 4, m.getLsbD 8, m.getLsbD 6, m.getLsbD 7]
  | 3 => BitVec.ofBoolListLE [xor (m.getLsbD 0) (m.getLsbD 1), m.getLsbD 1, m.getLsbD 2, xor (m.getLsbD 3) (m.getLsbD 4), m.getLsbD 4, m.getLsbD 5, xor (m.getLsbD 6) (m.getLsbD 7), m.getLsbD 7, m.getLsbD 8]
  | 4 => BitVec.ofBoolListLE [m.getLsbD 0, m.getLsbD 3, m.getLsbD 6, m.getLsbD 1, m.getLsbD 4, m.getLsbD 7, m.getLsbD 2, m.getLsbD 5, m.getLsbD 8]
  | _ => m

def inputMove (g : Nat) (x : X) : X :=
  match g with
  | 0 => BitVec.ofBoolListLE [x.getLsbD 3, x.getLsbD 4, x.getLsbD 5, x.getLsbD 6, x.getLsbD 7, x.getLsbD 8, x.getLsbD 0, x.getLsbD 1, x.getLsbD 2, x.getLsbD 9, x.getLsbD 10, x.getLsbD 11, x.getLsbD 12, x.getLsbD 13, x.getLsbD 14, x.getLsbD 15, x.getLsbD 16, x.getLsbD 17]
  | 1 => BitVec.ofBoolListLE [x.getLsbD 0, x.getLsbD 1, x.getLsbD 2, xor (x.getLsbD 0) (x.getLsbD 3), xor (x.getLsbD 1) (x.getLsbD 4), xor (x.getLsbD 2) (x.getLsbD 5), x.getLsbD 6, x.getLsbD 7, x.getLsbD 8, x.getLsbD 9, x.getLsbD 10, x.getLsbD 11, x.getLsbD 12, x.getLsbD 13, x.getLsbD 14, x.getLsbD 15, x.getLsbD 16, x.getLsbD 17]
  | 2 => BitVec.ofBoolListLE [x.getLsbD 0, x.getLsbD 1, x.getLsbD 2, x.getLsbD 3, x.getLsbD 4, x.getLsbD 5, x.getLsbD 6, x.getLsbD 7, x.getLsbD 8, x.getLsbD 10, x.getLsbD 11, x.getLsbD 9, x.getLsbD 13, x.getLsbD 14, x.getLsbD 12, x.getLsbD 16, x.getLsbD 17, x.getLsbD 15]
  | 3 => BitVec.ofBoolListLE [x.getLsbD 0, x.getLsbD 1, x.getLsbD 2, x.getLsbD 3, x.getLsbD 4, x.getLsbD 5, x.getLsbD 6, x.getLsbD 7, x.getLsbD 8, x.getLsbD 9, xor (x.getLsbD 9) (x.getLsbD 10), x.getLsbD 11, x.getLsbD 12, xor (x.getLsbD 12) (x.getLsbD 13), x.getLsbD 14, x.getLsbD 15, xor (x.getLsbD 15) (x.getLsbD 16), x.getLsbD 17]
  | 4 => BitVec.ofBoolListLE [x.getLsbD 9, x.getLsbD 12, x.getLsbD 15, x.getLsbD 10, x.getLsbD 13, x.getLsbD 16, x.getLsbD 11, x.getLsbD 14, x.getLsbD 17, x.getLsbD 0, x.getLsbD 3, x.getLsbD 6, x.getLsbD 1, x.getLsbD 4, x.getLsbD 7, x.getLsbD 2, x.getLsbD 5, x.getLsbD 8]
  | _ => x

@[simp] theorem listBits_get (bs : List Bool) (i : Nat) (h : i < bs.length) :
    (BitVec.ofBoolListLE bs)[i] = bs.getD i false := by
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofBoolListLE]

private theorem sym_bx_comm (a b : Bool) : (a != b) = (b != a) := by cases a <;> cases b <;> rfl
private theorem sym_bx_left_comm (a b c : Bool) : (a != (b != c)) = (b != (a != c)) := by cases a <;> cases b <;> cases c <;> rfl

private theorem pm000 (x : X) : port 0 0 (inputMove 0 x) = port 1 0 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm001 (x : X) : port 0 1 (inputMove 0 x) = port 1 1 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm002 (x : X) : port 0 2 (inputMove 0 x) = port 1 2 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm010 (x : X) : port 1 0 (inputMove 0 x) = port 2 0 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm011 (x : X) : port 1 1 (inputMove 0 x) = port 2 1 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm012 (x : X) : port 1 2 (inputMove 0 x) = port 2 2 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm020 (x : X) : port 2 0 (inputMove 0 x) = port 0 0 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm021 (x : X) : port 2 1 (inputMove 0 x) = port 0 1 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm022 (x : X) : port 2 2 (inputMove 0 x) = port 0 2 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm100 (x : X) : port 0 0 (inputMove 1 x) = port 0 0 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm101 (x : X) : port 0 1 (inputMove 1 x) = port 0 1 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm102 (x : X) : port 0 2 (inputMove 1 x) = port 0 2 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm110 (x : X) : port 1 0 (inputMove 1 x) = xor (port 0 0 x) (port 1 0 x) := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm111 (x : X) : port 1 1 (inputMove 1 x) = xor (port 0 1 x) (port 1 1 x) := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm112 (x : X) : port 1 2 (inputMove 1 x) = xor (port 0 2 x) (port 1 2 x) := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm120 (x : X) : port 2 0 (inputMove 1 x) = port 2 0 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm121 (x : X) : port 2 1 (inputMove 1 x) = port 2 1 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm122 (x : X) : port 2 2 (inputMove 1 x) = port 2 2 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm200 (x : X) : port 0 0 (inputMove 2 x) = port 0 1 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm201 (x : X) : port 0 1 (inputMove 2 x) = port 0 2 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm202 (x : X) : port 0 2 (inputMove 2 x) = port 0 0 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm210 (x : X) : port 1 0 (inputMove 2 x) = port 1 1 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm211 (x : X) : port 1 1 (inputMove 2 x) = port 1 2 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm212 (x : X) : port 1 2 (inputMove 2 x) = port 1 0 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm220 (x : X) : port 2 0 (inputMove 2 x) = port 2 1 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm221 (x : X) : port 2 1 (inputMove 2 x) = port 2 2 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm222 (x : X) : port 2 2 (inputMove 2 x) = port 2 0 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm300 (x : X) : port 0 0 (inputMove 3 x) = port 0 0 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm301 (x : X) : port 0 1 (inputMove 3 x) = xor (port 0 0 x) (port 0 1 x) := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm302 (x : X) : port 0 2 (inputMove 3 x) = port 0 2 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm310 (x : X) : port 1 0 (inputMove 3 x) = port 1 0 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm311 (x : X) : port 1 1 (inputMove 3 x) = xor (port 1 0 x) (port 1 1 x) := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm312 (x : X) : port 1 2 (inputMove 3 x) = port 1 2 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm320 (x : X) : port 2 0 (inputMove 3 x) = port 2 0 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm321 (x : X) : port 2 1 (inputMove 3 x) = xor (port 2 0 x) (port 2 1 x) := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm322 (x : X) : port 2 2 (inputMove 3 x) = port 2 2 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm400 (x : X) : port 0 0 (inputMove 4 x) = port 0 0 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm401 (x : X) : port 0 1 (inputMove 4 x) = port 1 0 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm402 (x : X) : port 0 2 (inputMove 4 x) = port 2 0 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm410 (x : X) : port 1 0 (inputMove 4 x) = port 0 1 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm411 (x : X) : port 1 1 (inputMove 4 x) = port 1 1 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm412 (x : X) : port 1 2 (inputMove 4 x) = port 2 1 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm420 (x : X) : port 2 0 (inputMove 4 x) = port 0 2 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm421 (x : X) : port 2 1 (inputMove 4 x) = port 1 2 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

private theorem pm422 (x : X) : port 2 2 (inputMove 4 x) = port 2 2 x := by
  simp only [port,inputMove, BitVec.getLsbD_ofBoolListLE, Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right]
  all_goals simp only [Bool.and_comm, Bool.xor]
  all_goals simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]
theorem q_move (g : Nat) (hg : g < 5) (m : Mask) (x : X) :
    q m (inputMove g x) = q (maskMove g m) x := by
  have h : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · simp only [q,qAux,maskMove,BitVec.getLsbD_ofBoolListLE,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
      List.getD_cons_succ,pm000,pm001,pm002,pm010,pm011,pm012,pm020,pm021,pm022, Bool.and_xor_distrib_left,
      Bool.and_xor_distrib_right, Bool.xor_false]
    simp only [Bool.xor]
    simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]
  · simp only [q,qAux,maskMove,BitVec.getLsbD_ofBoolListLE,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
      List.getD_cons_succ,pm100,pm101,pm102,pm110,pm111,pm112,pm120,pm121,pm122, Bool.and_xor_distrib_left,
      Bool.and_xor_distrib_right, Bool.xor_false]
    simp only [Bool.xor]
    simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]
  · simp only [q,qAux,maskMove,BitVec.getLsbD_ofBoolListLE,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
      List.getD_cons_succ,pm200,pm201,pm202,pm210,pm211,pm212,pm220,pm221,pm222, Bool.and_xor_distrib_left,
      Bool.and_xor_distrib_right, Bool.xor_false]
    simp only [Bool.xor]
    simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]
  · simp only [q,qAux,maskMove,BitVec.getLsbD_ofBoolListLE,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
      List.getD_cons_succ,pm300,pm301,pm302,pm310,pm311,pm312,pm320,pm321,pm322, Bool.and_xor_distrib_left,
      Bool.and_xor_distrib_right, Bool.xor_false]
    simp only [Bool.xor]
    simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]
  · simp only [q,qAux,maskMove,BitVec.getLsbD_ofBoolListLE,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod, List.getD_cons_zero,
      List.getD_cons_succ,pm400,pm401,pm402,pm410,pm411,pm412,pm420,pm421,pm422, Bool.and_xor_distrib_left,
      Bool.and_xor_distrib_right, Bool.xor_false]
    simp only [Bool.xor]
    simp only [Bool.bne_assoc, sym_bx_comm, sym_bx_left_comm]

theorem inputMove_aff (g : Nat) (hg : g < 5) :
    ∀ f, inputs f → Aff inputs (pull (inputMove g) f) := by
  rintro f ⟨i,hi,rfl⟩
  change Aff inputs (fun x => input i (inputMove g x))
  have hgc : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 := by omega
  have hic : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases hgc with rfl|rfl|rfl|rfl|rfl
  · rcases hic with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨3, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨4, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨5, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨6, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨7, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨8, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨0, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨1, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨2, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨9, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨10, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨11, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨12, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨13, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨14, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨15, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨16, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨17, by decide, rfl⟩
  · rcases hic with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨0, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨1, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨2, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .add (.base _ ⟨0, by decide, rfl⟩) (.base _ ⟨3, by decide, rfl⟩)
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .add (.base _ ⟨1, by decide, rfl⟩) (.base _ ⟨4, by decide, rfl⟩)
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .add (.base _ ⟨2, by decide, rfl⟩) (.base _ ⟨5, by decide, rfl⟩)
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨6, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨7, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨8, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨9, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨10, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨11, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨12, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨13, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨14, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨15, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨16, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨17, by decide, rfl⟩
  · rcases hic with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨0, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨1, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨2, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨3, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨4, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨5, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨6, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨7, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨8, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨10, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨11, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨9, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨13, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨14, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨12, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨16, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨17, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨15, by decide, rfl⟩
  · rcases hic with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨0, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨1, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨2, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨3, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨4, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨5, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨6, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨7, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨8, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨9, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .add (.base _ ⟨9, by decide, rfl⟩) (.base _ ⟨10, by decide, rfl⟩)
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨11, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨12, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .add (.base _ ⟨12, by decide, rfl⟩) (.base _ ⟨13, by decide, rfl⟩)
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨14, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨15, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .add (.base _ ⟨15, by decide, rfl⟩) (.base _ ⟨16, by decide, rfl⟩)
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨17, by decide, rfl⟩
  · rcases hic with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨9, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨12, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨15, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨10, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨13, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨16, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨11, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨14, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨17, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨0, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨3, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨6, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨1, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨4, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨7, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨2, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨5, by decide, rfl⟩
    · simp only [input,inputMove,BitVec.getLsbD_ofBoolListLE,List.getD_cons_zero,List.getD_cons_succ]
      exact .base _ ⟨8, by decide, rfl⟩

theorem program_move {k : Nat} {ms : List Mask} (g : Nat) (hg : g < 5)
    (p : Program k inputs (outputs ms)) :
    Program k inputs (outputs (ms.map (maskMove g))) := by
  apply decode (programPull p (inputMove g) (inputMove_aff g hg))
  intro f hf
  change f ∈ (ms.map (maskMove g)).map q at hf
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hv
  have eq : q (maskMove g m) = pull (inputMove g) (q m) :=
    funext (fun x => (q_move g hg m x).symm)
  rw [eq]
  exact .base _ ⟨q m,List.mem_map.mpr ⟨m,hm,rfl⟩,rfl⟩

def moveWord : List Nat → Mask → Mask
  | [], m => m
  | g::gs, m => moveWord gs (maskMove g m)

theorem program_word {k : Nat} {ms : List Mask} (word : List Nat)
    (valid : ∀ g ∈ word, g < 5) (p : Program k inputs (outputs ms)) :
    Program k inputs (outputs (ms.map (moveWord word))) := by
  induction word generalizing ms with
  | nil => simpa [moveWord] using p
  | cons g gs ih =>
    have step := program_move g (valid g (.head _)) p
    have rest := ih (fun a ha => valid a (.tail _ ha)) step
    simpa [List.map_map,moveWord,Function.comp_def] using rest

#print axioms q_move
#print axioms program_word
end BeyondStrassen.ThreeByThreeLower
