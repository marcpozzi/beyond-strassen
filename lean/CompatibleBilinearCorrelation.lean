import CompatibleGlobalDualNorm

namespace BeyondStrassen.CompatibleBilinearCorrelation
open CompatibleGlobalDualNorm
abbrev V := BitVec 9

def enum9 : List V := (List.finRange 512).map (fun a => BitVec.ofNat 9 a.val)

def matApplyFrom : Nat → List V → V → V
  | _, [], _ => 0
  | i, r :: rs, a => (if a.getLsbD i then r else 0) ^^^ matApplyFrom (i+1) rs a
def matApply (rows : List V) (a : V) : V := matApplyFrom 0 rows a
def kernelSize (rows : List V) : Nat := enum9.countP (fun a => matApply rows a == 0)

def dotAux : Nat → V → V → Bool
  | 0, _, _ => false
  | n+1, a, b => xor (a.getLsbD n && b.getLsbD n) (dotAux n a b)
def dot9 (a b : V) : Bool := dotAux 9 a b

theorem enum9_length : enum9.length = 512 := by simp [enum9]

theorem mem_enum9 (a : V) : a ∈ enum9 := by
  apply List.mem_map.mpr
  refine ⟨a.toFin, List.mem_finRange _, ?_⟩
  simpa using BitVec.ofNat_toNat 9 a

theorem enum9_nodup : enum9.Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  have hi' : i < 512 := by simpa [enum9] using hi
  have hj' : j < 512 := by simpa [enum9] using hj
  have h := congrArg BitVec.toNat he
  simpa [enum9, List.getElem_finRange, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using h

private theorem choose_xor (r : V) (a b : Bool) :
    (if xor a b then r else 0) = (if a then r else 0) ^^^ (if b then r else 0) := by
  cases a <;> cases b <;> simp

theorem matApplyFrom_xor (rows : List V) (i : Nat) (a b : V) :
    matApplyFrom i rows (a ^^^ b) = matApplyFrom i rows a ^^^ matApplyFrom i rows b := by
  induction rows generalizing i with
  | nil => simp [matApplyFrom]
  | cons r rs ih =>
    simp only [matApplyFrom, BitVec.getLsbD_xor, choose_xor, ih]
    ac_rfl

theorem matApply_xor (rows : List V) (a b : V) :
    matApply rows (a ^^^ b) = matApply rows a ^^^ matApply rows b :=
  matApplyFrom_xor rows 0 a b

theorem dotAux_xor_right (n : Nat) (a b c : V) :
    dotAux n a (b ^^^ c) = xor (dotAux n a b) (dotAux n a c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dotAux, BitVec.getLsbD_xor, Bool.and_xor_distrib_left, ih]
    generalize (a.getLsbD n && b.getLsbD n) = u
    generalize (a.getLsbD n && c.getLsbD n) = v
    generalize dotAux n a b = w
    generalize dotAux n a c = z
    cases u <;> cases v <;> cases w <;> cases z <;> rfl

theorem dot9_xor_right (a b c : V) :
    dot9 a (b ^^^ c) = xor (dot9 a b) (dot9 a c) := dotAux_xor_right 9 a b c

theorem dot9_comm (a b : V) : dot9 a b = dot9 b a := by
  unfold dot9
  generalize 9 = n
  induction n with
  | zero => rfl
  | succ n ih => simp [dotAux, Bool.and_comm, ih]

theorem dot9_xor_left (a b c : V) :
    dot9 (a ^^^ b) c = xor (dot9 a c) (dot9 b c) := by
  rw [dot9_comm, dot9_xor_right, dot9_comm c a, dot9_comm c b]

theorem dot9_zero (b : V) : dot9 0#9 b = false := by
  have h (n : Nat) : dotAux n 0#9 b = false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [dotAux, BitVec.getLsbD_zero, Bool.false_and, Bool.false_xor]
      exact ih
  exact h 9

private theorem dot9_witness : ∀ a : V, a ≠ 0#9 →
    ∃ i : Fin 9, dot9 a (1 <<< i.val) = true := by
  decide

theorem dot9_nondegenerate (a : V) (ha : a ≠ 0#9) : ∃ b : V, dot9 a b = true := by
  obtain ⟨i,hi⟩ := dot9_witness a ha
  exact ⟨1 <<< i.val, hi⟩

private theorem xor_map_nodup (xs : List V) (h : xs.Nodup) (b : V) :
    (xs.map (fun a => a ^^^ b)).Nodup :=
  h.map _ (fun a c hac he => hac ((BitVec.xor_left_inj b).mp he))

theorem xor_perm_enum9 (b : V) : (enum9.map (fun a => a ^^^ b)).Perm enum9 := by
  apply (List.perm_ext_iff_of_nodup (xor_map_nodup enum9 enum9_nodup b) enum9_nodup).mpr
  intro a
  constructor
  · intro _; exact mem_enum9 a
  · intro _
    exact List.mem_map.mpr ⟨a ^^^ b, mem_enum9 _, by simp [BitVec.xor_assoc]⟩

private theorem perm_sum_int {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap => simp [Int.add_left_comm]
  | trans h h' ih ih' => exact ih.trans ih'

theorem sum_xor_translate (f : V → Int) (b : V) :
    (enum9.map (fun a => f (a ^^^ b))).sum = (enum9.map f).sum := by
  have h := perm_sum_int ((xor_perm_enum9 b).map f)
  simpa [List.map_map, Function.comp_def] using h

theorem fiber_size_le_kernel (rows : List V) (target : V) :
    enum9.countP (fun a => matApply rows a == target) ≤ kernelSize rows := by
  by_cases hex : ∃ a, matApply rows a = target
  · obtain ⟨a0,ha0⟩ := hex
    let fiber := enum9.filter (fun a => matApply rows a == target)
    let ker := enum9.filter (fun a => matApply rows a == 0)
    have hn : fiber.Nodup := List.filter_sublist.nodup enum9_nodup
    have hm := xor_map_nodup fiber hn a0
    have hs : fiber.map (fun a => a ^^^ a0) ⊆ ker := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      have hma : matApply rows a = target := by
        have := (List.mem_filter.mp ha).2
        simpa using this
      apply List.mem_filter.mpr
      refine ⟨mem_enum9 _, ?_⟩
      simp [matApply_xor, hma, ha0]
    have hlen := hm.length_le_of_subset hs
    simpa [fiber, ker, kernelSize, List.countP_eq_length_filter] using hlen
  · have hz : enum9.countP (fun a => matApply rows a == target) = 0 := by
      apply List.countP_eq_zero.mpr
      intro a _ he
      exact hex ⟨a, by simpa using he⟩
    rw [hz]
    exact Nat.zero_le _

private theorem sum_neg {X : Type} (xs : List X) (f : X → Int) :
    (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Int.neg_add]

private theorem sum_one {X : Type} (xs : List X) :
    (xs.map (fun _ => (1 : Int))).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Int.add_comm]

theorem character_xor (a b : Bool) : character (xor a b) = character a * character b := by
  cases a <;> cases b <;> rfl

private theorem sum_mul {X : Type} (xs : List X) (f : X → Int) (c : Int) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.mul_add]

def walsh (a : V) : Int := (enum9.map (fun b => character (dot9 a b))).sum

theorem walsh_zero : walsh 0#9 = 512 := by
  have he : (fun b : V => character (dot9 0#9 b)) = (fun _ => (1 : Int)) := by
    funext b; rw [dot9_zero]; rfl
  unfold walsh
  rw [he, sum_one, enum9_length]
  rfl

theorem walsh_nonzero (a : V) (ha : a ≠ 0#9) : walsh a = 0 := by
  obtain ⟨b,hb⟩ := dot9_nondegenerate a ha
  have h := sum_xor_translate (fun x => character (dot9 a x)) b
  have he : (fun x => character (dot9 a (x ^^^ b))) =
      (fun x => -character (dot9 a x)) := by
    funext x
    rw [dot9_xor_right, hb]
    cases dot9 a x <;> rfl
  rw [he, sum_neg] at h
  change -walsh a = walsh a at h
  omega

theorem walsh_value (a : V) : walsh a = if a = 0#9 then 512 else 0 := by
  by_cases ha : a = 0#9
  · subst a; simpa using walsh_zero
  · simpa [ha] using walsh_nonzero a ha

theorem affine_walsh (a : V) (offset : Bool) :
    (enum9.map (fun b => character (xor offset (dot9 a b)))).sum =
      character offset * (if a = 0#9 then 512 else 0) := by
  have he : (fun b => character (xor offset (dot9 a b))) =
      (fun b => character offset * character (dot9 a b)) := by
    funext b; exact character_xor offset (dot9 a b)
  rw [he, sum_mul]
  rw [show (enum9.map (fun b => character (dot9 a b))).sum = walsh a from rfl,
    walsh_value]

private theorem weighted_count_bound {X : Type} (xs : List X) (p o : X → Bool) :
    -(512 * (xs.countP p : Int)) ≤
        (xs.map (fun x => if p x then character (o x) * 512 else 0)).sum ∧
      (xs.map (fun x => if p x then character (o x) * 512 else 0)).sum ≤
        512 * (xs.countP p : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases ho : o x <;>
      simp [List.countP_cons, hp, ho, character] at * <;> omega

def bilinearWalsh (rows : List V) (offset : V → Bool) (beta : V) : Int :=
  (enum9.map (fun a =>
    (enum9.map (fun b => character (xor (offset a)
      (dot9 (matApply rows a ^^^ beta) b)))).sum)).sum

/-- Arbitrary affine B shifts and even arbitrary A-only offsets are allowed.
The only finite-matrix premise is that its kernel has at most sixteen points. -/
theorem bilinearWalsh_bound (rows : List V) (offset : V → Bool) (beta : V)
    (hker : kernelSize rows ≤ 16) :
    -8192 ≤ bilinearWalsh rows offset beta ∧ bilinearWalsh rows offset beta ≤ 8192 := by
  have he : (fun a => (enum9.map (fun b => character (xor (offset a)
        (dot9 (matApply rows a ^^^ beta) b)))).sum) =
      (fun a => if matApply rows a == beta then character (offset a) * 512 else 0) := by
    funext a
    rw [affine_walsh]
    by_cases h : matApply rows a = beta
    · simp [h]
    · have hz : matApply rows a ^^^ beta ≠ 0#9 := by
        intro e; exact h (BitVec.xor_eq_zero_iff.mp e)
      simp [h, hz]
  have hb := weighted_count_bound enum9 (fun a => matApply rows a == beta) offset
  have hf := fiber_size_le_kernel rows beta
  unfold bilinearWalsh
  rw [he]
  omega

def fullSum {X : Type} (xs : List X) (q : X → Bool) : Int :=
  (xs.map (fun x => character (q x))).sum

def promiseSum {X : Type} (xs : List X) (q p : X → Bool) : Int :=
  ((xs.filter (fun x => !p x)).map (fun x => character (q x))).sum

/-- The exact zero-product restriction identity works for any Boolean
predicate p and any signal q; no quadratic assumption is required. -/
theorem promise_half_sum {X : Type} (xs : List X) (q p : X → Bool) :
    2 * promiseSum xs q p = fullSum xs q + fullSum xs (fun x => xor (q x) (p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp [promiseSum, fullSum, List.filter_cons, hp, hq, character] at * <;> omega

theorem promise_bound_of_completions {X : Type} (xs : List X) (q p : X → Bool)
    (hq : -8192 ≤ fullSum xs q ∧ fullSum xs q ≤ 8192)
    (hp : -8192 ≤ fullSum xs (fun x => xor (q x) (p x)) ∧
      fullSum xs (fun x => xor (q x) (p x)) ≤ 8192) :
    -8192 ≤ promiseSum xs q p ∧ promiseSum xs q p ≤ 8192 := by
  have h := promise_half_sum xs q p
  omega

def pairs9 : List (V × V) := enum9.flatMap (fun a => enum9.map (fun b => (a,b)))

private theorem sum_flatMap_int {X Y : Type} (xs : List X) (ys : X → List Y)
    (f : Y → Int) :
    ((xs.flatMap ys).map f).sum = (xs.map (fun x => ((ys x).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem full_bilinear_bound (rows : List V) (offset : V → Bool) (beta : V)
    (hker : kernelSize rows ≤ 16) :
    -8192 ≤ fullSum pairs9 (fun x => xor (offset x.1)
      (dot9 (matApply rows x.1 ^^^ beta) x.2)) ∧
    fullSum pairs9 (fun x => xor (offset x.1)
      (dot9 (matApply rows x.1 ^^^ beta) x.2)) ≤ 8192 := by
  have h := bilinearWalsh_bound rows offset beta hker
  simpa [fullSum, pairs9, sum_flatMap_int, List.map_map, Function.comp_def, bilinearWalsh] using h

/-- A finite sixteen-point cover of the kernel is enough for the correlation
certificate; a linear left inverse can provide such a cover without checking
all512 input vectors. -/
theorem kernelSize_le_of_cover (rows : List V) (cover : List V)
    (hlen : cover.length ≤ 16)
    (hcover : ∀ a, matApply rows a = 0 → a ∈ cover) : kernelSize rows ≤ 16 := by
  have hn : (enum9.filter (fun a => matApply rows a == 0)).Nodup :=
    List.filter_sublist.nodup enum9_nodup
  have hs : enum9.filter (fun a => matApply rows a == 0) ⊆ cover := by
    intro a ha
    exact hcover a (by simpa using (List.mem_filter.mp ha).2)
  have h := hn.length_le_of_subset hs
  simpa [kernelSize, List.countP_eq_length_filter] using Nat.le_trans h hlen

#print axioms matApply_xor
#print axioms fiber_size_le_kernel
#print axioms walsh_value
#print axioms bilinearWalsh_bound
#print axioms promise_bound_of_completions
#print axioms full_bilinear_bound
#print axioms kernelSize_le_of_cover

end BeyondStrassen.CompatibleBilinearCorrelation
