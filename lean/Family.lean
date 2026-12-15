import TreeCube
namespace WalkTree
open T Wire TreeReadout

def bitsNeeded (d : Nat) := if d ≤ 1 then 0 else (2*d-2).log2 + 1

variable [m : Layout]

def levels (d : Nat) := bitsNeeded d + extra
def round (d : Nat) := levels d + 2
def family (w : List Bool) := tree (levels w.length) w

theorem enough (d : Nat) : 2*d ≤ slots (levels d) + 1 := by
  unfold slots levels
  rw [Nat.add_sub_cancel]
  unfold bitsNeeded
  split
  · simp; omega
  · have := Nat.lt_log2_self (n := 2*d-2); omega

theorem least (d h : Nat) (lo : extra ≤ h) (e : 2*d ≤ slots h + 1) : levels d ≤ h := by
  unfold slots at e
  unfold levels bitsNeeded
  split
  · omega
  · have := (Nat.log2_lt (by omega : 2*d-2 ≠ 0) (k := h-extra)).mpr (by omega)
    omega

omit [Layout] in
theorem width (d : Nat) (pos : 0 < d) : 2^(bitsNeeded d) ≤ 4*d := by
  unfold bitsNeeded
  split
  · simp; omega
  · rw [Nat.pow_succ]
    have := Nat.log2_self_le (by omega : 2*d-2 ≠ 0)
    omega

omit [Layout] in
theorem leg_size (h : Nat) : (vals (chain (leg h))).length = h+1 := by
  induction h <;> simp_all [leg,chain,vals] <;> omega

theorem branch_size (h k : Nat) (cap : k ≤ slots h) :
    (vals (branch h k)).length + 1 = 2^h + k := by
  induction h generalizing k with
  | zero =>
    rw [slots_zero] at cap
    rw [branch]
    split <;> simp [vals] <;> omega
  | succ h ih =>
    have := slots_step h
    have a := ih (min k (slots h)) (by omega)
    have b := ih (k-slots h) (by omega)
    rw [branch,Nat.pow_succ]
    simp only [vals,List.length_append,List.length_singleton]
    omega

theorem arm_size (h k : Nat) (cap : k ≤ slots h) :
    (arm h k).list.length = 2^h + h + 1 + k := by
  have z := branch_size h k cap
  simp only [arm,Side.list,Side.right,vals,List.length_append,List.length_singleton,leg_size]
  omega

def per (h : Nat) := 2^(h+1) + 2*h + 3

theorem count_start (h q d : Nat) (cap : q+2*d ≤ slots h+1) :
    let s := start h q d
    (cList s ++ back s).length + 2*d =
      (2*d)*(per h + 2*q) + (2*d)*(2*d) := by
  induction d generalizing q with
  | zero => simp [start,cList,back]
  | succ d ih =>
    have z := ih (q+2) (by omega)
    simp only [start, cList, back, Block.bg, lane, List.length_cons, List.length_append,
      arm_size h q (by omega),arm_size h (q+1) (by omega), per, Nat.pow_succ,
      Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at z ⊢
    omega

def size (h d : Nat) := 2*d * per h + (2*d)*(2*d-1)

theorem order (w : List Bool) :
    (vals (family w)).length = size (levels w.length) w.length := by
  rw [family,tree,(hist _ _).length_eq]
  have a := count_start (levels w.length) 0 w.length (by simpa using enough w.length)
  simp only [Nat.mul_zero,Nat.add_zero] at a
  rw [size,Nat.mul_sub,Nat.mul_one]
  by_cases hz : w.length = 0
  · rw [hz] at a ⊢; simp_all
  have h := Nat.mul_le_mul_left (2*w.length) (show 1 ≤ 2*w.length by omega)
  omega

theorem quadratic (w : List Bool) (pos : 0 < w.length) :
    (vals (family w)).length ≤ 52 * w.length * w.length := by
  rw [order,size]
  have hp : per (levels w.length) ≤ 24*w.length := by
    have a := width w.length pos
    have b : bitsNeeded w.length ≤ 2*w.length := by
      unfold bitsNeeded
      have := Nat.log2_le_self (2*w.length-2)
      split <;> omega
    by_cases one : w.length = 1
    · rw [one]; unfold per levels extra; split <;> decide
    unfold per levels extra
    split
    · rw [Nat.pow_succ,Nat.pow_succ]; omega
    · rw [Nat.add_zero,Nat.pow_succ]; omega
  have a := Nat.mul_le_mul_left (2*w.length) hp
  have b := Nat.mul_le_mul_left (2*w.length) (show 2*w.length-1 ≤ 2*w.length by omega)
  refine Nat.le_trans (Nat.add_le_add a b) ?_
  rw [← Nat.mul_add,← Nat.add_mul,← Nat.mul_assoc,
      show (2*w.length)*(24+2) = 52*w.length by omega]
  exact Nat.le_refl _

/-- The first post-agreement total records the number of matched switches. -/
def weight : List Bool → Nat
  | [] => 0
  | x::xs => (if x then 1 else 0) + weight xs

def sq (a : Nat) := a*a
def energy (x : Scores) := (x.map sq).sum

omit [Layout] in
theorem sum_perm {x y : Scores} (p : x.Perm y) : x.sum = y.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ h k => exact h.trans k

omit [Layout] in
theorem energy_agg (x : T) : agg (· * ·) x x = energy (vals x) := by
  induction x <;> simp_all [agg,energy,vals,sumAppend,sq,Nat.add_assoc]

omit [Layout] in
theorem center_energy (b : Nat) (w : List Bool) :
    energy (centers b w) = energy (centers b (List.replicate w.length false)) + 2*weight w := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    have r := ih (b+2)
    cases a <;> simp only [List.length_cons,List.replicate_succ,centers,energy,
      List.map_cons,List.sum_cons,weight,sq,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at r ⊢
    all_goals simp only [Bool.false_eq_true, if_false, if_true] <;> omega

def baseline (d : Nat) :=
  let h := levels d
  energy (centers (B h) (List.replicate d false)) + energy (back (base h d (h+2)))

theorem post (w : List Bool) :
    (scores (family w) (2*round w.length)).sum = baseline w.length + 2*weight w := by
  have a := pattern (levels w.length) w.length w rfl (enough _)
  rw [family,Nat.two_mul,split,energy_agg]
  change energy (scores _ _) = _
  rw [round,energy,sum_perm (a.map sq),List.map_append,sumAppend]
  change energy (centers _ w) + energy _ = _
  rw [center_energy]
  unfold baseline
  dsimp only
  omega

theorem exact_cube (x y : List Bool) (len : x.length = y.length) :
    let d := x.length
    let t := round d
    let X := scores (family x) t
    let Y := scores (family y) t
    D X Y = 2 * ham x y ∧
    cost (readout (B (levels d)) X d) (readout (B (levels d)) Y d) = D X Y ∧
    (∀ k < t, (scores (family x) k).Perm (scores (family y) k)) ∧
    (∀ r ≤ 2*t-1, (scores (family x) r).sum = (scores (family y) r).sum) := by
  unfold family
  rw [← len]
  exact all_dimensions _ x y len (enough _)

end WalkTree
