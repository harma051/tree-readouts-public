import TreeReadout

/-!
A proof independent of a particular real-number library. The abstract axis
laws below suffice. The last example checks their Nat instance directly.
-/
namespace Dimension
open TreeReadout

structure Axis (X R : Type) [Zero R] [Add R] [LE R] where
  dist : X → X → R
  add0 : (0:R) + 0 = 0
  refl : (0:R) ≤ 0
  rearrange : ∀ a b c d : R, (a+b)+(c+d) = (a+c)+(b+d)
  mono : ∀ a b c d : R, a ≤ b → c ≤ d → a+c ≤ b+d
  tight : ∀ a b c d : R, a ≤ b → c ≤ d → a+c = b+d → a=b ∧ c=d
  triangle : ∀ a b c, dist a c ≤ dist a b + dist b c
  line : ∀ o x y t,
    dist o t = dist o x + dist x t →
    dist o t = dist o y + dist y t →
    dist x y = dist x o + dist o y →
    dist o x = 0 ∨ dist o y = 0

variable {X R : Type} [Zero R] [Add R] [LE R] (L : Axis X R)

def total {n : Nat} (f : Fin n → R) := ((List.finRange n).map f).sum
def manhattan {n : Nat} (a b : Fin n → X) := total fun i => L.dist (a i) (b i)

theorem tight_axes {n : Nat} (x y z : Fin n → X) (s : List (Fin n)) :
    let d := fun (a b : Fin n → X) l => (List.map (fun i => L.dist (a i) (b i)) l).sum
    d x z s ≤ d x y s + d y z s ∧
    (d x z s = d x y s + d y z s → ∀ i ∈ s,
      L.dist (x i) (z i) = L.dist (x i) (y i) + L.dist (y i) (z i)) := by
  induction s with
  | nil => simp [L.add0,L.refl]
  | cons i s ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [L.rearrange (L.dist (x i) (y i))]
    have tr := L.triangle (x i) (y i) (z i)
    refine ⟨L.mono _ _ _ _ tr ih.1, ?_⟩
    intro e j hj
    have both := L.tight _ _ _ _ tr ih.1 e
    rcases List.mem_cons.mp hj with rfl | hj
    · exact both.1
    · exact ih.2 both.2 j hj

omit [LE R] in
theorem find_axis {n : Nat} (f : Fin n → R) (s : List (Fin n))
    (nz : (s.map f).sum ≠ 0) (zero : (0:R) + 0 = 0) :
    ∃ i ∈ s, f i ≠ 0 := by
  induction s with
  | nil => exact False.elim (nz rfl)
  | cons a s ih =>
    by_cases h : f a = 0
    · obtain ⟨i,mem,ne⟩ := ih (by intro e; apply nz; simp [h,e,zero])
      exact ⟨i, List.mem_cons_of_mem _ mem, ne⟩
    · exact ⟨a, List.mem_cons_self, h⟩

theorem squeeze {d n : Nat} (f : Fin d → Fin n)
    (inj : ∀ i j, f i = f j → i=j) : d ≤ n := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    cases n with
    | zero => exact Fin.elim0 (f 0)
    | succ n =>
      let a := (f 0).val
      have ne (i : Fin d) : (f i.succ).val ≠ a := by
        intro e
        have bad := inj i.succ 0 (Fin.ext e)
        have := congrArg Fin.val bad
        simp at this
      let g : Fin d → Fin n := fun i =>
        ⟨if (f i.succ).val < a then (f i.succ).val else (f i.succ).val-1,
          by have := ne i; have ha : a < n+1 := (f 0).isLt; split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih g
      intro i j eq
      have e := congrArg Fin.val eq
      simp only [g] at e
      have ni := ne i
      have nj := ne j
      have k : (f i.succ).val = (f j.succ).val := by split at e <;> split at e <;> omega
      have u := inj i.succ j.succ (Fin.ext k)
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val u))

/-- Only the origin, opposite corner and one-step neighbors are needed. -/
theorem dimension {d n : Nat} (o t : Fin n → X) (v : Fin d → Fin n → X)
    (nz : ∀ j, manhattan L o (v j) ≠ 0)
    (between : ∀ j, manhattan L o t = manhattan L o (v j) + manhattan L (v j) t)
    (apart : ∀ i j, i ≠ j → manhattan L (v i) (v j) =
          manhattan L (v i) o + manhattan L o (v j)) : d ≤ n := by
  have h (j : Fin d) := find_axis (fun k => L.dist (o k) (v j k)) (List.finRange n) (nz j) L.add0
  let f := fun j => Classical.choose (h j)
  have spec (j : Fin d) := Classical.choose_spec (h j)
  apply squeeze f
  intro i j eq
  by_cases same : i=j
  · exact same
  have mem : f i ∈ List.finRange n := (spec i).1
  have a := (tight_axes L o (v i) t _).2 (between i) (f i) mem
  have b := (tight_axes L o (v j) t _).2 (between j) (f i) mem
  have c := (tight_axes L (v i) o (v j) _).2 (apart i j same) (f i) mem
  rcases L.line _ _ _ _ a b c with bad | bad
  · exact False.elim ((spec i).2 bad)
  · rw [eq] at bad
    exact False.elim ((spec j).2 bad)

def natAxis : Axis Nat Nat where
  dist := gap
  add0 := rfl
  refl := by omega
  rearrange := by intros; omega
  mono := by intros; omega
  tight := by intros; omega
  triangle := by intros; unfold gap; omega
  line := by intros; unfold gap at *; omega

#print axioms dimension
#print axioms natAxis
end Dimension
