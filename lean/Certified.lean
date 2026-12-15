import GraphTheorem
namespace WalkTree
open T Wire TreeReadout

theorem wrap_next (w : Wire) (x y : T) : sub (wrap w x y) [true] = y := by
  induction w generalizing x with
  | tip => cases y <;> rfl
  | more a ws ih => exact ih (node a x empty)

theorem wrap_inside (w : Wire) (x y : T) :
    ∃ p : Path, sub (wrap w x y) p = x := by
  induction w generalizing x with
  | tip => exact ⟨[false],by cases x <;> rfl⟩
  | more a ws ih =>
    obtain ⟨p,e⟩ := ih (node a x empty)
    exact ⟨p++[false],by rw [wrap,sub_append,e]; cases x <;> rfl⟩

variable [Layout]

theorem branch_present (h : Nat) : branch h 1 ≠ empty := by
  cases h <;> simp [branch]

theorem trivalent (w : List Bool) (pos : 0 < w.length) :
    ∃ p ∈ vertices (family w), (nbr (family w) p).length = 3 := by
  have witness (a b : Lane) (g : T) (h : b.L.br ≠ empty) :
      ∃ p ∈ vertices (a.plug (b.plug g)), (nbr (a.plug (b.plug g)) p).length = 3 := by
    let x := node b.L.p b.L.br (node b.c b.R.right empty)
    let G := a.plug (b.plug g)
    obtain ⟨r,e⟩ := wrap_inside b.L.leg x g
    have loc : sub G ([true]++r) = x := by
      rw [sub_append]; unfold G; rw [Lane.plug,wrap_next]; exact e
    have both (bit : Bool) : ([true]++r)++[bit] ∈ vertices G := by
      rw [member,sub_append,loc]
      cases bit
      · simpa only [x,sub,child,Bool.false_eq_true,if_false] using h
      · simp [x,sub,child]
    refine ⟨[true]++r,?_,?_⟩
    · rw [member,loc]; simp [x]
    · change (nbr G _).length = 3
      rw [nbr,down,down,if_pos (both false),if_pos (both true)]
      simp [parent]
  cases w with
  | nil => simp at pos
  | cons a w =>
    rw [family,tree,List.length_cons,start,build,Block.put]
    apply witness
    cases a <;> exact branch_present _

def words : Nat → List (List Bool)
  | 0 => [[]]
  | d+1 => (words d).map (false :: ·) ++ (words d).map (true :: ·)

omit [Layout] in
theorem words_length (d : Nat) : (words d).length = 2^d := by
  induction d <;> simp_all [words,Nat.pow_succ] <;> omega

omit [Layout] in
theorem words_spec (d : Nat) (w : List Bool) : w ∈ words d ↔ w.length=d := by
  induction d generalizing w <;> cases w <;> simp_all [words]
  rename_i a _
  cases a <;> simp

omit [Layout] in
theorem unique_words (d : Nat) : (words d).Nodup := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words]; unfold List.Nodup
    rw [List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨?_,?_,?_⟩
    · simpa [List.Nodup] using ih
    · simpa [List.Nodup] using ih
    · intro x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      simp

/-- A single theorem with no hypothesis about a graph, operator or score.
It covers both layouts for every positive dimension. The generator, initial state,
depth, readout and score metric are explicit definitions. -/
theorem certified (d : Nat) (pos : 0 < d) :
    let t := round d
    let X := fun w => scores (family w) t
    let R := fun w => readout (B (levels d)) (X w) d
    (words d).length = 2^d ∧ (words d).Nodup ∧
    (∀ x ∈ words d,
      (vertices (family x)).length = size (levels d) d ∧
      (vertices (family x)).length ≤ 52*d*d ∧
      [] ∈ vertices (family x) ∧
      (∀ p ∈ vertices (family x), Reaches (family x) p ∧
        (nbr (family x) p).Nodup ∧ (nbr (family x) p).length ≤ 3) ∧
      (∃ p ∈ vertices (family x), (nbr (family x) p).length = 3) ∧
      (∀ s : List Path, s ≠ [] →
        ∃ p ∈ s, ∀ u ∈ s, ∀ v ∈ s, u ∈ nbr (family x) p → v ∈ nbr (family x) p → u=v) ∧
      (scores (family x) (2*t)).sum = baseline d + 2*weight x) ∧
    (∀ x ∈ words d, ∀ y ∈ words d,
      (∀ f, Relabel (family x) (family y) f → x=y) ∧
      D (X x) (X y) = 2 * ham x y ∧
      cost (R x) (R y) = D (X x) (X y) ∧
      (∀ k < t, (scores (family x) k).Perm (scores (family y) k)) ∧
      (∀ r ≤ 2*t-1, (scores (family x) r).sum = (scores (family y) r).sum)) := by
  refine ⟨words_length d,unique_words d,?_,?_⟩
  · intro x hx
    have len := (words_spec d x).mp hx
    have p : 0 < x.length := by omega
    have sz := vertex_order x
    have ub := quadratic x p
    have moment := post x
    rw [len] at sz ub moment
    rw [← traversal,List.length_map] at ub
    exact ⟨sz,ub,nonempty x p,fun v hv => ⟨connected _ _ hv,simple_bound _ _⟩,
      trivalent x p,acyclic _,moment⟩
  · intro x hx y hy
    have lx := (words_spec d x).mp hx
    have ly := (words_spec d y).mp hy
    have len := lx.trans ly.symm
    refine ⟨rigid_words _ _ len,?_⟩
    have r := exact_cube x y len
    rw [lx] at r
    exact r

end WalkTree

namespace WalkTree

theorem one_round_saved (d : Nat) : @round original d = @round compact d + 1 := by
  simp [round,levels,extra,original,compact,Nat.add_assoc]

theorem saved_vertices (w : List Bool) :
    (vertices (@family original w)).length =
    (vertices (@family compact w)).length +
      2*w.length * (2^(bitsNeeded w.length + 1) + 2) := by
  rw [@vertex_order original w, @vertex_order compact w]
  simp only [levels,extra,original,compact,Bool.false_eq_true,if_true,if_false,Nat.add_zero]
  have delta (h : Nat) : per (h+1) = per h + (2^(h+1)+2) := by
    unfold per
    rw [Nat.pow_succ 2 (h+1)]
    omega
  unfold size
  rw [delta,Nat.mul_add (2*w.length) (per _)]
  omega
end WalkTree

namespace WalkTree
open TreeReadout

/-- Clipped absolute deviation for integer scores, as in docs/proof.md. -/
def deviation (b x : Nat) :=
  gap (max (2*b) (min (2*b+2) x)) (2*b+1)

def clipped (b : Nat) (xs : Scores) : Nat → Scores
  | 0 => []
  | d+1 => (xs.map (deviation b)).sum :: clipped (b+2) xs d

theorem complement (b : Nat) (xs : Scores) :
    (xs.map (deviation b)).sum + xs.count (b+b+1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.count_cons,List.length_cons]
    simp only [beq_iff_eq]
    rw [deviation,gap]
    split <;> omega

theorem same_cost (x y : Scores) (b d : Nat) (len : x.length = y.length) :
    cost (clipped b x d) (clipped b y d) =
      cost (readout b x d) (readout b y d) := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih =>
    rw [clipped,clipped,readout,readout,cost,cost,ih]
    have u := complement b x
    have v := complement b y
    unfold gap
    omega

theorem clipped_isometry [Layout] (x y : List Bool) (len : x.length = y.length) :
    let d := x.length
    let X := scores (family x) (round d)
    let Y := scores (family y) (round d)
    let b := B (levels d)
    cost (clipped b X d) (clipped b Y d) = D X Y := by
  have equal (w : List Bool) (t : Nat) :
      (scores (family w) t).length = size (levels w.length) w.length := by
    rw [score_map,List.length_map,vertex_order]
  dsimp only
  rw [same_cost _ _ _ _ (by rw [equal,equal,len])]
  exact (exact_cube x y len).2.1
end WalkTree
