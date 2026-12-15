import Std

/-!
Tree readout, integer case. No external library dependencies.
We prove that adding an arbitrary common multiset cannot alter sorted
matching distance, then specialize to the two-center response at each bit.
-/
namespace TreeReadout

abbrev Scores := List Nat
def gap (a b : Nat) := (a - b) + (b - a)

def cost : Scores → Scores → Nat
  | a :: x, b :: y => gap a b + cost x y
  | _, _ => 0

def cut (t : Nat) : Scores → Nat
  | [] => 0
  | a :: x => (if a ≤ t then 1 else 0) + cut t x

def grid : Nat → Scores → Scores → Nat
  | 0, _, _ => 0
  | n+1, x, y => grid n x y + gap (cut n x) (cut n y)

def sorted (x : Scores) := x.mergeSort (fun a b => decide (a ≤ b))
def D (x y : Scores) := cost (sorted x) (sorted y)
abbrev Ordered (x : Scores) := List.Pairwise (· ≤ ·) x

theorem sort_ok (x : Scores) : Ordered (sorted x) := by
  have h := List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega) x
  simpa [Ordered,sorted] using h

theorem perm_cut {x y : Scores} (h : x.Perm y) (t : Nat) : cut t x = cut t y := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [cut, ih]
  | swap => simp only [cut]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem cut_append (t : Nat) (x bg : Scores) :
    cut t (x ++ bg) = cut t x + cut t bg := by
  induction x with
  | nil => simp [cut]
  | cons _ _ ih => simp [cut, ih, Nat.add_assoc]

theorem cut_zero (a t : Nat) (x : Scores)
    (h : ∀ z ∈ x, a ≤ z) (ht : t < a) : cut t x = 0 := by
  induction x with
  | nil => rfl
  | cons z l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [cut, if_neg (by omega), ih h.2]

theorem step_cut (a b t : Nat) (x y : Scores)
    (hx : ∀ z ∈ x, a ≤ z) (hy : ∀ z ∈ y, b ≤ z) :
    gap (cut t (a::x)) (cut t (b::y)) =
      gap (if a ≤ t then 1 else 0) (if b ≤ t then 1 else 0) + gap (cut t x) (cut t y) := by
  simp only [cut, gap]
  have ax := cut_zero a t x hx
  have by' := cut_zero b t y hy
  split <;> split <;> omega

theorem step_num (a b t : Nat) :
    gap (min (t+1) a) (min (t+1) b) =
      gap (min t a) (min t b) + gap (if a ≤ t then 1 else 0) (if b ≤ t then 1 else 0) := by
  unfold gap
  split <;> split <;> omega

theorem grid_cons (n a b : Nat) (x y : Scores)
    (hx : ∀ z ∈ x, a ≤ z) (hy : ∀ z ∈ y, b ≤ z) :
    grid n (a::x) (b::y) = gap (min n a) (min n b) + grid n x y := by
  induction n with
  | zero => simp [grid, gap]
  | succ t ih =>
    rw [grid, ih, step_cut a b t x y hx hy, step_num, grid]
    omega


theorem grid_exact (n : Nat) (x y : Scores)
    (hx : Ordered x) (hy : Ordered y) (len : x.length = y.length)
    (bx : ∀ z ∈ x, z ≤ n) (byy : ∀ z ∈ y, z ≤ n) :
    grid n x y = cost x y := by
  induction x generalizing y with
  | nil =>
    have : y = [] := by simpa using len.symm
    subst y
    clear hx hy len bx byy
    induction n <;> simp_all [grid, gap, cost]
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      unfold Ordered at hx hy
      rw [List.pairwise_cons] at hx hy
      simp only [List.mem_cons, forall_eq_or_imp] at bx byy
      rw [grid_cons n a b x y hx.1 hy.1, Nat.min_eq_right bx.1, Nat.min_eq_right byy.1,
          ih y hx.2 hy.2 (by simpa using len) bx.2 byy.2, cost]

theorem cancel (x y bg : Scores) (hx : Ordered x) (hy : Ordered y)
    (len : x.length = y.length) {u v : Scores}
    (px : u.Perm (x ++ bg)) (py : v.Perm (y ++ bg)) :
    D u v = cost x y := by
  have pu := (List.mergeSort_perm u (fun a b => decide (a ≤ b))).trans px
  have pv := (List.mergeSort_perm v (fun a b => decide (a ≤ b))).trans py
  change (sorted u).Perm _ at pu
  change (sorted v).Perm _ at pv
  let n := (x ++ bg).sum + (y ++ bg).sum
  have bound (l : Scores) : ∀ z ∈ l, z ≤ l.sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      intro z hz
      rw [List.sum_cons]
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · have := ih z hz; omega
  have bx : ∀ z ∈ x ++ bg, z ≤ n := fun z hz => Nat.le_trans (bound _ z hz) (Nat.le_add_right _ _)
  have byy : ∀ z ∈ y ++ bg, z ≤ n := fun z hz => Nat.le_trans (bound _ z hz) (Nat.le_add_left _ _)
  have len' : (sorted u).length = (sorted v).length := by
    rw [pu.length_eq, pv.length_eq]; simp [len]
  unfold D
  rw [← grid_exact n _ _ (sort_ok u) (sort_ok v) len'
        (fun z hz => bx z (pu.mem_iff.mp hz)) (fun z hz => byy z (pv.mem_iff.mp hz)),
      ← grid_exact n x y hx hy len (fun z hz => bx z (List.mem_append_left _ hz))
        (fun z hz => byy z (List.mem_append_left _ hz))]
  suffices ∀ k, grid k (sorted u) (sorted v) = grid k x y from this n
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [grid, grid, ih, perm_cut pu, perm_cut pv, cut_append, cut_append]
    unfold gap
    omega

/-- B is the first incoming port score in the current pair. It advances by two. -/
def centers (B : Nat) : List Bool → Scores
  | [] => []
  | true :: w => (B+B) :: ((B+1)+(B+1)) :: centers (B+2) w
  | false :: w => (B+(B+1)) :: ((B+1)+B) :: centers (B+2) w

def ham : List Bool → List Bool → Nat
  | a::x,b::y => (if a=b then 0 else 1) + ham x y
  | _,_ => 0

theorem center_len (B : Nat) (w : List Bool) : (centers B w).length = 2*w.length := by
  induction w generalizing B with
  | nil => rfl
  | cons a w ih => cases a <;> simp [centers, ih] <;> omega

theorem lower (B : Nat) (w : List Bool) : ∀ z ∈ centers B w, B+B ≤ z := by
  induction w generalizing B with
  | nil => simp [centers]
  | cons a w ih =>
    intro z hz
    cases a <;> simp only [centers, List.mem_cons] at hz <;>
      rcases hz with h | h | h
    all_goals first | omega | (have := ih (B+2) z h; omega)

theorem ordered_centers (B : Nat) (w : List Bool) : Ordered (centers B w) := by
  induction w generalizing B with
  | nil => exact List.Pairwise.nil
  | cons a w ih =>
    have lo := lower (B+2) w
    cases a <;> simp only [Ordered, centers, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    all_goals
      refine ⟨⟨by omega, ?_⟩, ?_, ih _⟩ <;> intro z hz <;> have := lo z hz <;> omega

theorem center_cost (B : Nat) (x y : List Bool) (len : x.length = y.length) :
    cost (centers B x) (centers B y) = 2 * ham x y := by
  induction x generalizing y B with
  | nil => cases y <;> simp_all [cost, centers, ham]
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      have r := ih (B+2) y (by simpa using len)
      cases a <;> cases b <;> simp [centers, cost, gap, r, ham] <;> omega

theorem cube (B : Nat) (bg : Scores) (x y : List Bool) (len : x.length = y.length)
    {u v : Scores} (pu : u.Perm (centers B x ++ bg)) (pv : v.Perm (centers B y ++ bg)) :
    D u v = 2 * ham x y := by
  rw [cancel _ _ _ (ordered_centers B x) (ordered_centers B y)
      (by rw [center_len,center_len,len]) pu pv,center_cost B x y len]

/-- Count scores exactly at each interval midpoint. For integer inputs
    these coordinates are n minus the clipped absolute-deviation coordinates. -/
def readout (B : Nat) (xs : Scores) : Nat → Scores
  | 0 => []
  | d+1 => xs.count (B+B+1) :: readout (B+2) xs d

theorem invariant (B d : Nat) {xs ys : Scores} (h : xs.Perm ys) :
    readout B xs d = readout B ys d := by
  induction d generalizing B with
  | zero => rfl
  | succ d ih => rw [readout, readout, h.count_eq, ih]

theorem absent (B z : Nat) (w : List Bool) (hz : z < B+B) :
    (centers B w).count z = 0 := by
  induction w generalizing B with
  | nil => rfl
  | cons a w ih =>
    cases a <;> rw [centers, List.count_cons_of_ne (by omega),
      List.count_cons_of_ne (by omega), ih _ (by omega)]

theorem skip (B a d : Nat) (xs : Scores) (ha : a < B+B) :
    readout B (a::xs) d = readout B xs d := by
  induction d generalizing B with
  | zero => rfl
  | succ d ih =>
    rw [readout,readout,List.count_cons_of_ne (by omega),ih _ (by omega)]

theorem read_step (B : Nat) (bg : Scores) (a : Bool) (w : List Bool) (d : Nat) :
    readout B (centers B (a::w) ++ bg) (d+1) =
    (bg.count (B+B+1) + (if a then 0 else 2)) ::
    readout (B+2) (centers (B+2) w ++ bg) d := by
  rw [readout, List.count_append]
  cases a <;> simp only [centers, List.cons_append] <;>
    rw [skip _ _ _ _ (by omega),skip _ _ _ _ (by omega)]
  · rw [show B+(B+1) = B+B+1 by omega, show B+1+B = B+B+1 by omega,
        List.count_cons_self, List.count_cons_self, absent _ _ _ (by omega)]
    simp; omega
  · rw [List.count_cons_of_ne (by omega), List.count_cons_of_ne (by omega),
        absent _ _ _ (by omega)]
    simp

theorem read_cost (B : Nat) (bg : Scores) (x y : List Bool) (len : x.length = y.length) :
    cost (readout B (centers B x ++ bg) x.length)
         (readout B (centers B y ++ bg) x.length) = 2*ham x y := by
  induction x generalizing B y with
  | nil => rfl
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      rw [List.length_cons,read_step,read_step,cost,ih _ _ (by simpa using len)]
      cases a <;> cases b <;> simp [ham,gap] <;> omega

theorem isometry (B : Nat) (bg : Scores) (x y : List Bool) (len : x.length = y.length)
    {u v : Scores} (pu : u.Perm (centers B x ++ bg)) (pv : v.Perm (centers B y ++ bg)) :
    cost (readout B u x.length) (readout B v x.length) = D u v := by
  rw [invariant _ _ pu, invariant _ _ pv, read_cost B bg x y len, cube B bg x y len pu pv]

/-! Total walks for operators on lists. The scalar product ignores
unmatched tails (equivalently both lists are zero-padded). -/
def dot : Scores → Scores → Nat
  | a::x, b::y => a*b + dot x y
  | _,_ => 0

def run (A : Scores → Scores) (init : Scores) : Nat → Scores
  | 0 => init
  | n+1 => A (run A init n)

/-- This holds for symmetric adjacency, reading absent inputs as zeros. -/
def Symmetric (A : Scores → Scores) : Prop :=
  ∀ x y, dot (A x) y = dot x (A y)

theorem split_walk (A : Scores → Scores) (h : Symmetric A) (z : Scores) (p q : Nat) :
    dot z (run A z (p+q)) = dot (run A z p) (run A z q) := by
  induction p generalizing q with
  | zero => simp [run]
  | succ p ih =>
    rw [show p+1+q = p+(q+1) by omega, ih, run, run, h]

theorem centers_dot (B k : Nat) (x y : List Bool) (len : x.length = y.length)
    (old bg : Scores) :
    dot (List.replicate (2*x.length) k ++ old) (centers B x ++ bg) =
    dot (List.replicate (2*x.length) k ++ old) (centers B y ++ bg) := by
  induction x generalizing y B with
  | nil => cases y <;> simp_all [centers]
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      rw [List.length_cons,show 2*(x.length+1) = 2*x.length+1+1 by omega,
          List.replicate_succ,List.replicate_succ]
      have e := ih (B+2) y (by simpa using len)
      cases a <;> cases b <;> simp only [centers,List.cons_append,dot,e,Nat.mul_add] <;> omega

/-- The round t in docs/proof.md is s+1. Put centers first in the common indexing.
The three locality conditions are proof obligations for the graph generator. -/
structure Front (A : Scores → Scores) (init : Scores) (s B k : Nat)
    (w : List Bool) (old bg : Scores) : Prop where
  symm : Symmetric A
  before : run A init s = List.replicate (2*w.length) k ++ old
  after : run A init (s+1) = centers B w ++ bg

theorem walk_cube {A C : Scores → Scores} {init old bg : Scores} {s B k : Nat}
    {x y : List Bool} (len : x.length = y.length)
    (a : Front A init s B k x old bg) (c : Front C init s B k y old bg)
    (early : ∀ j ≤ s, run A init j = run C init j) :
    D (run A init (s+1)) (run C init (s+1)) = 2*ham x y ∧
    cost (readout B (run A init (s+1)) x.length)
         (readout B (run C init (s+1)) x.length) = 2*ham x y ∧
    ∀ r ≤ 2*s+1, dot init (run A init r) = dot init (run C init r) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [a.after,c.after]
    exact cube B bg x y len (.refl _) (.refl _)
  · rw [a.after,c.after,read_cost B bg x y len]
  · intro r hr
    by_cases last : r = 2*s+1
    · rw [show r = s+(s+1) by omega, split_walk A a.symm, split_walk C c.symm,
          a.before,c.before,a.after,c.after,← len]
      exact centers_dot B k x y len old bg
    · rw [show r = min r s + (r-s) by omega, split_walk A a.symm, split_walk C c.symm,
          early _ (by omega), early _ (by omega)]

#print axioms cancel
#print axioms cube
#print axioms isometry
#print axioms walk_cube
end TreeReadout
