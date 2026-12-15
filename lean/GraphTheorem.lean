import Vertices
namespace WalkTree
open T TreeReadout

theorem same_vertices {g h : T} (e : ones g = ones h) : vertices g = vertices h := by
  have invariant (t : T) : vertices (ones t) = vertices t := by
    induction t <;> simp_all [vertices,ones]
  rw [← invariant g,← invariant h,e]

theorem initial_value (g : T) (p : Path) (hp : p ∈ vertices g) :
    label (walk g 0) p = 1 := by
  rw [walk]
  induction p generalizing g with
  | nil => cases g <;> simp_all [vertices,ones,label,root,sub]
  | cons b p ih =>
    cases g with
    | empty => simp [vertices] at hp
    | node a l r =>
      rw [member,sub,← member] at hp
      cases b <;> exact ih _ hp

theorem tick_value (g : T) (p : Path) (ext : Nat) (hp : p ∈ vertices g) :
    label (tick ext g) p =
      (if p=[] then ext else label g p.dropLast) +
      label g (p++[false]) + label g (p++[true]) := by
  induction p generalizing g ext with
  | nil =>
    cases g with
    | empty => simp [vertices] at hp
    | node a l r =>
      simp only [label,sub,tick,List.nil_append,root.eq_2,child]
      cases l <;> cases r <;> rfl
  | cons b p ih =>
    cases g with
    | empty => simp [vertices] at hp
    | node a l r =>
      rw [member,sub,← member] at hp
      have h := ih _ a hp
      have e : label (node a l r) (b::p).dropLast =
          if p = [] then a else label (child l r b) p.dropLast := by
        split
        · subst p; rfl
        · rw [List.dropLast_cons_of_ne_nil (by assumption)]; rfl
      rw [if_neg (by simp),e,List.cons_append,List.cons_append]
      cases b <;> exact h

theorem from_neighbors (g : T) (p : Path) (k : Nat) (hp : p ∈ vertices g) :
    label (walk g (k+1)) p =
      ((nbr g p).map (label (walk g k))).sum := by
  have ev : vertices (walk g k) = vertices g := same_vertices (walk_shape _ _)
  have one (b : Bool) :
      ((down g p b).map (label (walk g k))).sum = label (walk g k) (p++[b]) := by
    unfold down
    split
    · simp
    · rename_i miss
      rw [← ev,member] at miss
      have z := Classical.byContradiction miss
      simp [label,z,root]
  have up : ((parent p).map (label (walk g k))).sum =
      (if p=[] then 0 else label (walk g k) p.dropLast) := by
    unfold parent
    split <;> simp
  rw [walk,tick_value _ _ _ (by rwa [ev]),nbr,List.map_append,List.map_append,
    sumAppend,sumAppend,up,one,one]

theorem score_map (g : T) (k : Nat) :
    scores g k = (vertices g).map (label (walk g k)) := by
  rw [scores,← traversal,same_vertices (walk_shape g k)]

/-- A bijection of the two finite vertex sets preserving all neighbor lists
up to permutation. The function on path names is unrestricted off the graph. -/
def Relabel (g h : T) (f : Path → Path) : Prop :=
  ((vertices g).map f).Perm (vertices h) ∧
  (∀ p ∈ vertices g, ((nbr g p).map f).Perm (nbr h (f p)))

theorem invariant_walks {g h : T} {f : Path → Path} (e : Relabel g h f)
    (p : Path) (hp : p ∈ vertices g) (k : Nat) :
    label (walk g k) p = label (walk h k) (f p) := by
  have hq := e.1.mem_iff.mp (List.mem_map_of_mem hp)
  induction k generalizing p with
  | zero => rw [initial_value _ _ hp,initial_value _ _ hq]
  | succ k ih =>
    rw [from_neighbors g p k hp,from_neighbors h _ k hq]
    have s := (e.2 p hp).map (label (walk h k))
    rw [← sum_perm s,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro q hv
    have mem := nbr_vertex _ _ _ hp hv
    exact ih q mem (e.1.mem_iff.mp (List.mem_map_of_mem mem))

theorem invariant_scores {g h : T} {f : Path → Path} (e : Relabel g h f) (k : Nat) :
    (scores g k).Perm (scores h k) := by
  rw [score_map,score_map]
  have z := e.1.map (label (walk h k))
  rw [List.map_map] at z
  have same : (vertices g).map (label (walk g k)) =
      (vertices g).map (label (walk h k) ∘ f) :=
    List.map_congr_left (fun p hp => invariant_walks e p hp k)
  rw [same]
  exact z

theorem ham0 (x y : List Bool) (len : x.length = y.length) (e : ham x y = 0) :
    x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      simp only [ham] at e
      have h : a=b := by split at e <;> first | assumption | omega
      rw [h,ih y (by simpa using len) (by omega)]

variable [Layout]

theorem rigid_words (x y : List Bool) (len : x.length = y.length)
    (f : Path → Path) (e : Relabel (family x) (family y) f) : x = y := by
  have u := pattern (levels x.length) x.length x rfl (enough _)
  have v := pattern (levels x.length) x.length y len.symm (enough _)
  have p := invariant_scores e (round x.length)
  unfold family round at p
  rw [← len] at p
  have eq := cube _ _ _ _ len u (p.trans v)
  have self := cube _ _ x x rfl u u
  have h0 (w : List Bool) : ham w w = 0 := by
    induction w <;> simp_all [ham]
  rw [h0] at self
  exact ham0 x y len (by omega)

theorem vertex_order (w : List Bool) :
    (vertices (family w)).length = size (levels w.length) w.length := by
  rw [← order,← traversal,List.length_map]

theorem nonempty (w : List Bool) (pos : 0 < w.length) : [] ∈ vertices (family w) := by
  have z := vertex_order w
  have a : 0 < 2*w.length * per (levels w.length) :=
    Nat.mul_pos (by omega) (by unfold per; exact Nat.succ_pos _)
  unfold size at z
  cases h : family w with
  | empty =>
    rw [h,vertices,List.length_nil] at z
    omega
  | node => simp [vertices]

end WalkTree
