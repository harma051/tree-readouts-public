import Family
/- The graph of a binary tree. The Booleans in a path name vertices only.
A relabeling need not preserve these names, the order of children, or the root. -/
namespace WalkTree
open T TreeReadout

abbrev Path := List Bool
def child (l r : T) (b : Bool) := if b then r else l

def vertices : T → List Path
  | empty => []
  | node _ l r => [] :: ((vertices l).map (false :: ·) ++ (vertices r).map (true :: ·))

def sub : T → Path → T
  | t, [] => t
  | empty, _::_ => empty
  | node _ l r, b::p => sub (child l r b) p

def label (t : T) (p : Path) := root (sub t p)

theorem member (t : T) (p : Path) : p ∈ vertices t ↔ sub t p ≠ empty := by
  induction p generalizing t with
  | nil => cases t <;> simp [vertices,sub]
  | cons b p ih =>
    cases t with
    | empty => simp [vertices,sub]
    | node a l r => cases b <;> simp [vertices,sub,child,ih]

theorem no_duplicates (t : T) : (vertices t).Nodup := by
  induction t with
  | empty => simp [vertices]
  | node a l r il ir =>
    rw [vertices,List.nodup_cons]
    refine ⟨by simp,?_⟩
    unfold List.Nodup
    rw [List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨?_,?_,?_⟩
    · simpa [List.Nodup] using il
    · simpa [List.Nodup] using ir
    · intro x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      simp

theorem traversal (t : T) : (vertices t).map (label t) = vals t := by
  induction t with
  | empty => rfl
  | node a l r il ir =>
    rw [vertices,List.map_cons,List.map_append,List.map_map,List.map_map]
    change a :: ((vertices l).map (label l) ++ (vertices r).map (label r)) = _
    rw [il,ir]; rfl

theorem sub_append (t : T) (p q : Path) : sub t (p++q) = sub (sub t p) q := by
  induction p generalizing t with
  | nil => rw [List.nil_append,sub]
  | cons b p ih =>
    cases t with
    | empty => cases q <;> rfl
    | node a l r => exact ih (child l r b)

theorem snoc (p : Path) (hne : p ≠ []) : ∃ b, p = p.dropLast ++ [b] := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    by_cases e : p = []
    · subst p; exact ⟨a,rfl⟩
    · obtain ⟨b,hb⟩ := ih e
      exact ⟨b,by rw [List.dropLast_cons_of_ne_nil e,List.cons_append,← hb]⟩

theorem parent_mem (g : T) (p : Path) (hp : p ∈ vertices g) :
    p.dropLast ∈ vertices g := by
  by_cases e : p = []
  · subst p; exact hp
  obtain ⟨b,hb⟩ := snoc p e
  rw [member] at hp ⊢
  intro h
  apply hp
  conv => lhs; rw [hb,sub_append,h]
  rfl

def parent (p : Path) : List Path := if p = [] then [] else [p.dropLast]
def down (t : T) (p : Path) (b : Bool) : List Path :=
  if p++[b] ∈ vertices t then [p++[b]] else []
def nbr (t : T) (p : Path) := parent p ++ down t p false ++ down t p true

theorem nbr_spec (g : T) (p q : Path) : q ∈ nbr g p ↔
    (p ≠ [] ∧ q = p.dropLast) ∨ (q ∈ vertices g ∧ ∃ b, q = p ++ [b]) := by
  have up : q ∈ parent p ↔ p ≠ [] ∧ q = p.dropLast := by
    unfold parent; split <;> simp_all
  have dn (b : Bool) : q ∈ down g p b ↔ q ∈ vertices g ∧ q = p++[b] := by
    unfold down
    split
    · simp; intro e; subst q; assumption
    · simp; intro e eq; subst q; contradiction
  rw [nbr,List.mem_append,List.mem_append,up,dn,dn,or_assoc,← and_or_left,Bool.exists_bool]

theorem nbr_vertex (g : T) (p q : Path) (hp : p ∈ vertices g) (hq : q ∈ nbr g p) :
    q ∈ vertices g := by
  rcases (nbr_spec _ _ _).mp hq with ⟨_,rfl⟩ | ⟨e,_⟩
  · exact parent_mem _ _ hp
  · exact e

theorem reverse_edge (g : T) (p q : Path) (hp : p ∈ vertices g) (hq : q ∈ nbr g p) :
    p ∈ nbr g q := by
  rw [nbr_spec] at hq ⊢
  rcases hq with ⟨e,rfl⟩ | ⟨_,b,rfl⟩
  · exact Or.inr ⟨hp,snoc p e⟩
  · exact Or.inl ⟨by simp,by simp⟩

theorem no_loop (g : T) (p : Path) : p ∉ nbr g p := by
  rw [nbr_spec]
  rintro (⟨ne,e⟩ | ⟨_,b,e⟩)
  · have h := congrArg List.length e
    rw [List.length_dropLast] at h
    have z : p.length ≠ 0 := by simpa using ne
    omega
  · have h := congrArg List.length e
    simp at h

theorem simple_bound (g : T) (p : Path) :
    (nbr g p).Nodup ∧ (nbr g p).length ≤ 3 := by
  have ne (b : Bool) : p.dropLast ≠ p++[b] := by
    intro e
    have h := congrArg List.length e
    rw [List.length_dropLast,List.length_append,List.length_singleton] at h
    omega
  unfold nbr parent down
  split <;> split <;> split <;> simp [ne]

inductive Reaches (g : T) : Path → Prop
  | start : [] ∈ vertices g → Reaches g []
  | edge {p q : Path} : Reaches g p → q ∈ nbr g p → Reaches g q

theorem connected (g : T) (p : Path) (hp : p ∈ vertices g) : Reaches g p := by
  by_cases e : p=[]
  · subst p; exact .start hp
  · exact .edge (connected g p.dropLast (parent_mem _ _ hp))
      (reverse_edge g p p.dropLast hp ((nbr_spec _ _ _).mpr (Or.inl ⟨e,rfl⟩)))
termination_by p.length
decreasing_by
  rw [List.length_dropLast]
  have z : p.length ≠ 0 := by simpa using e
  omega

/-- Every nonempty finite vertex set has a vertex with at most one neighbor
inside the set. In particular no cycle can exist. -/
theorem acyclic (g : T) (s : List Path) (hs : s ≠ []) :
    ∃ p ∈ s, ∀ u ∈ s, ∀ v ∈ s, u ∈ nbr g p → v ∈ nbr g p → u = v := by
  have far : ∃ p ∈ s, ∀ q ∈ s, List.length q ≤ p.length := by
    induction s with
    | nil => contradiction
    | cons x xs ih =>
      by_cases e : xs=[]
      · subst xs; exact ⟨x,by simp,by simp⟩
      obtain ⟨y,hy,ma⟩ := ih e
      by_cases le : y.length ≤ x.length
      · exact ⟨x,by simp,by
          intro q hq
          rcases List.mem_cons.mp hq with rfl|hm
          · exact Nat.le_refl _
          · exact Nat.le_trans (ma q hm) le⟩
      · exact ⟨y,List.mem_cons_of_mem _ hy,by
          intro q hq
          rcases List.mem_cons.mp hq with rfl|hm
          · omega
          · exact ma q hm⟩
  obtain ⟨p,hp,ma⟩ := far
  have only (v : Path) (hv : v ∈ s) (he : v ∈ nbr g p) : v = p.dropLast := by
    rcases (nbr_spec _ _ _).mp he with ⟨_,h⟩|⟨_,b,rfl⟩
    · exact h
    · have h := ma _ hv; simp at h; omega
  exact ⟨p,hp,fun u hu v hv a b => (only u hu a).trans (only v hv b).symm⟩
end WalkTree
