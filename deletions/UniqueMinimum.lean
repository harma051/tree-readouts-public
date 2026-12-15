import TwigIso
namespace Distance.Tree
open Classical
noncomputable section
variable {V W X Y : Type} {T : Tree V} {U : Tree W} {R : Tree X} {S : Tree Y} {n : Nat}

/-- All centers together constitute a minimum exchange. -/
theorem minimumDeal (c : T.Same U (n+2)) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price (n+2)) :
 ∃ x y, T.top x ∧ U.top y ∧ T.ecc x=U.ecc y ∧
   Deal T U (n+1) (T.ecc x) (T.row (T.ecc x)) (U.row (U.ecc y)) := by
 have pos : T.nodes≠[] := by intro e; rw [e,List.length_nil,price] at h; omega
 obtain ⟨v,_⟩ := List.exists_mem_of_ne_nil T.nodes pos
 obtain ⟨x,t,_⟩ := T.hasTop v
 have p := fullHistogram c
 obtain ⟨a,r,dist,_⟩ := balancedCenters c ne h t
 have two : 2≤(T.row (T.ecc x)).length := by
   have j : x∈T.row (T.ecc x) := T.inRow.mpr rfl
   have i : a∈T.row (T.ecc x) := T.inRow.mpr (Nat.le_antisymm (r x) (t a))
   have len := List.length_pos_of_mem j
   by_cases z : (T.row (T.ecc x)).length=1
   · obtain ⟨w,g⟩ := List.length_eq_one_iff.mp z
     rw [g,List.mem_singleton] at i j
     have := (T.zero x a).mpr (j.trans i.symm)
     omega
   omega
 obtain ⟨m,e⟩ := c
 have u := (respectsTop m (fun z => (e z).radius) _).mp t
 have d := (e x).radius
 refine ⟨x,m.f x,t,u,d,T.rowBand _,?_,?_,two,?_,?_,by omega⟩
 · rw [d]; exact U.rowBand _
 · exact ((topWoods t rfl _).trans p).trans (topWoods u rfl _).symm
 · intro z i w j q
   have top : T.top z := fun b => by rw [T.inRow.mp i]; exact t b
   have bot : U.top w := fun b => by rw [U.inRow.mp j]; exact u b
   exact disjointAtMinimum ⟨m,e⟩ ne h z w (fullColor (topContext p top bot
     (by rw [T.inRow.mp i,U.inRow.mp j,d]) q))
 · rw [(topWoods (full:=true) t rfl (n+1)).length_eq,List.length_map,h]

/-- Uniqueness of the unordered pair, up to tree isomorphisms, at
    every unrestricted minimum starting at two uniform rounds. -/
theorem uniqueMinimum (c : T.Same U (n+2)) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price (n+2))
 (c' : R.Same S (n+2)) (ne' : ¬R.Isomorphic S) (h' : R.nodes.length=price (n+2)) :
 (T.Isomorphic R ∧ U.Isomorphic S) ∨ (T.Isomorphic S ∧ U.Isomorphic R) := by
 obtain ⟨x,y,t,u,_,a⟩ := minimumDeal c ne h
 obtain ⟨z,w,r,s,_,b⟩ := minimumDeal c' ne' h'
 let d := T.nodes.length+U.nodes.length
 have t' : T.nodes.length≤d := by unfold d; omega
 have u' : U.nodes.length≤d := by unfold d; omega
 rcases a.normal d with ⟨l,q⟩|⟨l,q⟩ <;> rcases b.normal d with ⟨j,g⟩|⟨j,g⟩
 · exact .inl ⟨twigIso t r rfl rfl t' (l.trans j.symm),twigIso u s rfl rfl u' (q.trans g.symm)⟩
 · exact .inr ⟨twigIso t s rfl rfl t' (l.trans g.symm),twigIso u r rfl rfl u' (q.trans j.symm)⟩
 · exact .inr ⟨twigIso t s rfl rfl t' (l.trans g.symm),twigIso u r rfl rfl u' (q.trans j.symm)⟩
 · exact .inl ⟨twigIso t r rfl rfl t' (l.trans j.symm),twigIso u s rfl rfl u' (q.trans g.symm)⟩

theorem uniqueInitialized (c : T.Alike U (n+2)) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price (n+2))
 (c' : R.Alike S (n+2)) (ne' : ¬R.Isomorphic S) (h' : R.nodes.length=price (n+2)) :
 (T.Isomorphic R ∧ U.Isomorphic S) ∨ (T.Isomorphic S ∧ U.Isomorphic R) := by
 obtain ⟨m,e⟩ := c
 obtain ⟨m',e'⟩ := c'
 exact uniqueMinimum ⟨m,fun v => (e v).weaken⟩ ne h ⟨m',fun v => (e' v).weaken⟩ ne' h'

#print axioms uniqueMinimum
#print axioms uniqueInitialized
end
end Distance.Tree
