import PathRows
namespace Distance.Tree
open Classical Profile
noncomputable section
variable {V : Type} {T : Tree V} {x y : V}

def enriched (T : Tree V) (x z : V) := (T.d x z,T.ecc z)

theorem reverseRows {l : List V} (e : T.ecc x=T.ecc y)
 (p : (l.map (T.coords x y)).Perm (l.map (T.coords y x)))
 (mid : ∀ z∈l, T.d x z=T.d y z → T.line x y z) :
 (l.map (T.enriched x)).Perm (l.map (T.enriched y)) := by
 apply mapped p
 intro z i w j k
 obtain ⟨a,b⟩ := Prod.mk.inj k
 apply Prod.ext a
 change T.ecc z=T.ecc w
 rcases Nat.lt_trichotomy (T.d x z) (T.d y z) with u|u|u
 · have := T.nearer e u
   have t := T.nearer e.symm (show T.d y w<T.d x w by omega)
   rw [T.sym y x] at t; omega
 · have q := T.uniqueLine (mid _ i u) (mid _ j (by omega)) (by omega)
   rw [q]
 · have t := T.nearer e.symm u
   have := T.nearer e (show T.d x w<T.d y w by omega)
   rw [T.sym y x] at t; omega

theorem trimRows (p : T.Color T 1 x y) :
 Balanced ((T.extras x y).map (T.coords x y)) := by
 obtain ⟨_,m,w⟩ := p
 have a := (m.maps T.once T.once (fun _ => iff_of_true (T.all _) (T.all _))).map (T.d y)
 rw [List.map_map,show T.d y ∘ m.f=T.d x from funext fun z => (w z).1.symm] at a
 have c := (((T.parts x y).map _).symm.trans a).trans ((T.parts x y).map _)
 simp only [List.map_append] at c
 unfold Balanced
 rw [List.map_map,List.map_map]
 change ((T.extras x y).map (T.d x)).Perm ((T.extras x y).map (T.d y))
 apply peel c
 apply List.Perm.append
 · have h := (T.axisFlip x y).map Prod.fst
   rw [List.map_map,List.map_map] at h
   exact h
 · apply List.Perm.of_eq
   apply List.map_congr_left
   intro z u
   simpa using (List.mem_filter.mp u).2

theorem firstUpgrade (p : T.Color T 1 x y)
 (h : T.nodes.length≤T.d x y+8)
 (odd : T.d x y%2=1 → T.nodes.length≤T.d x y+6) : T.EC T 1 x y := by
 have eq := (T.axisRows x y).length_eq
 simp only [List.length_map,List.length_range] at eq
 have t := (T.parts x y).length_eq
 simp only [List.length_append] at t
 have rev := mirror (T.extrasFit x y) (trimRows p)
   (by rw [List.length_map]; omega) (by rw [List.length_map]; omega)
 unfold Reverse at rev
 rw [List.map_map] at rev
 have c : (T.nodes.map (T.enriched x)).Perm (T.nodes.map (T.enriched y)) := by
   apply ((T.parts x y).map _).trans
   apply List.Perm.trans _ ((T.parts x y).map _).symm
   simp only [List.map_append]
   refine ((reverseRows p.radius (T.axisFlip x y) (fun _ i _ => T.axisMem.mp i)).append ?_).append
     (reverseRows p.radius rev (fun _ i z => False.elim ((T.extrasMem.mp i).2 z)))
   apply List.Perm.of_eq
   apply List.map_congr_left
   intro z u
   exact Prod.ext (by simpa using (List.mem_filter.mp u).2) rfl
 obtain ⟨f,g,a,b⟩ := assign x y c T.once T.once
 exact ⟨p.radius,⟨f,g,fun v => (a _ (T.all v)).2.1,fun v => (b _ (T.all v)).2.1⟩,
   fun v => Prod.mk.inj (a _ (T.all v)).2.2⟩

/-- Off the connecting path there must be eight extra vertices for even
    distance, and at least six for odd distance. -/
theorem firstSpace (p : T.Color T 1 x y) (no : ¬T.Orbit x y) :
 T.d x y+(if T.d x y%2=0 then 9 else 7)≤T.nodes.length := by
 apply Nat.le_of_not_gt
 intro h
 split at h
 · have a := spaceEC (firstUpgrade p (by omega) (by omega)) no
   change 2*4+1+T.d x y≤T.nodes.length at a
   omega
 · have a := spaceEC (firstUpgrade p (by omega) (by omega)) no
   change 2*4+1+T.d x y≤T.nodes.length at a
   omega

#print axioms firstSpace
end
end Distance.Tree
