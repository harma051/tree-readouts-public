import MinimumCenters
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n : Nat}
 {x : V} {y : W}

/-- The vertices on one side of the middle edge, excluding the center. -/
def flank (T : Tree V) (x : V) := (T.kids x).flatMap T.sub

theorem flankFacts (T : Tree V) (x) :
 (T.flank x).Nodup ∧ (T.flank x).length+1=T.size x ∧
 ∀ z∈T.flank x, T.below x z ∧ T.ecc x<T.ecc z := by
 have p := T.allBelow x
 have a := List.nodup_cons.mp (p.nodup (T.distinct _ _))
 refine ⟨a.2,p.length_eq.symm,?_⟩
 intro z i
 have b := T.subMem.mp (p.mem_iff.mpr (List.mem_cons_of_mem _ i))
 have h : T.d x z≠0 := fun e => a.1 (((T.zero _ _).mp e).symm ▸ i)
 exact ⟨b,by unfold below at b; omega⟩

/-- Count noncentral vertices going from the x side to the y side. -/
def crossing (T : Tree V) (U : Tree W) (m : Match V W) (x : V) (y : W) :=
 (T.flank x).filter (fun v => decide (U.below y (m.f v)))

theorem centerTone (m : Match V W) (e : ∀ v, T.Color U (n+2) v (m.f v))
 (ne : ¬T.Isomorphic U) (h : T.nodes.length=price (n+2)) (t : T.top x) (u : U.top y) :
 T.tone true (n+1) x=U.tone true (n+1) y := by
 obtain ⟨a,r,d,z,_,_⟩ := balancedCenters ⟨m,e⟩ ne h t
 have g := (respectsTop m (fun v => (e v).radius) (m.g y)).mpr (by rwa [m.right])
 have w := toneRecover (full:=true) (e (m.g y))
 rw [m.right] at w
 have o : x≠a := by intro f; have := (T.zero x a).mpr f; omega
 rcases twoTops t r o g with j|j
 · rwa [j] at w
 · rw [j] at w
   exact (toneRecover z).trans w

theorem otherSide (t : T.top x) (b : T.top a) (ne : x≠a) :
 T.below a v ↔ ¬T.below x v := by
 constructor
 · exact fun r s => ne (T.uniqueAbove s r (Nat.le_antisymm (t _) (b _)))
 · intro k
   obtain ⟨p,g,j⟩ := T.hasTop v
   rcases twoTops t b ne g with rfl|rfl
   · contradiction
   · exact j

theorem quarterUpper (m : Match V W) (e : ∀ v, T.Color U (n+2) v (m.f v))
 (ne : ¬T.Isomorphic U) (h : T.nodes.length=price (n+2)) (t : T.top x) (u : U.top y) :
 (T.crossing U m x y).length≤price (n+1) := by
 have c : T.Same U (n+2) := ⟨m,e⟩
 obtain ⟨a,b,d,z,_,half⟩ := balancedCenters c ne h t
 have r := centerTone m e ne h t u
 have gap := toneSeparate (toneCharge T U n) r (fun k =>
   disjointAtMinimum c ne h x y (fullColor (topContext (fullHistogram c) t u (toneE r) k)))
 let l := T.crossing U m x y
 have lmem (v) (i : v∈l) : T.below x v ∧ T.ecc x<T.ecc v ∧ U.below y (m.f v) := by
   obtain ⟨j,q⟩ := List.mem_filter.mp i
   have f := (T.flankFacts x).2.2 v j
   exact ⟨f.1,f.2,of_decide_eq_true q⟩
 have lnd : l.Nodup := List.Nodup.sublist List.filter_sublist (T.flankFacts x).1
 have nd : (x::l).Nodup := List.nodup_cons.mpr ⟨fun i => Nat.lt_irrefl _ (lmem _ i).2.1,lnd⟩
 have nd' : (y::l.map m.f).Nodup := by
   apply List.nodup_cons.mpr
   constructor
   · intro g
     obtain ⟨v,i,j⟩ := List.mem_map.mp g
     have := (lmem v i).2.1
     rw [toneE r,(e v).radius,j] at this
     omega
   · exact List.Pairwise.map _ (fun v w k j => k (by
       have := congrArg m.g j; rwa [m.left,m.left] at this)) lnd
 obtain ⟨_,p⟩ := keepPart nd (T.distinct x (fun _ => True)) (by
   intro v i
   apply T.subMem.mpr
   rcases List.mem_cons.mp i with rfl|j
   · exact T.own _
   · exact (lmem _ j).1)
 obtain ⟨_,q⟩ := keepPart nd' (U.distinct y (fun _ => True)) (by
   intro v i
   apply U.subMem.mpr
   rcases List.mem_cons.mp i with rfl|j
   · exact U.own _
   · obtain ⟨w,s,rfl⟩ := List.mem_map.mp j
     exact (lmem _ s).2.2)
 have i := p.map (T.tone true (n+1))
 have j := q.map (U.tone true (n+1))
 rw [List.map_append] at i j
 have f := gap.budget i j (by
   rw [List.map_cons,List.map_cons,List.map_map,r]
   exact List.Perm.cons _ (List.Perm.of_eq (List.map_congr_left (fun v _ => toneRecover (e v)))))
 rw [List.length_map,List.length_cons,T.bundleLen] at f
 rw [price] at h
 change l.length≤_
 omega

/-- For any old-color-preserving bijection, each of the four cells
    cut out by the two central edges contains exactly a quarter
    of the noncentral vertices, even when colors repeat. -/
theorem exactQuarters (m : Match V W) (e : ∀ v, T.Color U (n+2) v (m.f v))
 (ne : ¬T.Isomorphic U) (h : T.nodes.length=price (n+2)) (t : T.top x) (u : U.top y) :
 (T.crossing U m x y).length=price (n+1) := by
 obtain ⟨a,b,d,_,_,half⟩ := balancedCenters ⟨m,e⟩ ne h t
 have q : ∃ z, U.top z ∧ y≠z := by
   have g := respectsTop m (fun v => (e v).radius)
   by_cases s : y=m.f x
   · refine ⟨m.f a,(g _).mp b,?_⟩
     intro j
     have w := congrArg m.g (s.symm.trans j)
     rw [m.left,m.left] at w
     have := (T.zero _ _).mpr w
     omega
   · exact ⟨m.f x,(g _).mp t,s⟩
 obtain ⟨z,v,i⟩ := q
 have partition : ((T.crossing U m x y) ++ (T.crossing U m x z)).Perm (T.flank x) := by
   unfold crossing
   have flip : (T.flank x).filter (fun w => decide (U.below z (m.f w))) =
       (T.flank x).filter (fun w => !decide (U.below y (m.f w))) := by
     apply List.filter_congr
     intro w _
     apply Bool.eq_iff_iff.mpr
     simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
     exact otherSide u v i
   rw [flip]; exact List.filter_append_perm _ _
 have w := partition.length_eq
 rw [List.length_append] at w
 have := quarterUpper m e ne h t u
 have := quarterUpper m e ne h t v
 have := (T.flankFacts x).2.1
 rw [price] at h
 omega

#print axioms exactQuarters
end
end Distance.Tree
