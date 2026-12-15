import Corners
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n : Nat} {x a : V} {y b : W}

theorem twoChildren (m : Match V W) (e : ∀ v, T.Color U (n+2) v (m.f v))
 (ne : ¬T.Isomorphic U) (h : T.nodes.length=price (n+2)) (t : T.top x)
 (u : U.top y) (s : U.top b) (f : y≠b) :
 2≤(T.corner U m x y).length := by
 obtain ⟨a,r,d,z,_,_⟩ := balancedCenters ⟨m,e⟩ ne h t
 have o : x≠a := by intro i; have := (T.zero x a).mpr i; omega
 have l := cornerLive m e ne h t u (toneE (centerTone m e ne h t u))
 have p := diagonal m e t r o u s f (centerTone m e ne h t s)
 have left : T.band (T.corner U m x y) (T.ecc x+1) := fun _ g => (inCorner.mp g).1.2.symm
 have right : T.band (T.corner U m a b) (T.ecc x+1) := by
   intro v i
   rw [←(inCorner.mp i).1.2,Nat.le_antisymm (t a) (r x)]
 have len := (toneImmediate left right p).length_eq
 simp only [List.length_map] at len
 cases i : T.corner U m x y with
 | nil => contradiction
 | cons v vs =>
   cases vs with
   | cons => simp
   | nil =>
     have one : (T.corner U m a b).length=1 := by rw [←len,i]; rfl
     obtain ⟨w,j⟩ := List.length_eq_one_iff.mp one
     have g := inCorner.mp (show v∈T.corner U m x y by simp [i])
     have k := inCorner.mp (show w∈T.corner U m a b by simp [j])
     rw [i,j,T.oneWoods,T.oneWoods] at p
     have same := toneChild g.1 k.1 (toneRecover z) p
     have out : w∉T.flank x := fun a' => (otherSide t r o).mp
       (flankMem.mp (childOnSide k.1)).1 (flankMem.mp a').1
     exact False.elim ((otherSide u s f).mp k.2
       ((sideRigid m e ne h t u (childOnSide g.1) out same).mp g.2))

theorem degreeKids (t : T.top x) (r : T.top a) (o : x≠a) :
 (T.kids x).length+1≤T.deg x := by
 have d := T.centers t r o
 have p : (a::T.kids x).Nodup := by
   refine List.nodup_cons.mpr ⟨?_,T.distinct x (fun i => i=1)⟩
   intro i
   have := (T.kid.mp i).2
   have := r x
   omega
 obtain ⟨l,w⟩ := keepPart p T.once (fun _ _ => T.all _)
 have q : ∀ s : List V, (∀ z∈s, T.d x z=1) → (s.map (T.d x)).count 1=s.length := by
   intro l a
   induction l with
   | nil => rfl
   | cons v l ih =>
     simp [a v List.mem_cons_self,ih (fun z i => a z (List.mem_cons_of_mem _ i))]
 have e := q (a::T.kids x) (by
   intro z i
   rcases List.mem_cons.mp i with rfl|j
   · exact d
   · exact (T.kid.mp j).1)
 rw [deg,(w.map (T.d x)).count_eq 1,List.map_append,List.count_append,e,List.length_cons]
 omega

/-- No minimum pair at r≥2 has a center of degree below five. -/
theorem minimumDegree (c : T.Same U (n+2)) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price (n+2)) (t : T.top x) : 5≤T.deg x := by
 obtain ⟨a,r,d,_⟩ := minimumCentralEdge c ne h t
 obtain ⟨m,e⟩ := c
 have g := respectsTop m (fun v => (e v).radius)
 have u := (g _).mp t
 have s := (g _).mp r
 have f : m.f x≠m.f a := by
   intro k
   have := congrArg m.g k
   rw [m.left,m.left] at this
   contradiction
 have := twoChildren m e ne h t u s f
 have := twoChildren m e ne h t s u (Ne.symm f)
 have len := (cornerSplit T m x u s f).length_eq
 rw [List.length_append] at len
 have := degreeKids t r d
 omega

#print axioms twoChildren
#print axioms minimumDegree
end
end Distance.Tree
