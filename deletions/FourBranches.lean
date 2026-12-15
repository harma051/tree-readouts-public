import TightCorners
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n : Nat} {x a : V}

theorem centerDegreeEq (t : T.top x) (r : T.top a) (o : x≠a) :
 T.deg x=(T.kids x).length+1 := by
 refine Nat.le_antisymm ?_ (degreeKids t r o)
 let p := fun z => T.d x z == 1
 have g : T.deg x=(T.nodes.filter p).length := by
   simp [deg,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,List.filter_map,Function.comp_def,p]
 have z : (a::T.kids x).Nodup := by
   refine List.nodup_cons.mpr ⟨?_,T.distinct x (fun i => i=1)⟩
   intro i
   have := (T.kid.mp i).2
   have := r x
   omega
 have sub : ∀ v∈T.nodes.filter p, v∈a::T.kids x := by
   intro v h
   have e : T.d x v=1 := eq_of_beq (List.mem_filter.mp h).2
   by_cases b : T.ecc x=T.ecc v
   · have top : T.top v := by intro w; rw [←b]; exact t w
     exact List.mem_cons.mpr (.inl ((twoTops t r o top).resolve_left (fun f => by
       have := (T.zero x v).mpr f.symm; omega)))
   · refine List.mem_cons_of_mem _ (T.kid.mpr ⟨e,?_⟩)
     have := t v
     have := T.lip x v
     omega
 obtain ⟨l,w⟩ := keepPart (List.Nodup.sublist List.filter_sublist T.once) z sub
 have := w.length_eq
 rw [List.length_cons,List.length_append] at this
 omega

theorem fourBranches (c : T.Same U (n+2)) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price (n+2)) (t : T.top x) :
 T.deg x=5 ∧ (T.kids x).length=4 ∧ ∀ v∈T.kids x, 2*T.size v=price (n+1) := by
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
 have l := tightCorner m e ne h t u s f
 have q := tightCorner m e ne h t s u (Ne.symm f)
 have p := cornerSplit T m x u s f
 have len := p.length_eq
 rw [List.length_append,l.1,q.1] at len
 rw [centerDegreeEq t r d,←len]
 refine ⟨rfl,rfl,fun v i => ?_⟩
 rcases List.mem_append.mp (p.mem_iff.mpr i) with j|j
 · exact (l.2.2 v j).1
 · exact (q.2.2 v j).1

theorem centerFive (c : T.Same U (n+2)) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price (n+2)) (t : T.top x) :
 T.deg x=5 ∧ (T.kids x).length=4 :=
 ⟨(fourBranches c ne h t).1,(fourBranches c ne h t).2.1⟩

#print axioms centerFive
#print axioms fourBranches
end
end Distance.Tree
