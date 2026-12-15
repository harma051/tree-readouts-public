import CommonPart
import UniformOrbits

namespace Distance.Tree
open Classical
noncomputable section
variable {V : Type} {T : Tree V} {a b x y z : V}

theorem belowChain (p : T.below a x) (q : T.below x z) :
 T.below a z ∧ T.d a x+T.d x z=T.d a z := by
 have := T.tri a x z
 have := T.lip a z
 unfold below at *
 omega

theorem interiorPath (e : a≠b) :
 ∃ l : List V, l.Nodup ∧ l.length+1=T.d a b ∧
   ∀ v∈l, v≠a ∧ v≠b ∧ T.d a v+T.d v b=T.d a b := by
 induction s : T.d a b using Nat.strongRecOn generalizing a with
 | ind n ih =>
   obtain ⟨z,u,w⟩ := T.step a b e
   by_cases q : z=b
   · subst z
     exact ⟨[],by simp,by simp [←s,u],by simp⟩
   obtain ⟨l,p,k,h⟩ := ih _ (show T.d z b<n by omega) q rfl
   have aux (v) (g : v∈l) : T.d a v+T.d v b=n := by
     have := (h _ g).2.2
     have := T.tri a z v
     have := T.tri a v b
     omega
   refine ⟨z::l,List.nodup_cons.mpr ⟨fun i => (h _ i).1 rfl,p⟩,by rw [List.length_cons]; omega,?_⟩
   intro v g
   rcases List.mem_cons.mp g with rfl|i
   · exact ⟨fun f => by have := (T.zero _ _).mpr f.symm; omega,q,by omega⟩
   · refine ⟨?_,(h _ i).2.1,aux v i⟩
     intro eq
     subst v
     have := (h _ i).2.2
     omega

theorem sideAway (eq : T.ecc a=T.ecc b) (e : x≠a)
 (onPath : T.d a x+T.d x b=T.d a b) : ¬ T.below a x := by
 intro hx
 obtain ⟨z,p,q⟩ := T.decompose hx (Ne.symm e)
 have h : ¬ T.below z b := by unfold below; have := p.2; omega
 have := (T.direction p b).resolve_right h
 have := (T.descendant p q).2
 have := T.tri z x b
 omega

/-- Disjoint descendant sets leave room for the open path between the roots. -/
theorem roomDist (eq : T.ecc a=T.ecc b) (e : a≠b) :
 T.size a+T.size b+T.d a b≤T.nodes.length+1 := by
 obtain ⟨l,p,k,h⟩ := interiorPath (T:=T) e
 have d : (T.sub a ++ T.sub b ++ l).Nodup := by
   apply List.pairwise_append.mpr
   refine ⟨List.pairwise_append.mpr ⟨T.distinct _ _,T.distinct _ _,?_⟩,p,?_⟩
   · intro x u y v t
     subst y
     exact e (T.uniqueAbove (T.subMem.mp u) (T.subMem.mp v) eq)
   · intro x u y v t
     subst y
     obtain ⟨f,g,w⟩ := h _ v
     rcases List.mem_append.mp u with i|i
     · exact sideAway eq f w (T.subMem.mp i)
     · exact sideAway eq.symm g (by rw [T.sym b x,T.sym x a,T.sym b a,Nat.add_comm]; exact w)
         (T.subMem.mp i)
 obtain ⟨s,w⟩ := keepPart d T.once (fun _ _ => T.all _)
 have := w.length_eq
 simp only [List.length_append] at this
 unfold size; omega

/-- A path from an ancestor to an endpoint, in order from the endpoint up. -/
theorem chainList (p : T.below a x) :
 ∃ l : List V, l.Nodup ∧ l.length=T.d a x+1 ∧
   (∀ v∈l, T.below a v ∧ T.below v x) ∧
   l.map T.ecc=(List.range (T.d a x+1)).map (fun i => T.ecc x-i) := by
 induction s : T.d a x using Nat.strongRecOn generalizing a with
 | ind n ih =>
   by_cases e : a=x
   · subst a
     rw [(T.zero _ _).mpr rfl] at s
     subst n
     exact ⟨[x],by simp,rfl,by simp [T.own],rfl⟩
   obtain ⟨b,g,w⟩ := T.decompose p e
   have := (T.descendant g w).2
   obtain ⟨l,t,h,f,r⟩ := ih _ (show T.d b x<n by omega) w rfl
   have z : a∉l := by
     intro k
     have u := (f _ k).1
     have := g.2
     unfold below at u
     omega
   refine ⟨l++[a],List.pairwise_append.mpr ⟨t,by simp,?_⟩,by simp; omega,?_,?_⟩
   · intro v i j k
     obtain rfl := List.mem_singleton.mp k
     intro r; exact z (r ▸ i)
   · intro v i
     rcases List.mem_append.mp i with j|j
     · exact ⟨(T.descendant g (f v j).1).1,(f v j).2⟩
     · obtain rfl := List.mem_singleton.mp j
       exact ⟨T.own _,p⟩
   · rw [List.map_append,r,List.range_succ (n:=n),List.map_append,
       show T.d b x+1=n by omega,List.map_singleton,List.map_singleton]
     have l' : T.ecc x-n=T.ecc a := by unfold below at p; omega
     rw [l']

end
end Distance.Tree
