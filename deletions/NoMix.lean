import Quarters
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n : Nat}
 {x a v w : V} {y : W}

theorem flankMem : v∈T.flank x ↔ T.below x v ∧ T.ecc x<T.ecc v := by
 refine ⟨(T.flankFacts x).2.2 _,?_⟩
 rintro ⟨h,i⟩
 exact (List.mem_cons.mp ((T.allBelow x).mem_iff.mp (T.subMem.mpr h))).resolve_left
   (fun k => by subst v; omega)

/-- Swapping two equal colors would change a quarter by one.
    Thus a noncentral color split across both halves on the left
    must be confined to one half on the right. -/
theorem sideRigid (m : Match V W) (e : ∀ v, T.Color U (n+2) v (m.f v))
 (ne : ¬T.Isomorphic U) (h : T.nodes.length=price (n+2)) (t : T.top x) (u : U.top y)
 (i : v∈T.flank x) (j : w∉T.flank x)
 (same : T.tone true (n+1) v=T.tone true (n+1) w) :
 U.below y (m.f v) ↔ U.below y (m.f w) := by
 have diff : v≠w := fun k => j (k ▸ i)
 let f := fun z => if z=v then w else if z=w then v else z
 have inv (z) : f (f z)=z := by
   by_cases a : z=v
   · simp [a,f,Ne.symm diff]
   by_cases b : z=w
   · simp [b,f,Ne.symm diff]
   simp [f,a,b]
 let q : Match V W := ⟨m.f ∘ f,f ∘ m.g,fun z => by simp [m.left,inv],
   fun z => by simp [inv,m.right]⟩
 have eq (z) : T.Color U (n+2) z (q.f z) := by
   apply fullColor
   apply Eq.trans _ (toneRecover (e (f z)))
   unfold f
   split
   · subst z; exact same
   split
   · subst z; exact same.symm
   rfl
 let p := fun z => decide (U.below y (m.f z))
 have len : ((T.flank x).filter p).length=((T.flank x).filter (p ∘ f)).length :=
   (exactQuarters m e ne h t u).trans (exactQuarters q eq ne h t u).symm
 have swap : ((T.flank x).erase v).filter (p ∘ f)=((T.flank x).erase v).filter p := by
   apply List.filter_congr
   intro z hz
   have a : z≠v := fun k => (T.flankFacts x).1.not_mem_erase (k ▸ hz)
   have b : z≠w := fun k => j (k ▸ List.mem_of_mem_erase hz)
   simp only [Function.comp_apply,f,if_neg a,if_neg b]
 have k := List.perm_cons_erase i
 rw [(k.filter p).length_eq,(k.filter (p ∘ f)).length_eq,List.filter_cons,List.filter_cons,swap,
   Function.comp_apply,show f v=w by simp [f]] at len
 unfold p at len
 simpa using (show decide (U.below y (m.f v))=decide (U.below y (m.f w)) by
   split at len <;> split at len <;> simp_all only [List.length_cons] <;> omega)

#print axioms sideRigid
end
end Distance.Tree
