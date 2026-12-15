import CappedLaw
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {full : Bool}

/-- Above the seed level a minimum exchange has exactly two roots in a
    single class. Each branch has half the total size. -/
theorem tightExchange (hl : T.band l k) (hr : U.band r k)
 (lo : (T.woods full (n+1) l).Perm (U.woods full (n+1) r))
 (no : ∀ x∈l, ∀ y∈r, ¬(T.bundle full (n+1) x).Perm (U.bundle full (n+1) y))
 (x : V) (u : x∈l) :
 price (n+2) ≤ (T.woods full (n+1) l).length ∧
 ((T.woods full (n+1) l).length ≤ price (n+2) →
   l.length=2 ∧ 2*T.size x=price (n+2) ∧
   ∀ v∈l, T.tone full (n+1) v=T.tone full (n+1) x) := by
 let p : Tone (n+1) → Bool := fun z => decide (z=T.tone full (n+1) x)
 let i := l.filter (p ∘ T.tone full (n+1))
 let j := r.filter (p ∘ U.tone full (n+1))
 have left := hl.filter (p ∘ T.tone full (n+1))
 have right := hr.filter (p ∘ U.tone full (n+1))
 have eq : (T.woods full (n+1) i).Perm (U.woods full (n+1) j) := by
   rw [T.woodsFilter (full:=full) hl,U.woodsFilter (full:=full) hr]
   exact lo.filter _
 have w := (toneImmediate left right eq).length_eq
 simp only [List.length_map] at w
 have g : i≠[] := List.ne_nil_of_mem (show x∈i from List.mem_filter.mpr ⟨u,by simp [p]⟩)
 have h : ∀ z∈i, ∀ y∈j, ¬(T.bundle full (n+1) z).Perm (U.bundle full (n+1) y) :=
   fun z v y t => no _ (List.mem_filter.mp v).1 _ (List.mem_filter.mp t).1
 have common : ∀ z∈i, ∀ y∈j, T.tone full (n+1) z=U.tone full (n+1) y := by
   intro z v y t
   exact (of_decide_eq_true (List.mem_filter.mp v).2 : T.tone full (n+1) z=T.tone full (n+1) x).trans
     (of_decide_eq_true (List.mem_filter.mp t).2).symm
 have t := tonePayRoots left right eq w (twoLeft g w eq h) common
   (fun z v y t => toneSeparate (toneCharge T U n) (common z v y t) (h z v y t)) (n+1)

 change 4*price (n+1)+i.length ≤ (T.woods full (n+1) i).length at t
 have sub : (T.woods full (n+1) i).length ≤ (T.woods full (n+1) l).length := by
   rw [T.woodsFilter (full:=full) hl]
   exact List.filter_sublist.length_le
 have two := twoLeft g w eq h
 rw [price]
 refine ⟨by omega,fun tight => ?_⟩
 have size : (T.woods full (n+1) i).length=(T.woods full (n+1) l).length := by omega
 have count : i.length=2 := by omega
 have same : i=l := by
   have a : (T.woods full (n+1) i).Perm (T.woods full (n+1) l) := by
     rw [T.woodsFilter (full:=full) hl] at size ⊢
     rw [List.Sublist.eq_of_length_le List.filter_sublist (Nat.le_of_eq size.symm)]
   have b := (toneImmediate left hl a).length_eq
   simp only [List.length_map] at b
   exact List.Sublist.eq_of_length_le List.filter_sublist (Nat.le_of_eq b.symm)
 have label (v) (e : v∈l) : T.tone full (n+1) v=T.tone full (n+1) x :=
   of_decide_eq_true (List.mem_filter.mp (show v∈i by rwa [same])).2
 rw [same] at count t
 have cost : (T.woods full (n+1) l).length=2*T.size x := by
   rw [woods,lengthFlat (s:=T.size x) (fun b e => (T.bundleLen (full:=full) _ b).trans
     (toneSize (label b e))),count]
 exact ⟨count,by omega,label⟩

#print axioms tightExchange
end
end Distance.Tree
