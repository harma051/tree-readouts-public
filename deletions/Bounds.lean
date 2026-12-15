import MetricLink
namespace Deletion.Play
open Distance

theorem colorsEq (x y n p q) :
 (space x).WC (space y) n p q ↔ Color x y n p q := by
 induction n generalizing p q with
 | zero => simp only [Distance.Tree.WC,Color,sameWalk]
 | succ n ih =>
   rw [Distance.Tree.WC,Color]
   constructor
   · rintro ⟨e,m,h,z⟩
     refine ⟨(ih _ _).mp e,m.f,m.g,m.left,m.right,h,?_⟩
     intro i
     rw [sameWalk,sameWalk]
     exact ⟨(z i).1,(ih _ _).mp (z i).2⟩
   · rintro ⟨e,f,g,a,b,h,z⟩
     refine ⟨(ih _ _).mpr e,⟨f,g,a,b⟩,h,?_⟩
     intro i
     exact ⟨(sameWalk _ _ _).symm.trans ((z i).1.trans (sameWalk _ _ _)),(ih _ _).mpr (z i).2⟩

theorem sameEq (x y n) : (space x).WalkSame (space y) n ↔ SameColors n x y := by
 constructor
 · rintro ⟨m,z⟩
   exact ⟨m.f,m.g,m.left,m.right,fun i => (colorsEq _ _ _ _ _).mp (z i)⟩
 · rintro ⟨f,g,a,b,z⟩
   exact ⟨⟨f,g,a,b⟩,fun i => (colorsEq _ _ _ _ _).mpr (z i)⟩

theorem atMostThree (x p) : walk x p p 2 ≤ 3 := by
 have u (t) : root t (flat 1 t)≤1 := by cases t <;> simp [flat,root]
 rw [degree]
 have e (t v i) (h : i≤1) : value t (tick t (flat 1 t) i) v≤3 := by
   induction t generalizing i with
   | nil => exact nomatch v
   | node a b l r =>
     rcases v with _|(p|p)
     · simp only [value,flat,tick]; have := u a; have := u b; omega
     · exact l p 1 (by decide)
     · exact r p 1 (by decide)
 exact e _ _ _ (by decide)

/-- For every r≥1, the distance-only rule still fails at r-1 on this
    subcubic pair. Even all-length walk labels fail then, and win at r. -/
theorem lower (r : Nat) (hr : 1≤r) :
 ∃ x y, (space x).nodes.length=12*4^r-1 ∧ (space y).nodes.length=12*4^r-1 ∧
 (∀ p, (space x).walks p p 2 ≤ 3) ∧ (∀ q, (space y).walks q q 2 ≤ 3) ∧
 (space x).Same (space y) (r-1) ∧
 (space x).WalkSame (space y) (r-1) ∧ ¬ (space x).WalkSame (space y) r ∧
 ¬ (space x).Isomorphic (space y) ∧ AnySize.certified (2^r) x y := by
 obtain ⟨x,y,a,b,h,e,_,_,z⟩ := sharp r hr
 have u := (sameEq x y _).mpr (h (r-1) (by omega))
 have v := mt (sameEq x y _).mp e
 refine ⟨x,y,?_,?_,?_,?_,Distance.Tree.forget u,u,v,fun i => v (Distance.Tree.invariant i r),z⟩
 · rw [orderEq]; omega
 · rw [orderEq]; omega
 · intro p; rw [←sameWalk]; exact atMostThree _ _
 · intro p; rw [←sameWalk]; exact atMostThree _ _

theorem upper {x y : Deletion.Tree} (n) (h : vertices x≤2^n) (c : SameColors (n+2) x y) :
 (space x).Isomorphic (space y) :=
 Distance.Tree.upper (by rw [orderEq]; exact h) ((sameEq _ _ _).mpr c)

#print axioms lower
#print axioms upper
end Deletion.Play
