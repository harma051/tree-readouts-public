import Header
import FiniteCases
namespace Distance.Catalog
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def testInterior (q : Nat) := (changes (18-q)).all (sees q false)
private theorem t10 : testInterior 10=true := by decide +kernel
private theorem t11 : testInterior 11=true := by decide +kernel
private theorem t12 : testInterior 12=true := by decide +kernel
private theorem t13 : testInterior 13=true := by decide +kernel

/-- In an interior exchange of total order 18, a pair of unequal
    orders leaves a visible row. The larger component never supplies it. -/
theorem evenSplit {n m} {x y : Code × Code} (a : x∈changes n) (b : y∈changes m)
 (u : n≤m) (v : n+m=18)
 (h : (tags false x.1 ++ tags false y.1).Perm (tags false x.2 ++ tags false y.2)) :
 n=9 ∧ m=9 := by
 by_cases small : m≤9
 · omega
 have l := atLeast a
 have avoid {z} (e : z∈trees m) : avoids m z=true := by
   by_cases big : m=13
   · subst m; exact outside13 e
   exact nine (by omega) (by omega) e
 have test : testInterior m=true := by
   rcases (show m=10 ∨ m=11 ∨ m=12 ∨ m=13 by omega) with rfl|rfl|rfl|rfl
   · exact t10
   · exact t11
   · exact t12
   · exact t13
 unfold testInterior at test
 rw [show 18-m=n by omega] at test
 have g := List.all_eq_true.mp test x a
 have f := h.filter (probe m false)
 rw [List.filter_append,List.filter_append,avoidTags false (avoid (changeTrees b).1),
   avoidTags false (avoid (changeTrees b).2),List.append_nil,List.append_nil] at f
 simp only [sees] at g
 rw [List.isPerm_iff.mpr f] at g
 contradiction

#print axioms evenSplit
end Distance.Catalog
