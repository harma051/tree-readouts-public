import EdgeNine
import EdgeTen
import RemoteTest
import NoTriple
namespace Distance.Catalog
variable {a b : Change} {n m : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem seen11 : (changes 7).all (sees 11 true)=true := by decide +kernel
theorem seen12 : (changes 6).all (sees 12 true)=true := by decide +kernel
theorem seen13 : (changes 5).all (spots (fun v => !rim 13 v) true)=true := by decide +kernel

set_option maxRecDepth 500
set_option maxHeartbeats 350000

theorem limitCentral (x : a∈changes n) (y : b∈changes m) (v : n+m=18)
 (e : (tags true a.1++tags true b.1).Perm (tags true a.2++tags true b.2)) : m≤10 := by
 have l := atLeast x
 by_cases h : m≤10
 · exact h
 by_cases t : m=13
 · have eq : n=5 := by omega
   subst n
   have avoid {z} (u : z∈trees m) :
       ((tags true z).filter (fun v => !rim m v))=[] := by
     refine List.filter_eq_nil_iff.mpr ?_
     intro w i
     have g : rim m w=true := accepts_large u (by omega) true i
     simp [g]
   have f := e.filter (fun v => !rim m v)
   rw [List.filter_append,List.filter_append,avoid (changeTrees y).1,avoid (changeTrees y).2,
     List.append_nil,List.append_nil] at f
   have seen : (changes 5).all (spots (fun v => !rim m v) true)=true := by rw [t]; exact seen13
   have g := List.all_eq_true.mp seen _ x
   simp only [spots] at g
   rw [List.isPerm_iff.mpr f] at g
   exact False.elim ((by decide : false≠true) g)
 have g : (changes n).all (sees m true)=true := by
   rcases (show n=7 ∧ m=11 ∨ n=6 ∧ m=12 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact seen11
   · exact seen12
 have f := e.filter (probe m true)
 rw [List.filter_append,List.filter_append,avoidTags true (nine (by omega) (by omega) (changeTrees y).1),
   avoidTags true (nine (by omega) (by omega) (changeTrees y).2),List.append_nil,List.append_nil] at f
 have u := List.all_eq_true.mp g _ x
 simp only [sees] at u
 rw [List.isPerm_iff.mpr f] at u
 exact False.elim ((by decide : false≠true) u)

theorem cases18 (x : a∈changes n) (y : b∈changes m) (v : n+m=18) (ord : n≤m)
 (ne : copy a.1 b.2=false) (bad : copy b.1 b.2=false)
 (e : (tags true a.1++tags true b.1).Perm (tags true a.2++tags true b.2)) :
 (trio a.1 b.1 a.2 b.2=true ∨ trio a.2 b.2 a.1 b.1=true) ∨
 (arrangement a.1 b.1 a.2 b.2=true ∨ arrangement a.2 b.2 a.1 b.1=true) := by
 have u := limitCentral x y v e
 rcases (show n=9 ∧ m=9 ∨ n=8 ∧ m=10 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · have t := reverseMove y
   exact .inl (nineMove (a:=a.1) (b:=b.1) (c:=a.2) (d:=b.2) centralNine x t ne e)
 · exact .inr (edgeTen x y bad e)

#print axioms cases18
end Distance.Catalog
