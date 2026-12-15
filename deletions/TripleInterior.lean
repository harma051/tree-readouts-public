import FiniteCases
namespace Distance.Catalog
set_option maxHeartbeats 24000000
set_option maxRecDepth 40000
set_option Elab.async false

def check3 (n m k : Nat) := (changes n).all fun a =>
 (changes m).all fun b => (changes k).all fun c => triple false a b c

private theorem u1 : check3 5 5 9 := by decide +kernel
private theorem u2 : check3 5 6 8 := by decide +kernel
private theorem u3 : check3 5 7 7 := by decide +kernel
private theorem u4 : check3 6 6 7 := by decide +kernel

theorem triple19 {n m k : Nat} {x y z : Code × Code}
 (a : x∈changes n) (b : y∈changes m) (c : z∈changes k)
 (u : n≤m) (r : m≤k) (v : n+m+k=19)
 (h : (tags false x.1 ++ (tags false y.1 ++ tags false z.1)).Perm
      (tags false x.2 ++ (tags false y.2 ++ tags false z.2))) :
 copy x.1 y.2 || copy x.1 z.2 || copy y.1 x.2 || copy y.1 z.2 ||
 copy z.1 x.2 || copy z.1 y.2 := by
 have l := atLeast a
 have e : check3 n m k=true := by
   rcases (show n=5 ∧ m=5 ∧ k=9 ∨ n=5 ∧ m=6 ∧ k=8 ∨ n=5 ∧ m=7 ∧ k=7 ∨ n=6 ∧ m=6 ∧ k=7
     by omega) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
   · exact u1
   · exact u2
   · exact u3
   · exact u4
 have w := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp e x a) y b) z c
 have t := scorePerm h
 simp only [List.map_append,sumCat] at t
 simpa [triple,score,Nat.add_assoc,t] using w

#print axioms triple19
end Distance.Catalog
