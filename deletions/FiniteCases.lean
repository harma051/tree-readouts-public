import Inside
import Outside

namespace Distance.Catalog
variable {n m k : Nat} {x y z : Code × Code}

theorem nine (u : 9≤m) (v : m≤12) {a} (e : a∈trees m) : avoids m a=true := by
 have : (trees m).all (avoids m)=true := by
   by_cases w : m=9
   · subst m; exact outside9
   by_cases t : m=10
   · subst m; exact outside10
   by_cases s : m=11
   · subst m; exact outside11
   rw [show m=12 by omega]; exact outside12
 exact List.all_eq_true.mp this a e

theorem atLeast (a : x∈changes n) : 5≤n := by
 apply Nat.le_of_not_gt
 intro e
 rw [tiny n e] at a
 contradiction

theorem witnessed (u : 9≤m) (v : n+m≤17) (a : x∈changes n) (bi : Bool) :
 sees m bi x=true := by
 have h := atLeast a
 have e : detects n m=true := by
   have g := marks5
   have f := marks6
   have w := marks7
   simp only [Bool.and_eq_true] at g f w
   rcases (show n=5 ∨ n=6 ∨ n=7 ∨ n=8 by omega) with rfl|rfl|rfl|rfl
   · rcases (show m=9 ∨ m=10 ∨ m=11 ∨ m=12 by omega) with rfl|rfl|rfl|rfl
     · exact g.1.1.1
     · exact g.1.1.2
     · exact g.1.2
     · exact g.2
   · rcases (show m=9 ∨ m=10 ∨ m=11 by omega) with rfl|rfl|rfl
     · exact f.1.1
     · exact f.1.2
     · exact f.2
   · rcases (show m=9 ∨ m=10 by omega) with rfl|rfl
     · exact w.1
     · exact w.2
   · rw [show m=9 by omega]; exact marks8
 have z := Bool.and_eq_true_iff.mp (List.all_eq_true.mp e x a)
 cases bi
 · exact z.1
 · exact z.2

theorem avoidTags (bi : Bool) {a} (h : avoids m a=true) :
 ((tags bi a).filter (probe m bi))=[] := by
 refine List.filter_eq_nil_iff.mpr ?_
 intro v g
 obtain ⟨r,b,rfl⟩ := List.mem_map.mp g
 have t := List.all_eq_true.mp h r b
 cases bi <;> simp [adjust] at t ⊢ <;> simp [t]

theorem changeTrees (a : x∈changes n) : x.1∈trees n ∧ x.2∈trees n := by
 obtain ⟨s,e,h⟩ := List.mem_flatMap.mp a
 obtain ⟨t,k,rfl⟩ := List.mem_map.mp h
 exact ⟨e,(List.mem_filter.mp k).1⟩

theorem cannotMix (a : x∈changes n) (b : y∈changes m) (u : 9≤m)
 (v : n+m≤17) (bi : Bool)
 (h : (tags bi x.1 ++ tags bi y.1).Perm (tags bi x.2 ++ tags bi y.2)) : False := by
 have l := atLeast a
 have f := h.filter (probe m bi)
 rw [List.filter_append,List.filter_append,
    avoidTags bi (nine u (by omega) (changeTrees b).1),
    avoidTags bi (nine u (by omega) (changeTrees b).2),
    List.append_nil,List.append_nil] at f
 have g := witnessed u v a bi
 simp only [sees] at g
 rw [List.isPerm_iff.mpr f] at g
 contradiction

theorem scorePerm {s t : List Row} (h : s.Perm t) :
 (s.map weight).sum=(t.map weight).sum := by
 induction h with
 | nil => rfl
 | cons _ _ ih => simp [ih]
 | swap => simp only [List.map_cons,List.sum_cons]; omega
 | trans _ _ u v => exact u.trans v

theorem sumCat (s t : List Nat) : (s++t).sum=s.sum+t.sum := by
 induction s with
 | nil => simp
 | cons a s ih => simp [ih,Nat.add_assoc]

theorem twoCase (a : x∈changes n) (b : y∈changes m) (u : n≤m)
 (v : n+m≤17) (bi : Bool)
 (h : (tags bi x.1 ++ tags bi y.1).Perm (tags bi x.2 ++ tags bi y.2)) :
 copy x.1 y.2=true := by
 by_cases r : 9≤m
 · exact False.elim (cannotMix a b r v bi h)
 have l := atLeast a
 have f : smallTest (m-5)=true := by
   rcases (show m=5 ∨ m=6 ∨ m=7 ∨ m=8 by omega) with rfl|rfl|rfl|rfl
   · exact group5
   · exact group6
   · exact group7
   · exact group8
 have t : pairTest n m=true := by
   have g := List.all_eq_true.mp f (n-5) (List.mem_range.mpr (by omega))
   rwa [Nat.sub_add_cancel l,Nat.sub_add_cancel (by omega : 5≤m)] at g
 have g := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp t x a) y b)
 have w : twins bi x y=true := by cases bi; exact g.1; exact g.2
 have e := scorePerm h
 simp only [List.map_append,sumCat] at e
 simpa [twins,score,e] using w

set_option maxHeartbeats 8000000 in
private theorem extras :
 threeTest 5 5 8 && threeTest 5 6 7 && threeTest 6 6 6 := by decide +kernel

theorem tripleCase (a : x∈changes n) (b : y∈changes m) (c : z∈changes k)
 (u : n≤m) (r : m≤k) (v : n+m+k≤18) (bi : Bool)
 (h : (tags bi x.1 ++ (tags bi y.1 ++ tags bi z.1)).Perm
      (tags bi x.2 ++ (tags bi y.2 ++ tags bi z.2))) :
 copy x.1 y.2 || copy x.1 z.2 || copy y.1 x.2 || copy y.1 z.2 ||
 copy z.1 x.2 || copy z.1 y.2 := by
 have g := groups
 simp only [Bool.and_eq_true] at g
 have l := atLeast a
 have e : threeTest n m k=true := by
   have t := extras
   simp only [Bool.and_eq_true] at t
   rcases (show n=5 ∨ n=6 ∧ m=6 ∧ k=6 by omega) with rfl|⟨rfl,rfl,rfl⟩
   · rcases (show m=5 ∧ k=5 ∨ m=5 ∧ k=6 ∨ m=5 ∧ k=7 ∨ m=6 ∧ k=6 ∨
         m=5 ∧ k=8 ∨ m=6 ∧ k=7 by omega)
         with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
     · exact g.1.1.1
     · exact g.1.1.2
     · exact g.1.2
     · exact g.2
     · exact t.1.1
     · exact t.1.2
   · exact t.2
 have f := Bool.and_eq_true_iff.mp (List.all_eq_true.mp
   (List.all_eq_true.mp (List.all_eq_true.mp e x a) y b) z c)
 have w : triple bi x y z=true := by cases bi; exact f.1; exact f.2
 have t := scorePerm h
 simp only [List.map_append,sumCat] at t
 simpa [triple,score,Nat.add_assoc,t] using w

end Distance.Catalog
