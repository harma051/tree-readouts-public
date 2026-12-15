import Masks
namespace Distance.Catalog
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def slice (q i : Nat) :=
 (gen (q-1) i 0).all fun c => (gen (q-1) (q-1-(i+1)) i).all fun r =>
   avoids q (plant (cat (plant c) r))

theorem bySlice {x : Code} {q : Nat} (h : x∈trees q) (u : 2≤q)
 (g : ∀ i, i<q-1 → slice q i = true) : avoids q x=true := by
 obtain ⟨a,b,rfl⟩ := List.mem_map.mp h
 cases q with
 | zero => omega
 | succ j =>
   rw [gen,if_neg (by omega)] at b
   obtain ⟨i,t,s⟩ := List.mem_flatMap.mp b
   simp only [Nat.not_lt_zero,if_false] at s
   obtain ⟨c,l,v⟩ := List.mem_flatMap.mp s
   obtain ⟨r,w,rfl⟩ := List.mem_map.mp v
   exact List.all_eq_true.mp (List.all_eq_true.mp (g i (List.mem_range.mp t)) c l) r w

theorem outside9 : (trees 9).all (avoids 9)=true := by decide +kernel
theorem outside10 : (trees 10).all (avoids 10)=true := by decide +kernel
private theorem test11_0 : slice 11 0=true := by decide +kernel
private theorem test11_1 : slice 11 1=true := by decide +kernel
private theorem test11_2 : slice 11 2=true := by decide +kernel
private theorem test11_3 : slice 11 3=true := by decide +kernel
private theorem test11_4 : slice 11 4=true := by decide +kernel
private theorem test11_5 : slice 11 5=true := by decide +kernel
private theorem test11_6 : slice 11 6=true := by decide +kernel
private theorem test11_7 : slice 11 7=true := by decide +kernel
private theorem test11_8 : slice 11 8=true := by decide +kernel
private theorem test11_9 : slice 11 9=true := by decide +kernel

theorem outside11 : (trees 11).all (avoids 11)=true := by
 apply List.all_eq_true.mpr
 intro x h
 apply bySlice h (by decide)
 intro i b
 by_cases u0 : i=0
 · subst i; exact test11_0
 by_cases u1 : i=1
 · subst i; exact test11_1
 by_cases u2 : i=2
 · subst i; exact test11_2
 by_cases u3 : i=3
 · subst i; exact test11_3
 by_cases u4 : i=4
 · subst i; exact test11_4
 by_cases u5 : i=5
 · subst i; exact test11_5
 by_cases u6 : i=6
 · subst i; exact test11_6
 by_cases u7 : i=7
 · subst i; exact test11_7
 by_cases u8 : i=8
 · subst i; exact test11_8
 by_cases u9 : i=9
 · subst i; exact test11_9
 omega

private theorem test12_0 : slice 12 0=true := by decide +kernel
private theorem test12_1 : slice 12 1=true := by decide +kernel
private theorem test12_2 : slice 12 2=true := by decide +kernel
private theorem test12_3 : slice 12 3=true := by decide +kernel
private theorem test12_4 : slice 12 4=true := by decide +kernel
private theorem test12_5 : slice 12 5=true := by decide +kernel
private theorem test12_6 : slice 12 6=true := by decide +kernel
private theorem test12_7 : slice 12 7=true := by decide +kernel
private theorem test12_8 : slice 12 8=true := by decide +kernel
private theorem test12_9 : slice 12 9=true := by decide +kernel
private theorem test12_10 : slice 12 10=true := by decide +kernel

theorem outside12 : (trees 12).all (avoids 12)=true := by
 apply List.all_eq_true.mpr
 intro x h
 apply bySlice h (by decide)
 intro i b
 by_cases u0 : i=0
 · subst i; exact test12_0
 by_cases u1 : i=1
 · subst i; exact test12_1
 by_cases u2 : i=2
 · subst i; exact test12_2
 by_cases u3 : i=3
 · subst i; exact test12_3
 by_cases u4 : i=4
 · subst i; exact test12_4
 by_cases u5 : i=5
 · subst i; exact test12_5
 by_cases u6 : i=6
 · subst i; exact test12_6
 by_cases u7 : i=7
 · subst i; exact test12_7
 by_cases u8 : i=8
 · subst i; exact test12_8
 by_cases u9 : i=9
 · subst i; exact test12_9
 by_cases u10 : i=10
 · subst i; exact test12_10
 omega

end Distance.Catalog
