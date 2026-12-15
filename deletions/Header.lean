import Masks
namespace Distance.Catalog

/-- A forest code remembers its order modulo 31. At depth zero the
    row value remembers the order of its own component. -/
theorem header {k n lo : Nat} {x : Code} (small : n<31) (a : x∈gen k n lo) :
 x.d%31=n ∧ ∀ v∈x.rows, 0<v.1 ∧ (v.1=1 → 1≤v.2%31 ∧ v.2%31≤n) := by
 induction k generalizing n lo x with
 | zero =>
   rw [gen] at a; split at a
   · obtain rfl := List.mem_singleton.mp a
     simp_all [empty]
   · contradiction
 | succ k ih =>
   rw [gen] at a; split at a
   · obtain rfl := List.mem_singleton.mp a
     simp_all [empty]
   obtain ⟨i,h,b⟩ := List.mem_flatMap.mp a
   have j := List.mem_range.mp h
   split at b
   · contradiction
   obtain ⟨u,f,g⟩ := List.mem_flatMap.mp b
   obtain ⟨w,t,rfl⟩ := List.mem_map.mp g
   obtain ⟨e,p⟩ := ih (by omega : i<31) f
   obtain ⟨m,q⟩ := ih (by omega : n-(i+1)<31) t
   simp only [cat,plant,List.mem_append,List.mem_cons]
   constructor
   · omega
   intro v r
   rcases r with (rfl|z)|z
   · simp only; omega
   · obtain ⟨z,b,rfl⟩ := List.mem_map.mp z
     have := (p _ b).1
     simp only [liftRow]; omega
   · have := q v z; omega

/-- At depth one in a 13-vertex tree the residue is 13 plus a
    nonzero child order at most 12. The 5-vertex test row has residue 6. -/
theorem outside13 {x : Code} (e : x∈trees 13) : avoids 13 x=true := by
 obtain ⟨a,g,rfl⟩ := List.mem_map.mp e
 obtain ⟨d,h⟩ := header (by decide : 13-1<31) g
 apply List.all_eq_true.mpr
 intro v b
 simp only [plant,List.mem_cons] at b
 rcases b with rfl|b
 · rfl
 obtain ⟨z,t,rfl⟩ := List.mem_map.mp b
 have w := h z t
 have ne : ¬(32*z.1=32 ∧ z.2+32*z.1*(1+32*a.d)=67617) := by
   rintro ⟨u,f⟩
   rw [u] at f
   omega
 change (! (32*z.1 == 32 && z.2+32*z.1*(1+32*a.d) == 67617) && !false)=true
 have q : (32*z.1 == 32 && z.2+32*z.1*(1+32*a.d) == 67617)=false :=
   Bool.eq_false_iff.mpr (fun h => ne ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1,
     beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2⟩)
 rw [q]; rfl

end Distance.Catalog
