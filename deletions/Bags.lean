import Std
namespace Distance
open Classical
noncomputable section
variable {A B C D : Type}

def bag (l : List A) := fun a => l.count a

theorem bagEq {l t : List A} : bag l=bag t ↔ l.Perm t := by
 rw [List.perm_iff_count]; exact ⟨fun h a => congrFun h a,fun h => funext h⟩

theorem countOnce {l : List A} (a : A) (h : l.Nodup) (e : a∈l) : l.count a=1 := by
 induction l with
 | nil => simp at e
 | cons b l ih =>
   rw [List.nodup_cons] at h
   rw [List.count_cons]
   rcases List.mem_cons.mp e with rfl|u
   · simp [List.count_eq_zero_of_not_mem h.1]
   · have z : b≠a := by intro k; rw [k] at h; exact h.1 u
     simp [z,ih h.2 u]

theorem byMem {l t : List A} (a : l.Nodup) (b : t.Nodup) (h : ∀ i, i∈l ↔ i∈t) : l.Perm t := by
 rw [List.perm_iff_count]
 intro i
 by_cases e : i∈l
 · rw [countOnce _ a e,countOnce _ b ((h i).mp e)]
 · rw [List.count_eq_zero_of_not_mem e,List.count_eq_zero_of_not_mem (mt (h i).mpr e)]

theorem cancel {l r s t : List A} (p : (l++r).Perm (s++t)) (q : r.Perm t) : l.Perm s := by
 rw [List.perm_iff_count] at *
 intro i; have h := p i
 rw [List.count_append,List.count_append,q i] at h; omega

theorem extract {l : List A} {a : A} (e : a∈l) : ∃ r, l.Perm (a::r) := by
 obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp e
 exact ⟨s++t,List.perm_middle⟩

theorem takeMatch {l : List A} {r : List B} {f : A→C} {g : B→C} {a : A}
 (h : ((a::l).map f).Perm (r.map g)) :
 ∃ b t, r.Perm (b::t) ∧ f a=g b ∧ (l.map f).Perm (t.map g) := by
 obtain ⟨b,u,z⟩ := List.mem_map.mp (h.mem_iff.mp (show f a ∈ (a::l).map f from List.mem_cons_self))
 obtain ⟨t,m⟩ := extract u
 refine ⟨b,t,m,z.symm,?_⟩
 have w := h.trans (m.map g)
 rw [List.map_cons,List.map_cons,z,List.perm_cons] at w; exact w

theorem transport {l : List A} {r : List B} {f : A→C} {g : B→C}
 (h : (l.map f).Perm (r.map g)) (p : A→List D) (q : B→List D)
 (e : ∀ x∈l, ∀ y∈r, f x=g y → (p x).Perm (q y)) :
 (l.flatMap p).Perm (r.flatMap q) := by
 induction l generalizing r with
 | nil =>
   have z := h.length_eq
   simp at z; have := List.eq_nil_of_length_eq_zero z.symm; subst r; exact .refl _
 | cons a l ih =>
   obtain ⟨b,t,m,u,v⟩ := takeMatch h
   apply List.Perm.trans _ (m.flatMap_right q).symm
   rw [List.flatMap_cons,List.flatMap_cons]
   exact (e a (by simp) b (m.mem_iff.mpr (by simp)) u).append
     (ih v (fun x hx y hy => e x (by simp [hx]) y (m.mem_iff.mpr (by simp [hy]))))

theorem mapped {l : List A} {r : List B} {f : A→C} {g : B→C}
 (h : (l.map f).Perm (r.map g)) (p : A→D) (q : B→D)
 (e : ∀ x∈l, ∀ y∈r, f x=g y → p x=q y) :
 (l.map p).Perm (r.map q) := by
 have z := transport h (fun x => [p x]) (fun y => [q y]) (by
   intro x hx y hy u; dsimp; rw [e x hx y hy u])
 have single {V : Type} (s : List V) (m : V → D) :
    s.flatMap (fun x => [m x]) = s.map m := by
   induction s <;> simp_all
 rw [single,single] at z; exact z

end
end Distance
