import Isolated
namespace Distance.Catalog
variable {bi : Bool} {x y : Change} {n m : Nat}

theorem reverseMove (e : x∈changes n) : (x.2,x.1)∈changes n := by
 obtain ⟨a,h,k⟩ := List.mem_flatMap.mp e
 obtain ⟨b,t,rfl⟩ := List.mem_map.mp k
 obtain ⟨u,p⟩ := List.mem_filter.mp t
 simp only [different,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at p
 refine changeMem u h p.1.symm ?_
 intro q
 exact Bool.eq_false_iff.mp p.2 (List.isPerm_iff.mpr q.symm)

theorem copySymm {a b} (h : copy a b=true) : copy b a=true := by
 simp only [copy,Bool.and_eq_true,beq_iff_eq,List.isPerm_iff] at *
 exact ⟨h.1.symm,h.2.symm⟩

theorem witness {a : Code} (h : alone n bi a=true) :
 ∃ v∈tags bi a, ∀ {m} {z : Change}, z∈changes m → n≤m → 2*n+m≤21 →
   v∈tags bi z.1 → copy a z.1=true := by
 obtain ⟨v,e,f⟩ := List.any_eq_true.mp h
 obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp f
 refine ⟨v,e,?_⟩
 intro m z b l t k
 by_cases g : n=m
 · subst m
   have u := List.all_eq_true.mp p _ b
   simpa [k] using u
 have o := List.all_eq_true.mp q (m-n-1) (List.mem_range.mpr (by omega))
 rw [show n+(m-n-1)+1=m by omega] at o
 unfold outside at o
 split at o
 · simp [accepts_large (changeTrees b).1 (by omega) bi k] at o
 · have := List.all_eq_true.mp o _ (changeTrees b).1
   simp [k] at this

theorem noThree {a : Swap} {l : List Swap} (many : 2≤l.length)
 (valid : ∀ x∈a::l, x.2∈changes x.1)
 (order : ∀ u∈l, a.1≤u.1)
 (small : ((a::l).map Prod.fst).sum≤21)
 (no : ∀ x∈a::l, ∀ y∈a::l, copy x.2.1 y.2.2=false)
 (balance : ((a::l).flatMap (left bi)).Perm ((a::l).flatMap (right bi))) : False := by
 have least (s : List Swap) (h : s≠[]) (g : ∀ v∈s, a.1≤v.1) :
     a.1≤(s.map Prod.fst).sum := by
   cases s with
   | nil => contradiction
   | cons v s => rw [List.map_cons,List.sum_cons]; have := g v (by simp); omega
 rw [List.map_cons,List.sum_cons] at small
 have bound (v) (i : v∈l) : 2*a.1+v.1≤21 := by
   obtain ⟨s,p⟩ := extract i
   have m := p.length_eq
   rw [List.length_cons] at m
   have r := least s (by intro u; simp [u] at m; omega)
     (fun v j => order v (p.mem_iff.mpr (List.mem_cons_of_mem _ j)))
   have q := sumPerm p Prod.fst
   rw [List.map_cons,List.sum_cons] at q
   omega
 obtain ⟨v,i⟩ := List.exists_mem_of_ne_nil l (by intro t; simp [t] at many)
 have lo := atLeast (valid a List.mem_cons_self)
 have hi : a.1≤7 := by have := bound v i; have := order v i; omega
 have test : isolated a.1 bi=true := by
   have t : isolated a.1 false && isolated a.1 true := by
     rcases (show a.1=5 ∨ a.1=6 ∨ a.1=7 by omega) with e|e|e
     · rw [e]; exact solo5
     · rw [e]; exact solo6
     · rw [e]; exact solo7
   cases bi
   · exact (Bool.and_eq_true_iff.mp t).1
   · exact (Bool.and_eq_true_iff.mp t).2
 have range (u) (h : u∈a::l) : a.1≤u.1 ∧ 2*a.1+u.1≤21 := by
   rcases List.mem_cons.mp h with rfl|j
   · omega
   · exact ⟨order u j,bound u j⟩
 rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp test _ (valid a List.mem_cons_self)) with h|h
 · obtain ⟨z,j,w⟩ := witness h
   obtain ⟨u,t,g⟩ := List.mem_flatMap.mp (balance.mem_iff.mp
     (List.mem_flatMap.mpr ⟨a,List.mem_cons_self,j⟩))
   have e := w (reverseMove (valid u t)) (range u t).1 (range u t).2 g
   exact Bool.eq_false_iff.mp (no _ List.mem_cons_self u t) e
 · obtain ⟨z,j,w⟩ := witness h
   obtain ⟨u,t,g⟩ := List.mem_flatMap.mp (balance.mem_iff.mpr
     (List.mem_flatMap.mpr ⟨a,List.mem_cons_self,j⟩))
   have e := w (valid u t) (range u t).1 (range u t).2 g
   exact Bool.eq_false_iff.mp (no u t _ List.mem_cons_self) (copySymm e)

end Distance.Catalog
