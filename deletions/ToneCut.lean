import Woods
namespace Distance.Tree
open Classical
noncomputable section
variable {full : Bool}
variable {V W : Type} {T : Tree V} {U : Tree W} {n k d : Nat}
 {l s a : List V} {r t b : List W}


/-- Cancel common records that determine the old descendant counts.
    If the records disagree overall, at least two must remain per side. -/
theorem toneCut {A : Type} {f : V→A} {g : W→A}
 (hl : T.band l k) (hr : U.band r k)
 (lo : (T.woods full n l).Perm (U.woods full n r))
 (ne : ¬ (l.map f).Perm (r.map g))
 (yes : ∀ x y, f x=g y → (T.bundle full n x).Perm (U.bundle full n y))
 (no : ∀ x∈l, ∀ y∈r, (T.bundle full n x).Perm (U.bundle full n y) → f x=g y) :
 ∃ s i t j, l.Perm (s++i) ∧ r.Perm (t++j) ∧ (s.map f).Perm (t.map g) ∧
   (∀ x∈i, ∀ y∈j, f x≠g y) ∧ (T.woods full n i).Perm (U.woods full n j) ∧
   i.length=j.length ∧ 2≤i.length := by
 obtain ⟨s,i,t,j,p,q,e,u⟩ := unmatched l r f g
 have w := ((p.flatMap_right _).symm.trans lo).trans (q.flatMap_right _)
 rw [List.flatMap_append,List.flatMap_append] at w
 have m : (T.woods full n s).Perm (U.woods full n t) :=
   transport e _ _ (fun _ _ _ _ z => yes _ _ z)
 have v := peel w m
 have x (a) (g : a∈i) : a∈l := p.mem_iff.mpr (List.mem_append_right _ g)
 have y (a) (g : a∈j) : a∈r := q.mem_iff.mpr (List.mem_append_right _ g)
 have len : i.length=j.length := by
   have h1 := (toneImmediate hl hr lo).length_eq
   have h2 := e.length_eq
   have h3 := p.length_eq
   have h4 := q.length_eq
   simp only [List.length_append,List.length_map] at h1 h2 h3 h4
   omega
 have nz : i≠[] := by
   intro h
   subst i
   obtain rfl := List.eq_nil_of_length_eq_zero len.symm
   rw [List.append_nil] at p q
   exact ne (((p.map _).trans e).trans (q.map _).symm)

 refine ⟨s,i,t,j,p,q,e,u,v,len,?_⟩
 cases i with
 | nil => contradiction
 | cons a i =>
   cases i with
   | cons => simp
   | nil =>
     cases j with
     | nil => simp at len
     | cons b j =>
       have z : j=[] := by simp at len; exact len
       subst j
       change (T.woods full n [a]).Perm (U.woods full n [b]) at v
       rw [T.oneWoods (full:=full),U.oneWoods (full:=full)] at v
       exact False.elim (u _ List.mem_cons_self _ List.mem_cons_self
         (no a (x _ List.mem_cons_self) b (y _ List.mem_cons_self) v))

theorem woodsMass (h : (l.map (T.tone full (n+1))).Perm (r.map (U.tone full (n+1)))) :
 (T.woods full (n+1) l).length=(U.woods full (n+1) r).length := by
 rw [T.woodsCost (full:=full) _ (n+1) n,U.woodsCost (full:=full) _ (n+1) n]
 have p : (T.woods full n l).Perm (U.woods full n r) :=
   transport h _ _ (fun _ _ _ _ e => toneLocal e)
 exact p.length_eq

theorem toneCarry (hl : T.band l k) (hr : U.band r k)
 (p : l.Perm (s++a)) (q : r.Perm (t++b))
 (e : (s.map (T.tone full (n+1))).Perm (t.map (U.tone full (n+1))))
 (u : ∀ x∈a, ∀ y∈b, T.tone full (n+1) x≠U.tone full (n+1) y)
 (mass : d≤(T.woods full (n+1) a).length) :
 Gap d (T.woods full (n+1) l) (U.woods full (n+1) r) := by
 let m := T.tone full (n+1)
 let j := U.tone full (n+1)
 let f (z) := decide (z ∈ a.map m)
 have h : a.filter (f ∘ m)=a := List.filter_eq_self.mpr fun x g =>
   decide_eq_true (List.mem_map.mpr ⟨_,g,rfl⟩)
 have w : b.filter (f ∘ j)=[] := by
   apply List.filter_eq_nil_iff.mpr
   intro y g v
   obtain ⟨x,o,z⟩ := List.mem_map.mp (of_decide_eq_true v : j y ∈ a.map m)
   exact u x o y g z
 have z : ((s.filter (f ∘ m)).map m).Perm ((t.filter (f ∘ j)).map j) := by
   rw [←List.filter_map,←List.filter_map]; exact e.filter _
 refine ⟨f ∘ clipTone k n,?_⟩
 unfold hits
 rw [←T.woodsFilter (full:=full) hl,←U.woodsFilter (full:=full) hr]
 have pl := (p.filter (f ∘ m)).flatMap_right (T.bundle full (n+1))
 have pr := (q.filter (f ∘ j)).flatMap_right (U.bundle full (n+1))
 have eq := woodsMass z
 unfold woods at eq mass ⊢
 rw [pl.length_eq,pr.length_eq,List.filter_append,List.filter_append,h,w,
    List.append_nil,List.flatMap_append,List.length_append,eq]
 omega

end
end Distance.Tree
