import Cut
namespace Distance.Tree
open Classical
noncomputable section

variable {V W : Type} {T : Tree V} {U : Tree W} {n k d : Nat}
 {l s a : List V} {r t b : List W}

theorem sameMass (h : (l.map (T.shade (n+1))).Perm (r.map (U.shade (n+1)))) :
 (T.forest (n+1) l).length=(U.forest (n+1) r).length := by
 rw [T.cost _ (n+1) n,U.cost _ (n+1) n]
 have p : (T.forest n l).Perm (U.forest n r) :=
   transport h _ _ (fun _ _ _ _ e => localEq e)
 exact p.length_eq

theorem carry (hl : T.band l k) (hr : U.band r k)
 (p : l.Perm (s++a)) (q : r.Perm (t++b))
 (e : (s.map (T.shade (n+1))).Perm (t.map (U.shade (n+1))))
 (u : ∀ x∈a, ∀ y∈b, T.shade (n+1) x≠U.shade (n+1) y)
 (mass : d≤(T.forest (n+1) a).length) :
 Gap d (T.forest (n+1) l) (U.forest (n+1) r) := by
 let m := T.shade (n+1)
 let j := U.shade (n+1)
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
 refine ⟨f ∘ ancestor k (n+1),?_⟩
 unfold hits
 rw [←T.forestFilter hl,←U.forestFilter hr]
 have pl := (p.filter (f ∘ m)).flatMap_right (T.cluster (n+1))
 have pr := (q.filter (f ∘ j)).flatMap_right (U.cluster (n+1))
 have eq := sameMass z
 unfold forest at eq mass ⊢
 rw [pl.length_eq,pr.length_eq,List.filter_append,List.filter_append,h,w,
    List.append_nil,List.flatMap_append,List.length_append,eq]
 omega

/-- Minimum size of one side of an exchange after canceling all paired inventories. -/
def Rate (T : Tree V) (U : Tree W) (n d : Nat) :=
 ∀ {k l r}, T.band l k → U.band r k →
 (T.forest n l).Perm (U.forest n r) →
 l.length=r.length → 2≤l.length →
 (∀ x∈l, ∀ y∈r, T.shade n x=U.shade n y) →
 (∀ x∈l, ∀ y∈r, ¬(T.cluster n x).Perm (U.cluster n y)) →
 ∀ j, d≤(T.forest j l).length

theorem usualRate (h : Prior T U n) : Rate T U n (price n) :=
 fun a b c e f g i => charge a b c e f g i h

/-- Cancel common records and measure what remains. -/
theorem residual {A : Type} {f : V→A} {g : W→A}
 (ih : Rate T U n d) (hl : T.band l k) (hr : U.band r k)
 (lo : (T.forest n l).Perm (U.forest n r))
 (ne : ¬ (l.map f).Perm (r.map g))
 (common : ∀ x∈l, ∀ y∈r, T.shade n x=U.shade n y)
 (yes : ∀ x y, f x=g y → (T.cluster n x).Perm (U.cluster n y))
 (no : ∀ x∈l, ∀ y∈r, (T.cluster n x).Perm (U.cluster n y) → f x=g y) :
 ∃ s i t j, l.Perm (s++i) ∧ r.Perm (t++j) ∧ (s.map f).Perm (t.map g) ∧
   (∀ x∈i, ∀ y∈j, f x≠g y) ∧ ∀ m, d≤(T.forest m i).length := by
 obtain ⟨s,i,t,j,p,q,e,u,v,len,many⟩ := cut hl hr lo ne yes no
 have x (a) (g : a∈i) : a∈l := p.mem_iff.mpr (List.mem_append_right _ g)
 have y (a) (g : a∈j) : a∈r := q.mem_iff.mpr (List.mem_append_right _ g)
 exact ⟨s,i,t,j,p,q,e,u,ih (hl.rest p) (hr.rest q) v len many
    (fun a h b w => common _ (x a h) _ (y b w))
    (fun a h b w z => u a h b w (no _ (x a h) _ (y b w) z))⟩

theorem trade (ih : Rate T U n d) (hl : T.band l k) (hr : U.band r k)
 (lo : (T.forest n l).Perm (U.forest n r))
 (ne : ¬ (l.map (T.shade (n+1))).Perm (r.map (U.shade (n+1))))
 (common : ∀ x∈l, ∀ y∈r, T.shade n x=U.shade n y)
 (no : ∀ x∈l, ∀ y∈r, (T.cluster n x).Perm (U.cluster n y) →
      T.shade (n+1) x=U.shade (n+1) y) :
 Gap d (T.forest (n+1) l) (U.forest (n+1) r) := by
 obtain ⟨s,i,t,j,p,q,e,u,w⟩ := residual ih hl hr lo ne common (fun _ _ z => localEq z) no
 exact carry hl hr p q e u (w _)

end
end Distance.Tree
