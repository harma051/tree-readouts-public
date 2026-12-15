import Forests
namespace Distance.Tree
open Classical
noncomputable section

variable {V W : Type} {T : Tree V} {U : Tree W} {n k d : Nat}
 {l s a : List V} {r t b : List W}


/-- Cancel common records that determine the old descendant counts.
    If the records disagree overall, at least two must remain per side. -/
theorem cut {A : Type} {f : V→A} {g : W→A}
 (hl : T.band l k) (hr : U.band r k)
 (lo : (T.forest n l).Perm (U.forest n r))
 (ne : ¬ (l.map f).Perm (r.map g))
 (yes : ∀ x y, f x=g y → (T.cluster n x).Perm (U.cluster n y))
 (no : ∀ x∈l, ∀ y∈r, (T.cluster n x).Perm (U.cluster n y) → f x=g y) :
 ∃ s i t j, l.Perm (s++i) ∧ r.Perm (t++j) ∧ (s.map f).Perm (t.map g) ∧
   (∀ x∈i, ∀ y∈j, f x≠g y) ∧ (T.forest n i).Perm (U.forest n j) ∧
   i.length=j.length ∧ 2≤i.length := by
 obtain ⟨s,i,t,j,p,q,e,u⟩ := unmatched l r f g
 have w := ((p.flatMap_right _).symm.trans lo).trans (q.flatMap_right _)
 rw [List.flatMap_append,List.flatMap_append] at w
 have m : (T.forest n s).Perm (U.forest n t) :=
   transport e _ _ (fun _ _ _ _ z => yes _ _ z)
 have v := peel w m
 have x (a) (g : a∈i) : a∈l := p.mem_iff.mpr (List.mem_append_right _ g)
 have y (a) (g : a∈j) : a∈r := q.mem_iff.mpr (List.mem_append_right _ g)
 have len : i.length=j.length := by
   have h1 := (immediate hl hr lo).length_eq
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
       change (T.forest n [a]).Perm (U.forest n [b]) at v
       rw [T.oneForest,U.oneForest] at v
       exact False.elim (u _ List.mem_cons_self _ List.mem_cons_self
         (no a (x _ List.mem_cons_self) b (y _ List.mem_cons_self) v))

theorem band.rest {i : List V} (hl : T.band l k) (p : l.Perm (s++i)) : T.band i k :=
 fun _ e => hl _ (p.mem_iff.mpr (List.mem_append_right _ e))

theorem trim (T : Tree V) (n x) :
 (T.cluster n x).Perm (T.shade n x :: T.forest n (T.kids x)) := by
 have u := (T.allBelow x).map (T.shade n)
 rw [List.map_cons,List.map_flatMap] at u; exact u

theorem trimLen (T : Tree V) (n x) :
 (T.forest n (T.kids x)).length+1=T.size x := by
 rw [←T.clusterLen n,(T.trim n x).length_eq,List.length_cons]

/-- The common root in each histogram costs an additional vertex.
    Apply the overlap bound only to the remaining entries. -/
theorem pay (hl : T.band l k) (hr : U.band r k)
 (lo : (T.forest (n+1) l).Perm (U.forest (n+1) r))
 (len : l.length=r.length) (many : 2≤l.length)
 (common : ∀ x∈l, ∀ y∈r, T.shade (n+1) x=U.shade (n+1) y)
 (far : ∀ x∈l, ∀ y∈r, Gap d (T.cluster (n+1) x) (U.cluster (n+1) y))
 (j : Nat) :
 4*d+2 ≤ (T.forest j l).length := by
 have live : ∃ a, a∈r := by
   cases r with
   | nil => rw [List.length_nil] at len; omega
   | cons a r => exact ⟨a,List.mem_cons_self⟩
 obtain ⟨a,h⟩ := live
 have width (b) (g : b∈l) := sizeEq (common _ g _ h)
 have v := peel (((T.expand _ _).symm.trans lo).trans (U.expand _ _)) (immediate hl hr lo)
 let f := fun x => T.forest (n+1) (T.kids x)
 let g := fun y => U.forest (n+1) (U.kids y)
 have v' : (l.flatMap f).Perm (r.flatMap g) := by
   unfold forest children at v
   rw [List.flatMap_assoc,List.flatMap_assoc] at v; exact v
 have w : ∀ x∈l, (f x).length=U.size a-1 := by
   intro x e
   unfold f; rw [←width _ e,←T.trimLen (n+1)]
   omega
 have bound := quadruple (d:=d) (by intro z; subst l; simp at many) len v' w (by
   intro x i y j
   obtain ⟨p,e⟩ := (far x i y j).change (T.trim _ _) (U.trim _ _)
   refine ⟨p,?_⟩
   rw [common x i y j] at e
   unfold hits at *
   rw [List.filter_cons,List.filter_cons] at e
   unfold f g; split at e
   · simp only [List.length_cons] at e; omega
   · exact e)
 rw [forest,lengthFlat (s:=U.size a) (fun b i => (T.clusterLen _ b).trans (width b i))]
 have pos := U.trimLen j a
 have eq : U.size a=U.size a-1+1 := by omega
 conv => rhs; rhs; rw [eq]
 rw [Nat.mul_succ]; omega

theorem bulky (T : Tree V) (l : List V) (h : ∀ x∈l, 2≤T.size x) (j) :
 2*l.length≤(T.forest j l).length := by
 induction l with
 | nil => simp [forest]
 | cons x l ih =>
   have a := h x List.mem_cons_self
   have b := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
   unfold forest at *
   rw [List.flatMap_cons,List.length_append,T.clusterLen,List.length_cons]
   omega

theorem tiny (T : Tree V) (x) (a : ¬2≤T.size x) :
 (T.cluster 0 x).Perm [T.shade 0 x] := by
 have h := T.trimLen 0 x
 have u := T.trim 0 x
 rw [List.eq_nil_of_length_eq_zero (by omega : (T.forest 0 (T.kids x)).length=0)] at u
 exact u

theorem cost (T : Tree V) (l : List V) (j n) :
 (T.forest j l).length=(T.forest n l).length := by
 induction l with
 | nil => rfl
 | cons x l ih =>
   unfold forest at *
   rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,
     T.clusterLen,T.clusterLen,ih]

/-- At least two unmatched roots per side, and on one side none is a leaf. -/
theorem firstPay (hl : T.band l k) (hr : U.band r k)
 (lo : (T.forest 0 l).Perm (U.forest 0 r))
 (len : l.length=r.length) (many : 2≤l.length)
 (no : ∀ x∈l, ∀ y∈r, ¬(T.cluster 0 x).Perm (U.cluster 0 y)) (j) :
 4 ≤ (T.forest j l).length := by
 by_cases h : ∀ x∈l, 2≤T.size x
 · have := T.bulky l h j; omega
 obtain ⟨x,e⟩ := Classical.not_forall.mp h
 obtain ⟨u,v⟩ := Classical.not_imp.mp e
 have right : ∀ y∈r, 2≤U.size y := by
   intro y w
   apply Classical.byContradiction
   intro z
   have t : T.shade 0 x=U.shade 0 y := (hl _ u).trans (hr _ w).symm
   apply no x u y w
   apply (T.tiny x v).trans
   rw [t]; exact (U.tiny y z).symm
 rw [T.cost _ j 0,lo.length_eq]
 have := U.bulky r right 0; omega

/-- The cost of a discrepancy for labels at level n+1. -/
def price : Nat → Nat
 | 0 => 4
 | n+1 => 4*price n+2

def Prior (T : Tree V) (U : Tree W) (n : Nat) :=
 ∀ m, n=m+1 → ∀ x y, T.shade (m+1) x=U.shade (m+1) y →
   ¬(T.cluster (m+1) x).Perm (U.cluster (m+1) y) →
   Gap (price m) (T.cluster (m+1) x) (U.cluster (m+1) y)

theorem charge (hl : T.band l k) (hr : U.band r k)
 (lo : (T.forest n l).Perm (U.forest n r))
 (len : l.length=r.length) (many : 2≤l.length)
 (common : ∀ x∈l, ∀ y∈r, T.shade n x=U.shade n y)
 (far : ∀ x∈l, ∀ y∈r, ¬(T.cluster n x).Perm (U.cluster n y))
 (ih : Prior T U n) (j) :
 price n ≤ (T.forest j l).length := by
 cases n with
 | zero => exact firstPay hl hr lo len many far j
 | succ m =>
   exact pay hl hr lo len many common
     (fun x u y v => ih m rfl x y (common _ u _ v) (far x u y v)) j

#print axioms charge
end
end Distance.Tree
