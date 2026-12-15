import Subdeals
namespace Distance
open Classical
noncomputable section
variable {A B C : Type}

theorem crowd {l : List A} {r : List B} {f : A→List C} {g : B→List C} {s d : Nat}
 (z : l≠[]) (len : l.length=r.length) (eq : (l.flatMap f).Perm (r.flatMap g))
 (width : ∀ i∈l, (f i).length=s) (far : ∀ i∈l, ∀ j∈r, Gap d (f i) (g j)) :
 3≤l.length → l.length*d+s≤l.length*s ∧ d≤s := by
 cases l with
 | nil => contradiction
 | cons a l =>
   have k := far a List.mem_cons_self
   obtain ⟨p,h⟩ := intersection (f a) g r d k
   have w := width a List.mem_cons_self
   rw [←hitEq eq,List.flatMap_cons,hitAdd,w] at h
   have z : d≤s := by
     cases r with
     | nil => simp at len
     | cons b r =>
       obtain ⟨t,u⟩ := k b List.mem_cons_self
       have := hitBound t (f a); omega
   have e : r.length*d+s≤r.length*s := by omega
   rw [len]
   intro _
   exact ⟨e,z⟩

end
end Distance
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}
variable {full : Bool} {d : Nat}

theorem toneCrowd (hl : T.band l k) (hr : U.band r k)
 (lo : (T.woods full (n+1) l).Perm (U.woods full (n+1) r))
 (len : l.length=r.length) (many : 3≤l.length)
 (common : ∀ x∈l, ∀ y∈r, T.tone full (n+1) x=U.tone full (n+1) y)
 (far : ∀ x∈l, ∀ y∈r, Gap d (T.bundle full (n+1) x) (U.bundle full (n+1) y))
 (x : V) (m : x∈l) :
 l.length*d+(T.size x-1)≤l.length*(T.size x-1) ∧ d≤T.size x-1 := by
 have live : ∃ a, a∈r := by
   cases r with
   | nil => rw [List.length_nil] at len; omega
   | cons a r => exact ⟨a,List.mem_cons_self⟩
 obtain ⟨a,h⟩ := live
 have width (b) (g : b∈l) := toneSize (common _ g _ h)
 have v := peel (((T.woodsExpand (full:=full) _ _).symm.trans lo).trans (U.woodsExpand (full:=full) _ _)) (toneImmediate hl hr lo)
 let f := fun x => T.woods full (n+1) (T.kids x)
 let g := fun y => U.woods full (n+1) (U.kids y)
 have v' : (l.flatMap f).Perm (r.flatMap g) := by
   unfold woods children at v
   rw [List.flatMap_assoc,List.flatMap_assoc] at v; exact v
 have w : ∀ x∈l, (f x).length=U.size a-1 := by
   intro x e
   unfold f; rw [←width _ e,←T.trimToneLen (full:=full) (n+1)]
   omega
 have bound := crowd (d:=d) (by intro z; subst l; simp at many) len v' w (by
   intro x i y j
   obtain ⟨p,e⟩ := (far x i y j).change (T.trimTone (full:=full) _ _) (U.trimTone (full:=full) _ _)
   refine ⟨p,?_⟩
   rw [common x i y j] at e
   unfold hits at *
   rw [List.filter_cons,List.filter_cons] at e
   unfold f g; split at e
   · simp only [List.length_cons] at e; omega
   · exact e) many
 rw [width x m]
 exact bound

theorem slackPrice (n : Nat) : 4*2^n ≤ price n := by
 induction n with
 | zero => decide
 | succ n ih => rw [price,Nat.pow_succ]; omega

theorem slackStep (n : Nat) : 2*2^(n+2) ≤ price (n+1) := by
 have := slackPrice (n+1)
 rw [Nat.pow_succ]
 omega

theorem widePrice (n : Nat) : 18≤price (n+1) := by
 have := slackPrice n
 have := Nat.two_pow_pos n
 rw [price];omega

def CrowdSize (d m s : Nat) :=
 (m=3 ∧ 3*d+2≤2*s) ∨ (m=4 ∧ 4*d+3≤3*s)

theorem crowdSize {d m s : Nat} (lo : 18≤d) (many : 3≤m)
 (total : m*s≤5*d+11) (h : m*d+(s-1)≤m*(s-1) ∧ d≤s-1) :
 CrowdSize d m s := by
 have few : m≤5 := by
   apply Nat.le_of_not_gt; intro big
   have t := Nat.mul_le_mul_right s (show 6≤m by omega)
   omega
 rcases (show m=3 ∨ m=4 ∨ m=5 by omega) with rfl|rfl|rfl <;> unfold CrowdSize <;> omega

theorem remaining (hl : T.band l k) (hr : U.band r k)
 (lo : (T.woods full (n+1) l).Perm (U.woods full (n+1) r))
 (no : ∀ x∈l, ∀ y∈r, ¬(T.bundle full (n+1) x).Perm (U.bundle full (n+1) y))
 (x : V) (u : x∈l)
 (small : (T.woods full (n+1) l).length ≤ price (n+2)+price (n+1)+9) :
   (l.length=2 ∨ CrowdSize (price (n+1)) l.length (T.size x)) ∧ l.length*T.size x=(T.woods full (n+1) l).length ∧
   ∀ v∈l, T.tone full (n+1) v=T.tone full (n+1) x := by
 let p : Tone (n+1) → Bool := fun z => decide (z=T.tone full (n+1) x)
 let i := l.filter (p ∘ T.tone full (n+1))
 let j := r.filter (p ∘ U.tone full (n+1))
 have left := hl.filter (p ∘ T.tone full (n+1))
 have right := hr.filter (p ∘ U.tone full (n+1))
 have eq : (T.woods full (n+1) i).Perm (U.woods full (n+1) j) := by
   rw [T.woodsFilter (full:=full) hl,U.woodsFilter (full:=full) hr]
   exact lo.filter _
 have w := (toneImmediate left right eq).length_eq
 simp only [List.length_map] at w
 have g : i≠[] := List.ne_nil_of_mem (show x∈i from List.mem_filter.mpr ⟨u,by simp [p]⟩)
 have h : ∀ z∈i, ∀ y∈j, ¬(T.bundle full (n+1) z).Perm (U.bundle full (n+1) y) :=
   fun z v y t => no _ (List.mem_filter.mp v).1 _ (List.mem_filter.mp t).1
 have common : ∀ z∈i, ∀ y∈j, T.tone full (n+1) z=U.tone full (n+1) y := by
   intro z v y t
   exact (of_decide_eq_true (List.mem_filter.mp v).2 : T.tone full (n+1) z=T.tone full (n+1) x).trans
     (of_decide_eq_true (List.mem_filter.mp t).2).symm
 have pos := widePrice n
 have low : price (n+2) ≤ (T.woods full (n+1) i).length := (tightExchange left right eq h x (show x∈i from List.mem_filter.mpr ⟨u,by simp [p]⟩)).1
 let f := p ∘ T.tone full (n+1)
 let a := l.filter (fun x => ! f x)
 have rem : (T.woods full (n+1) i).length + (T.woods full (n+1) a).length =
     (T.woods full (n+1) l).length := by
   have e := ((List.filter_append_perm f l).flatMap_right (T.bundle full (n+1))).length_eq
   rw [List.flatMap_append,List.length_append] at e
   exact e
 have nil : a=[] := by
   apply Classical.byContradiction
   intro g'
   obtain ⟨v,t⟩ := List.exists_mem_of_ne_nil a g'
   let q := fun z => ! p z
   have other : (T.woods full (n+1) (l.filter (q ∘ T.tone full (n+1)))).Perm
       (U.woods full (n+1) (r.filter (q ∘ U.tone full (n+1)))) := by
     rw [T.woodsFilter (full:=full) hl,U.woodsFilter (full:=full) hr]
     exact lo.filter _
   have large : price (n+2) ≤ (T.woods full (n+1) a).length :=
     (tightExchange (hl.filter _) (hr.filter _) other
       (fun _ m _ t => no _ (List.mem_filter.mp m).1 _ (List.mem_filter.mp t).1) v t).1
   rw [price] at large low small
   omega
 have same : i=l := by
   have e : (i++a).Perm l := List.filter_append_perm f l
   rw [nil,List.append_nil] at e
   exact List.Sublist.eq_of_length_le List.filter_sublist (Nat.le_of_eq e.length_eq.symm)
 have two := twoLeft g w eq h
 have label (v) (e : v∈l) : T.tone full (n+1) v=T.tone full (n+1) x :=
   of_decide_eq_true (List.mem_filter.mp (show v∈i by rwa [same])).2
 have cost : (T.woods full (n+1) l).length=l.length*T.size x := by
   rw [woods,lengthFlat (s:=T.size x) (fun b e => (T.bundleLen (full:=full) _ b).trans
     (toneSize (label b e)))]
 refine ⟨?_,cost.symm,label⟩
 rw [←same]
 by_cases more : 3≤i.length
 · have t := toneCrowd left right eq w more common
     (fun z v y t => toneSeparate (toneCharge T U n) (common z v y t) (h z v y t))
     x (show x∈i by rwa [same])
   rw [price,cost,←same] at small
   exact .inr (crowdSize (widePrice n) more (by omega) t)
 exact .inl (by omega)

#print axioms remaining
end
end Distance.Tree
