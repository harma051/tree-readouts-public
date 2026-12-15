import Exchange
namespace Distance.Tree
open Classical
noncomputable section

variable {V W : Type} {T : Tree V} {U : Tree W} {n k d : Nat}
 {l : List V} {r : List W}

theorem band.filter (b : T.band l k) (p) : T.band (l.filter p) k :=
 fun x e => b x (List.mem_filter.mp e).1

def older (n) (x : Label (n+1)) : Label n := x.1

/-- If the children's labels do not balance, isolate one previous color
    and apply the exchange bound within that color. -/
theorem unbalanced (ih : Rate T U n d) (hl : T.band l k) (hr : U.band r k)
 (same : (l.map (T.shade (n+1))).Perm (r.map (U.shade (n+1))))
 (all : ∀ x∈l, ∀ y∈r, T.shade (n+1) x=U.shade (n+1) y)
 (bad : ¬((T.children l).map (T.shade (n+1))).Perm ((U.children r).map (U.shade (n+1)))) :
 Gap d (T.forest (n+1) (T.children l)) (U.forest (n+1) (U.children r)) := by
 obtain ⟨z,ne⟩ := choosePart (older n) bad
 let p : Label n → Bool := fun x => decide (x=z)
 let f := p ∘ older n
 let a := (T.children l).filter (p ∘ T.shade n)
 let b := (U.children r).filter (p ∘ U.shade n)
 have left := T.nextBand hl
 have right := U.nextBand hr
 have diff : ¬(a.map (T.shade (n+1))).Perm (b.map (U.shade (n+1))) := by
   rw [List.filter_map,List.filter_map] at ne
   exact ne
 have lo : (T.forest n a).Perm (U.forest n b) := by
   unfold a b
   rw [T.forestFilter left,U.forestFilter right]
   exact (childrenEq same).filter _
 have common : ∀ x∈a, ∀ y∈b, T.shade n x=U.shade n y := by
   intro x g y h
   exact (of_decide_eq_true (List.mem_filter.mp g).2 : T.shade n x=z).trans
     (of_decide_eq_true (List.mem_filter.mp h).2).symm
 apply Gap.lift (p:=f ∘ ancestor (k+1) (n+1))
 rw [←T.forestFilter left,←U.forestFilter right]
 refine trade ih (left.filter _) (right.filter _) lo diff common ?_
 intro x g y h eq
 obtain ⟨u,i,j⟩ := List.mem_flatMap.mp (List.mem_filter.mp g).1
 obtain ⟨v,s,t⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
 exact childEq (T.kid.mp j) (U.kid.mp t) (all u i v s) (common _ g _ h) eq

/-- If child labels balance too, descend into a single discrepant class.
    Induction is on forest size because the refinement index stays fixed. -/
theorem boost (ih : Rate T U n d) (hl : T.band l k) (hr : U.band r k)
 (same : (l.map (T.shade (n+1))).Perm (r.map (U.shade (n+1))))
 (all : ∀ x∈l, ∀ y∈r, T.shade (n+1) x=U.shade (n+1) y)
 (ne : ¬(T.forest (n+1) l).Perm (U.forest (n+1) r)) :
 Gap d (T.forest (n+1) l) (U.forest (n+1) r) := by
 induction eqm : (T.forest (n+1) l).length using Nat.strongRecOn generalizing l r k with
 | ind m step =>
   have bad : ¬(T.forest (n+1) (T.children l)).Perm (U.forest (n+1) (U.children r)) :=
     fun p => ne (((T.expand _ _).trans (same.append p)).trans (U.expand _ _).symm)
   refine Gap.change (Gap.pad ?_ same) (T.expand _ _).symm (U.expand _ _).symm
   by_cases c : ((T.children l).map (T.shade (n+1))).Perm ((U.children r).map (U.shade (n+1)))
   · obtain ⟨z,fail⟩ := choosePart (ancestor (k+1) (n+1)) bad
     let p : Label (n+1) → Bool := fun x => decide (x=z)
     let f := p ∘ ancestor (k+1) (n+1)
     have left := T.nextBand hl
     have right := U.nextBand hr
     have lt : ((T.forest (n+1) (T.children l)).filter f).length<m := by
       have pos : 0<l.length := by
         apply Nat.pos_of_ne_zero
         intro h
         have w := same.length_eq
         simp only [List.length_map] at w
         have a := List.eq_nil_of_length_eq_zero h
         have b := List.eq_nil_of_length_eq_zero (by omega : r.length=0)
         subst l r
         exact ne (.refl _)
       have e := (T.expand (n+1) l).length_eq
       rw [List.length_append,List.length_map] at e
       exact Nat.lt_of_le_of_lt List.filter_sublist.length_le (by omega)
     change ¬((T.forest (n+1) (T.children l)).filter f).Perm
       ((U.forest (n+1) (U.children r)).filter f) at fail
     apply Gap.lift (p:=f)
     unfold f at fail lt ⊢
     rw [←T.forestFilter left] at lt
     rw [←T.forestFilter left,←U.forestFilter right] at fail ⊢
     refine step _ lt (left.filter _) (right.filter _) ?_ ?_ fail rfl
     · rw [←List.filter_map,←List.filter_map]
       exact c.filter p
     · intro x g y h
       exact (of_decide_eq_true (List.mem_filter.mp g).2 : T.shade (n+1) x=z).trans
         (of_decide_eq_true (List.mem_filter.mp h).2).symm
   · exact unbalanced ih hl hr same all c

theorem inductionBound (T : Tree V) (U : Tree W) (n) : Prior T U n := by
 induction n with
 | zero => intro m e; omega
 | succ n ih =>
   intro m f
   obtain rfl := Nat.succ.inj f
   intro x y e ne
   have a : T.band [x] (T.ecc x) := by simp [band]
   have b : U.band [y] (T.ecc x) := by simp [band,equalE e]
   have g := boost (usualRate ih) a b (by simp [e]) (by simp [e]) (by rwa [T.oneForest,U.oneForest])
   rwa [T.oneForest,U.oneForest] at g

theorem separation (T : Tree V) (U : Tree W) (n) (x y)
 (e : T.shade (n+1) x=U.shade (n+1) y)
 (ne : ¬(T.cluster (n+1) x).Perm (U.cluster (n+1) y)) :
 Gap (price n) (T.cluster (n+1) x) (U.cluster (n+1) y) :=
 inductionBound T U (n+1) n rfl x y e ne

theorem formula (n : Nat) : 3*price n+2=14*4^n := by
 induction n with
 | zero => rfl
 | succ n ih => rw [price,Nat.pow_succ]; omega

#print axioms separation
#print axioms formula
end
end Distance.Tree
