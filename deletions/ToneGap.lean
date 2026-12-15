import ToneCut
namespace Distance.Tree
open Classical
noncomputable section

variable {full : Bool}
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W}

/-- Cost after all cross-matching branch inventories have been removed. -/
def ChargeAt (T : Tree V) (U : Tree W) (full : Bool) (n d : Nat) (bi : Bool) :=
 ∀ {k c l r}, T.field bi k c l → U.field bi k c r → T.Exterior U full l r →
 (T.woods full n l).Perm (U.woods full n r) → 2≤l.length →
 (∀ x∈l, ∀ y∈r, ¬(T.bundle full n x).Perm (U.bundle full n y)) →
 d ≤ (T.woods full n l).length

def Charge (T : Tree V) (U : Tree W) (full : Bool) (n : Nat) :=
 ∀ {bi}, ChargeAt T U full n (price (n+1)) bi

variable {d : Nat}

theorem toneTrade {bi c} (ih : ChargeAt T U full n d bi)
 (a : T.field bi k c l) (b : U.field bi k c r)
 (ext : T.Exterior U full l r)
 (lo : (T.woods full n l).Perm (U.woods full n r))
 (ne : ¬ (l.map (T.tone full (n+1))).Perm (r.map (U.tone full (n+1))))
 (no : ∀ x∈l, ∀ y∈r, (T.bundle full n x).Perm (U.bundle full n y) →
      T.tone full (n+1) x=U.tone full (n+1) y) :
 Gap d (T.woods full (n+1) l) (U.woods full (n+1) r) := by
 have hl : T.band l k := fun _ h => (a _ h).1
 have hr : U.band r k := fun _ h => (b _ h).1
 obtain ⟨s,i,t,j,p,q,e,u,v,_,many⟩ := toneCut hl hr lo ne (fun _ _ z => toneLocal z) no
 have x (z) (g : z∈i) : z∈l := p.mem_iff.mpr (List.mem_append_right _ g)
 have y (z) (g : z∈j) : z∈r := q.mem_iff.mpr (List.mem_append_right _ g)
 apply toneCarry hl hr p q e u
 rw [T.woodsCost (full:=full) i _ n]
 exact ih (fun z h => a z (x z h)) (fun z h => b z (y z h))
    (fun z h w g => ext _ (x z h) _ (y w g)) v many
    (fun z h w g h' => u z h w g (no _ (x z h) _ (y w g) h'))

/-- Children of equally labelled parents are in one common field. -/
theorem toneUnbalanced (ih : ChargeAt T U full n d false) (hl : T.band l k) (hr : U.band r k)
 (same : (l.map (T.tone full (n+1))).Perm (r.map (U.tone full (n+1))))
 (all : ∀ x∈l, ∀ y∈r, T.tone full (n+1) x=U.tone full (n+1) y)
 (bad : ¬((T.children l).map (T.tone full (n+1))).Perm ((U.children r).map (U.tone full (n+1)))) :
 Gap d (T.woods full (n+1) (T.children l)) (U.woods full (n+1) (U.children r)) := by
 have live : ∃ x∈l, ∃ y∈r, True := by
   cases l <;> cases r <;> simp_all [children]
 obtain ⟨x,i,y,j,_⟩ := live
 refine toneTrade (bi:=false) (k:=k+1) (c:=32*T.radial x) ih ?_ ?_ ?_ (toneKids same) bad ?_
 · intro z g
   obtain ⟨v,t,p⟩ := List.mem_flatMap.mp g
   have w : T.radial v=T.radial x :=
     congrArg Prod.snd (toneHue ((all _ t _ j).trans (all _ i _ j).symm))
   exact ⟨T.nextBand hl _ g,(T.radialStep (T.kid.mp p)).trans (by rw [w])⟩
 · intro z g
   obtain ⟨v,t,p⟩ := List.mem_flatMap.mp g
   have w : T.radial x=U.radial v := congrArg Prod.snd (toneHue (all _ i _ t))
   exact ⟨U.nextBand hr _ g,(U.radialStep (U.kid.mp p)).trans (by rw [w])⟩
 · intro a g b h eq rich
   obtain ⟨u,i',p⟩ := List.mem_flatMap.mp g
   obtain ⟨v,j',q⟩ := List.mem_flatMap.mp h
   have e := all u i' v j'
   exact childShell (T.kid.mp p) (U.kid.mp q) (toneE e) (seedShell (toneSeed e) rich) eq
 · intro a g b h eq
   obtain ⟨u,i',p⟩ := List.mem_flatMap.mp g
   obtain ⟨v,j',q⟩ := List.mem_flatMap.mp h
   exact toneChild (T.kid.mp p) (U.kid.mp q) (all u i' v j') eq

/-- If child labels balance too, descend into a single discrepant class.
    Induction is on woods size because the refinement index stays fixed. -/
theorem toneBoost (ih : ChargeAt T U full n d false) (hl : T.band l k) (hr : U.band r k)
 (same : (l.map (T.tone full (n+1))).Perm (r.map (U.tone full (n+1))))
 (all : ∀ x∈l, ∀ y∈r, T.tone full (n+1) x=U.tone full (n+1) y)
 (ne : ¬(T.woods full (n+1) l).Perm (U.woods full (n+1) r)) :
 Gap d (T.woods full (n+1) l) (U.woods full (n+1) r) := by
 induction eqm : (T.woods full (n+1) l).length using Nat.strongRecOn generalizing l r k with
 | ind m step =>
   have bad : ¬(T.woods full (n+1) (T.children l)).Perm (U.woods full (n+1) (U.children r)) :=
     fun p => ne (((T.woodsExpand (full:=full) _ _).trans (same.append p)).trans (U.woodsExpand (full:=full) _ _).symm)
   refine Gap.change (Gap.pad ?_ same) (T.woodsExpand (full:=full) _ _).symm (U.woodsExpand (full:=full) _ _).symm
   by_cases c : ((T.children l).map (T.tone full (n+1))).Perm ((U.children r).map (U.tone full (n+1)))
   · obtain ⟨z,fail⟩ := choosePart (clipTone (k+1) n) bad
     let p : Tone (n+1) → Bool := fun x => decide (x=z)
     let f := p ∘ clipTone (k+1) n
     have left := T.nextBand hl
     have right := U.nextBand hr
     have lt : ((T.woods full (n+1) (T.children l)).filter f).length<m := by
       have pos : 0<l.length := by
         apply Nat.pos_of_ne_zero
         intro h
         have w := same.length_eq
         simp only [List.length_map] at w
         have a := List.eq_nil_of_length_eq_zero h
         have b := List.eq_nil_of_length_eq_zero (by omega : r.length=0)
         subst l r
         exact ne (.refl _)
       have e := (T.woodsExpand (full:=full) (n+1) l).length_eq
       rw [List.length_append,List.length_map] at e
       exact Nat.lt_of_le_of_lt List.filter_sublist.length_le (by omega)
     change ¬((T.woods full (n+1) (T.children l)).filter f).Perm
       ((U.woods full (n+1) (U.children r)).filter f) at fail
     apply Gap.lift (p:=f)
     unfold f at fail lt ⊢
     rw [←T.woodsFilter (full:=full) left] at lt
     rw [←T.woodsFilter (full:=full) left,←U.woodsFilter (full:=full) right] at fail ⊢
     refine step _ lt (left.filter _) (right.filter _) ?_ ?_ fail rfl
     · rw [←List.filter_map,←List.filter_map]
       exact c.filter p
     · intro x g y h
       exact (of_decide_eq_true (List.mem_filter.mp g).2 : T.tone full (n+1) x=z).trans
         (of_decide_eq_true (List.mem_filter.mp h).2).symm
   · exact toneUnbalanced ih hl hr same all c

end
end Distance.Tree
