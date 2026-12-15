import CappedLaw
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n d : Nat} {full wide : Bool}

/-- Only interior exchanges matter in the previous round. -/
theorem raiseCharge (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (global : (T.nodes.map (T.tone full (n+1))).Perm (U.nodes.map (U.tone full (n+1))))
 (pos : 4≤d) (inner : ChargeAt T U full n d false) :
 ∀ {bi}, ChargeAt T U full (n+1) (4*d+(if wide then 4 else 6)) bi := by
 intro bi k c l r a b _ lo many no
 have hl : T.band l k := fun _ h => (a _ h).1
 have hr : U.band r k := fun _ h => (b _ h).1
 have live : ∃ x, x∈l := by cases l <;> simp_all
 obtain ⟨x,u⟩ := live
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

 have t := boundedCost (toneFrame T U full n) wide pos cap global left right eq w
   (twoLeft g w eq h) common
   (fun z v y t => toneSeparateAt inner (common z v y t) (h z v y t))
 change 4*d+(if wide then 4 else 6) ≤ (T.woods full (n+1) i).length at t
 rw [T.woodsFilter (full:=full) hl] at t
 exact Nat.le_trans t List.filter_sublist.length_le

/-- Starting at the one-round interior cost d, add the same grouping
    overhead as in the initialized case at every subsequent round. -/
def interior (wide : Bool) (d : Nat) : Nat → Nat
 | 0 => d
 | n+1 => 4*interior wide d n+(if wide then 4 else 6)

theorem interiorBounds (wide : Bool) (a : 4≤d) (b : d≤quota wide 1) (n : Nat) :
 4≤interior wide d n ∧ interior wide d n≤quota wide (n+1) := by
 induction n with
 | zero => exact ⟨a,b⟩
 | succ n ih => rw [interior,quota]; omega

theorem interiorCharge (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (a : 4≤d) (b : d≤quota wide 1) (base : ChargeAt T U full 0 d false) (n : Nat)
 (global : (T.nodes.map (T.tone full n)).Perm (U.nodes.map (U.tone full n))) :
 ChargeAt T U full n (interior wide d n) false := by
 induction n with
 | zero => exact base
 | succ n ih =>
   have p : (T.nodes.map (T.tone full n)).Perm (U.nodes.map (U.tone full n)) :=
     mapped global _ _ (fun _ _ _ _ e => toneOld e)
   rw [interior]
   intro k c l r
   exact raiseCharge (bi:=false) wide cap global (interiorBounds wide a b n).1 (ih p)

theorem uniformAt (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (a : 4≤d) (b : d≤quota wide 1) (base : ChargeAt T U true 0 d false)
 (small : T.nodes.length<interior wide d (n+1)) (c : T.Same U (n+2)) : T.Isomorphic U := by
 obtain ⟨m,e⟩ := c
 have p := (m.maps T.once U.once (by simp [T.all,U.all])).map (U.tone true (n+1))
 rw [List.map_map,show U.tone true (n+1) ∘ m.f=T.tone true (n+1) from
   funext fun z => (toneRecover (full:=true) (e z)).symm] at p
 have prev : (T.nodes.map (T.tone true n)).Perm (U.nodes.map (U.tone true n)) :=
   mapped p _ _ (fun _ _ _ _ h => toneOld h)
 have cost : ∀ {bi}, ChargeAt T U true (n+1) (interior wide d (n+1)) bi :=
   fun {_} => raiseCharge wide cap p (interiorBounds wide a b n).1
     (interiorCharge wide cap a b base n prev)
 have q : (T.nodes.map (T.tone true (n+2))).Perm (U.nodes.map (U.tone true (n+2))) := by
   apply Classical.byContradiction
   intro ne
   obtain ⟨f,g⟩ := toneJumpAt cost cost p ne
   have z := hitBound f (T.nodes.map (T.tone true (n+1+1)))
   rw [List.length_map] at z; omega
 have labels : (T.nodes.map (T.shade (n+2))).Perm (U.nodes.map (U.shade (n+2))) :=
   mapped q _ _ (fun _ _ _ _ h => toneShade h)
 have lt := Nat.lt_of_lt_of_le small (interiorBounds wide a b (n+1)).2
 by_cases live : ∃ x : V, True
 · obtain ⟨x,_⟩ := live
   obtain ⟨f,i,u,v⟩ := assign x (m.f x) labels T.once U.once
   exact fromRate (limitedRate wide cap _ labels) lt (quotaCapacity wide _)
     ⟨f,i,fun z => (u _ (T.all z)).2.1,fun z => (v _ (U.all z)).2.1⟩
     (fun z => (u _ (T.all z)).2.2)
 · exact ⟨m,fun z _ => False.elim (live ⟨z,trivial⟩)⟩

theorem cappedUniform (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (small : T.nodes.length<interior wide 18 (n+1)) (c : T.Same U (n+2)) : T.Isomorphic U :=
 uniformAt wide cap (by decide : 4≤18) (by cases wide <;> decide)
   (toneCharge T U 0) small c

#print axioms uniformAt
#print axioms cappedUniform
end
end Distance.Tree
