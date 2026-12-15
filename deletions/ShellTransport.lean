import Context
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} (T : Tree V) {U : Tree W} {x : V} {y : W}

def shell (x : V) := T.nodes.map (T.d x)
def restOf (x : V) := T.nodes.filter (fun z => !decide (T.below x z ∧ True))

theorem splitAtRoot {A : Type} (x : V) (f : V → A) :
 (T.nodes.map f).Perm ((T.sub x).map f ++ (T.restOf x).map f) := by
 have a : T.sub x=T.nodes.filter (fun z => decide (T.below x z ∧ True)) := by
   apply List.filter_congr
   intro z _
   apply Bool.eq_iff_iff.mpr; simp
 rw [a,←List.map_append]
 exact (List.filter_append_perm (fun z => decide (T.below x z ∧ True)) T.nodes).symm.map f

theorem outerChild {p} (h : T.child p x) :
 (T.restOf x).map (T.d x)=((T.restOf x).map (T.d p)).map Nat.succ := by
 rw [List.map_map]
 apply List.map_congr_left
 intro z g
 have n : ¬T.below x z := by simpa using (List.mem_filter.mp g).2
 exact (T.direction h z).resolve_right n

theorem outerCenter (h : T.top x) :
 (T.restOf x).map (T.d x)=((T.restOf x).map T.ecc).map (fun e => e-T.ecc x+1) := by
 rw [List.map_map]
 apply List.map_congr_left
 intro z g
 have n : ¬T.below x z := by simpa using (List.mem_filter.mp g).2
 obtain ⟨y,t,p⟩ := T.climb x rfl z (h z)
 have j : T.top y := fun w => t.symm ▸ h w
 have u := T.centers h j (by intro e; subst y; contradiction)
 have v := T.tri x y z
 have w := T.lip x z
 unfold below at p n
 simp only [Function.comp_apply]
 omega

variable {T}

theorem ownShell (e : T.ecc x=U.ecc y) (i : (T.stripRows x).Perm (U.stripRows y)) :
 ((T.sub x).map (T.d x)).Perm ((U.sub y).map (U.d y)) := by
 apply mapped i
 intro z a w b g
 have := T.subMem.mp a
 have := U.subMem.mp b
 have q : T.ecc z=U.ecc w := congrArg Prod.fst g
 unfold below at *
 omega

theorem childShell {p q} (h : T.child p x) (g : U.child q y)
 (e : T.ecc p=U.ecc q) (s : (T.shell p).Perm (U.shell q))
 (i : (T.stripRows x).Perm (U.stripRows y)) : (T.shell x).Perm (U.shell y) := by
 have v := ownShell (show T.ecc x=U.ecc y by rw [←h.2,←g.2,e]) i
 have w := peel (((T.splitAtRoot x _).symm.trans s).trans (U.splitAtRoot y _))
   (mapped v (T.d p) (U.d q) (by
     intro z a t b l
     rw [←(T.descendant h (T.subMem.mp a)).2,←(U.descendant g (U.subMem.mp b)).2,l]))
 apply (T.splitAtRoot x _).trans
 apply List.Perm.trans _ (U.splitAtRoot y _).symm
 rw [T.outerChild h,U.outerChild g]
 exact v.append (w.map _)

theorem topShell (a : T.top x) (b : U.top y) (e : T.ecc x=U.ecc y)
 (s : (T.nodes.map T.ecc).Perm (U.nodes.map U.ecc))
 (i : (T.stripRows x).Perm (U.stripRows y)) : (T.shell x).Perm (U.shell y) := by
 have w := peel (((T.splitAtRoot x _).symm.trans s).trans (U.splitAtRoot y _))
   (mapped i T.ecc U.ecc (fun _ _ _ _ h => congrArg Prod.fst h))
 apply (T.splitAtRoot x _).trans
 apply List.Perm.trans _ (U.splitAtRoot y _).symm
 rw [T.outerCenter a,U.outerCenter b,e]
 exact (ownShell e i).append (w.map _)

end
end Distance.Tree
