import ShellTransport
namespace Distance.Tree
open Classical
noncomputable section
variable {V W A B C : Type} {T : Tree V} {U : Tree W}
 {x : V} {y : W} {f : V → A} {g : W → A}

theorem reassemble {s : V → B} {t : W → B} {u : V → C} {v : W → C}
 (all : (T.nodes.map s).Perm (U.nodes.map t))
 (own : ((T.sub x).map f).Perm ((U.sub y).map g))
 (inside : ∀ z w, T.below x z → U.below y w → f z=g w → s z=t w ∧ u z=v w)
 (outside : ∀ z w, ¬T.below x z → ¬U.below y w → s z=t w → u z=v w) :
 (T.nodes.map u).Perm (U.nodes.map v) := by
 have a := peel (((T.splitAtRoot x _).symm.trans all).trans (U.splitAtRoot y _))
   (mapped own s t (fun _ i _ j k => (inside _ _ (T.subMem.mp i) (U.subMem.mp j) k).1))
 apply (T.splitAtRoot x _).trans
 apply List.Perm.trans _ (U.splitAtRoot y _).symm
 exact (mapped own u v (fun _ i _ j k => (inside _ _ (T.subMem.mp i) (U.subMem.mp j) k).2)).append
   (mapped a u v (fun _ i _ j k => outside _ _ (by simpa using (List.mem_filter.mp i).2)
     (by simpa using (List.mem_filter.mp j).2) k))

def coloredRow (T : Tree V) (f : V → A) (x z) := (T.d x z,f z)

theorem rowStep {p q} (h : T.child p x) (i : U.child q y) (e : T.ecc x=U.ecc y)
 (height : ∀ z w, f z=g w → T.ecc z=U.ecc w)
 (all : (T.nodes.map (T.coloredRow f p)).Perm (U.nodes.map (U.coloredRow g q)))
 (own : ((T.sub x).map f).Perm ((U.sub y).map g)) :
 (T.nodes.map (T.coloredRow f x)).Perm (U.nodes.map (U.coloredRow g y)) := by
 apply reassemble all own
 · intro z w r s k
   have := height _ _ k
   have := (T.descendant h r).2
   have := (U.descendant i s).2
   unfold below at r s
   exact ⟨Prod.ext (show T.d p z=U.d q w by omega) k,Prod.ext (show T.d x z=U.d y w by omega) k⟩
 · intro z w r s k
   obtain ⟨l,m⟩ := Prod.mk.inj k
   exact Prod.ext (show T.d x z=U.d y w by
     rw [(T.direction h z).resolve_right r,(U.direction i w).resolve_right s,l]) m

theorem centerDistance (a : T.top x) (z) (w : ¬T.below x z) :
 T.d x z=T.ecc z-T.ecc x+1 := by
 obtain ⟨y,t,p⟩ := T.climb x rfl z (a z)
 have j : T.top y := fun v => t.symm ▸ a v
 have u := T.centers a j (by intro e; subst y; contradiction)
 have v := T.tri x y z
 have q := T.lip x z
 unfold below at p w
 omega

theorem rowCenter (a : T.top x) (b : U.top y) (e : T.ecc x=U.ecc y)
 (height : ∀ z w, f z=g w → T.ecc z=U.ecc w)
 (all : (T.nodes.map f).Perm (U.nodes.map g))
 (own : ((T.sub x).map f).Perm ((U.sub y).map g)) :
 (T.nodes.map (T.coloredRow f x)).Perm (U.nodes.map (U.coloredRow g y)) := by
 apply reassemble all own
 · intro z w r s k
   have := height _ _ k
   unfold below at r s
   exact ⟨k,Prod.ext (show T.d x z=U.d y w by omega) k⟩
 · intro z w r s k
   exact Prod.ext (show T.d x z=U.d y w by
     rw [centerDistance a z r,centerDistance b w s,height _ _ k,e]) k
end
end Distance.Tree
