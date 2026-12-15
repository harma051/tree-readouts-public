import SmallOrbits
import LateSplit
namespace Distance.Tree
open Classical
noncomputable section
variable {V : Type} {T : Tree V} {n : Nat} {x y : V}

theorem toneTwins (h : T.nodes.length<2*(price (n+1)+1))
 (e : T.tone false (n+1) x=T.tone false (n+1) y) :
 (T.bundle false (n+1) x).Perm (T.bundle false (n+1) y) := by
 by_cases ne : x=y
 · subst y; exact .refl _
 have le := room (toneE e) ne
 have len := toneSize e
 apply Classical.byContradiction
 intro k
 obtain ⟨q,z⟩ := toneSeparate (toneCharge (full:=false) T T n) e k
 rw [hitEq (T.trimTone (full:=false) (n+1) x),hitEq (T.trimTone (full:=false) (n+1) y),e] at z
 have a := T.trimToneLen (full:=false) (n+1) x
 have v := hitBound q (T.woods false (n+1) (T.kids x))
 unfold hits at z v
 rw [List.filter_cons,List.filter_cons] at z
 split at z
 · simp only [List.length_cons] at z; omega
 · omega

theorem sliceTone (T : Tree V) (x : V) (n k : Nat) :
 (T.bundle false n x).filter (fun z => decide (altitude n z=T.ecc x+k)) =
 (T.layer x k).map (T.tone false n) := by
 rw [bundle,List.filter_map]
 congr 1
 unfold sub layer part
 rw [List.filter_filter]
 apply List.filter_congr
 intro v _
 apply Bool.eq_iff_iff.mpr
 simp only [Function.comp_apply,T.toneHeight (full:=false),and_true,
    Bool.and_eq_true,decide_eq_true_eq,below]
 omega

theorem toneView (h : T.nodes.length<2*(price (n+1)+1)) (j)
 (e : T.tone false (n+1) x=T.tone false (n+1) y) : T.view j x=T.view j y := by
 induction j generalizing x y with
 | zero => exact toneSize e
 | succ j ih =>
   refine viewEq.mpr ⟨ih e,fun k => ?_⟩
   have q := (toneTwins h e).filter (fun z => decide (altitude (n+1) z=T.ecc x+k))
   rw [T.sliceTone,toneE e,T.sliceTone] at q
   exact mapped q _ _ (fun _ _ _ _ z => ih z)

/-- The same threshold holds even for the compressed labels. -/
theorem orbitFromTones (h : T.nodes.length<2*(price n+1)) (e : T.tone false n x=T.tone false n y) :
 T.Orbit x y := by
 cases n with
 | zero =>
   change T.nodes.length<10 at h
   exact smallOrbit (by omega) (toneHue e)
 | succ n =>
   have le : T.nodes.length<price (n+2) := by rw [price]; omega
   obtain ⟨R⟩ := T.build T _ (Nat.le_trans (Nat.le_of_lt le) (capacity (n+2)))
   apply pathOrbit R (toneE e)
   intro a b u v k
   apply toneView h
   rw [←T.toneClip (full:=false) u n,←T.toneClip (full:=false) v n,k,e]

theorem sharpOrbit (h : T.nodes.length<2*(price n+1)) (e : T.Color T (n+1) x y) :
 T.Orbit x y := orbitFromTones h (toneRecover (full:=false) e)

theorem sharpWalkOrbit (h : T.nodes.length<2*(price n+1)) (e : T.WC T (n+1) x y) :
 T.Orbit x y := sharpOrbit h (distanceOf e)

theorem exactUniformOrbit (r N : Nat) (p : 1≤r) :
 (∃ (V : Type) (T : Tree V) (x y : V), T.nodes.length≤N ∧
   T.Color T r x y ∧ ¬T.Orbit x y) ↔ 7*4^r+2≤3*N := by
 cases r with
 | zero => omega
 | succ n =>
   have eq := formula n
   rw [Nat.pow_succ]
   constructor
   · rintro ⟨V,T,x,y,h,e,f⟩
     have g : ¬T.nodes.length<2*(price n+1) := fun g => f (sharpOrbit g e)
     omega
   · intro h
     obtain ⟨V,T,x,y,a,_,_,b,_,z⟩ := Piece.late n
     exact ⟨V,T,x,y,by omega,b,z⟩

theorem exactUniformSplit (r N : Nat) (p : 1≤r) :
 (∃ (V : Type) (T : Tree V) (x y : V), T.nodes.length≤N ∧
   T.Color T r x y ∧ ¬T.Color T (r+1) x y) ↔ 7*4^r+2≤3*N := by
 constructor
 · rintro ⟨V,T,x,y,h,e,f⟩
   exact (exactUniformOrbit r N p).mp ⟨V,T,x,y,h,e,fun g => f (g.equal _)⟩
 · intro h
   cases r with
   | zero => omega
   | succ n =>
     have := formula n
     rw [Nat.pow_succ] at h
     obtain ⟨V,T,x,y,a,_,_,b,c,_⟩ := Piece.late n
     exact ⟨V,T,x,y,by omega,b,c⟩

#print axioms orbitFromTones
#print axioms sharpWalkOrbit
#print axioms exactUniformOrbit
#print axioms exactUniformSplit
end
end Distance.Tree
