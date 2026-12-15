import RowGap
import PathRows
import AtDistance
namespace Distance.Tree
open Classical
noncomputable section
variable {V : Type} {T : Tree V} {x y z w : V} {n : Nat}

/-- A path vertex closer to x than to y is an ancestor of x. -/
theorem pathAncestor (e : T.ecc x=T.ecc y) (a : T.line x y z) (b : T.d x z<T.d y z) :
 T.below z x := by
 have := T.nearer e b
 unfold line at a
 unfold below
 rw [T.sym z x]
 omega

theorem flipNear (e : T.tone true (n+1) x=T.tone true (n+1) y)
 (a : T.line x y z) (b : T.line y x w)
 (p : T.d x z=T.d y w) (q : T.d y z=T.d x w) (h : T.d x z<T.d y z) :
 T.tone true (n+1) z=T.tone true (n+1) w := by
 have g := toneE e
 have u := pathAncestor g a h
 have v := pathAncestor g.symm b (by omega)
 have k : T.ecc z=T.ecc w := by
   unfold below at u v
   rw [T.sym z x] at u
   rw [T.sym w y] at v
   omega
 rw [←T.toneClip u n,←T.toneClip v n,k,e]

/-- Reversing the connecting path preserves every old color. -/
theorem reflectedPath (c : T.Color T (n+2) x y) :
 ((T.axis x y).map (T.coloredRow (T.tone true (n+1)) x)).Perm
 ((T.axis x y).map (T.coloredRow (T.tone true (n+1)) y)) := by
 have e := toneRecover (full:=true) c
 refine mapped (T.axisFlip x y) _ _ ?_
 intro z i w j f
 obtain ⟨p,q⟩ := Prod.mk.inj f
 have a := T.axisMem.mp i
 have b := T.axisMem.mp j
 have t : T.line y x w := by unfold line at *; rw [T.sym y x]; omega
 refine Prod.ext p ?_
 change T.tone true (n+1) z=T.tone true (n+1) w
 rcases Nat.lt_trichotomy (T.d x z) (T.d y z) with h|h|h
 · exact flipNear e a t p q h
 · rw [T.uniqueLine a b (h.trans q)]
 · have t' : T.line y x z := by unfold line at *; rw [T.sym y x]; omega
   exact flipNear e.symm t' b q p h

/-- At least D+1 entries can be matched, and at least 2p cannot. -/
theorem rowBounds (c : T.Color T (n+2) x y) (s : ¬T.Color T (n+3) x y) :
 Gap (2*price (n+1)) (T.inputRow (n+1) x) (T.inputRow (n+1) y) ∧
 ∀ k, Gap k (T.inputRow (n+1) x) (T.inputRow (n+1) y) →
   k+T.d x y+1≤T.nodes.length := by
 refine ⟨rowVariation (.refl _) c s,?_⟩
 intro k g
 have l : T.nodes.Perm (T.axis x y ++ T.sides x y) := (List.filter_append_perm _ _).symm
 have a := l.map (T.coloredRow (T.tone true (n+1)) x)
 have b := l.map (T.coloredRow (T.tone true (n+1)) y)
 rw [List.map_append] at a b
 have f := g.budget a b (reflectedPath c)
 have p := (T.axisRows x y).length_eq
 simp only [List.length_map,List.length_range,inputRow] at f p
 omega

/-- For every prescribed positive separation, the smallest possible
    total variation in the splitting input rows is exactly 2p. -/
theorem sharpRowVariation (n D : Nat) (hd : 0<D) :
 ∃ (V : Type) (T : Tree V) (x y : V),
   T.d x y=D ∧ T.nodes.length=2*price (n+1)+1+D ∧
   T.Color T (n+2) x y ∧ ¬T.Color T (n+3) x y ∧
   ∀ k, Gap k (T.inputRow (n+1) x) (T.inputRow (n+1) y) ↔ k≤2*price (n+1) := by
 obtain ⟨V,T,x,y,o,d,e,f⟩ := Piece.separated (n+1) D hd
 refine ⟨V,T,x,y,d,o,e.weaken,f,fun k => ?_⟩
 obtain ⟨⟨p,t⟩,u⟩ := rowBounds e.weaken f
 constructor
 · intro g; have := u _ g; omega
 · intro g; exact ⟨p,by omega⟩

#print axioms rowBounds
#print axioms sharpRowVariation
end
end Distance.Tree
