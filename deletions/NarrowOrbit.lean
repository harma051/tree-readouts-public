import CappedLaw
namespace Distance
open Classical
namespace Tree
variable {V : Type} {T : Tree V} {n : Nat} {x y : V}

theorem narrowTwins (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (h : T.nodes.length<2*(quota wide n+1)) (e : T.shade (n+1) x=T.shade (n+1) y) :
 T.stamp (n+1) x=T.stamp (n+1) y := by
 by_cases ne : x=y
 · rw [ne]
 have le := room (equalE e) ne
 have len := sizeEq e
 refine stampEq.mpr ⟨e,?_⟩
 apply Classical.byContradiction
 intro k
 have a : T.band [x] (T.ecc x) := by simp [band]
 have b : T.band [y] (T.ecc x) := by simp [band,equalE e]
 have g := boost (limitedRate wide cap n (.refl _)) a b (by simp [e]) (by simp [e])
   (by rwa [T.oneForest,T.oneForest])
 rw [T.oneForest,T.oneForest] at g
 obtain ⟨q,z⟩ := g
 have p := (T.trim (n+1) x)
 have r := (T.trim (n+1) y)
 rw [hitEq p,hitEq r,e] at z
 have a := T.trimLen (n+1) x
 have v := hitBound q (T.forest (n+1) (T.kids x))
 unfold hits at z v
 rw [List.filter_cons,List.filter_cons] at z
 split at z
 · simp only [List.length_cons] at z; omega
 · omega

theorem narrowOrbit (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (h : T.nodes.length<2*(quota wide n+1)) (e : T.EC T (n+1) x y) :
 T.Orbit x y := by
 have le : T.nodes.length<quota wide (n+1) := by rw [quota]; split <;> omega
 obtain ⟨R⟩ := T.build T _ (Nat.le_trans (Nat.le_of_lt le) (quotaCapacity wide (n+1)))
 exact pathOrbit R e.ecc (fun _ _ p q k => fullViewAt (limitedRate wide cap (n+1) (.refl _)) le _ (narrowTwins wide cap h (along (record e) p q k)))

end Tree

namespace Piece
open Tree
noncomputable section

theorem plantShape (P : Piece) (n : Nat) : P.plant.shape (n+1) none=bag (P.tops n) := by
 have z : P.plant.starts=[none] := by
   simp [starts,plant,List.filter_cons,List.filter_map,Function.comp_def]
 have h := P.plantTops n
 rw [tops,z,List.map_singleton] at h
 exact List.singleton_inj.mp h

theorem narrowLate (wide : Bool) (n : Nat) :
 ∃ (V : Type) (T : Tree V) (x y : V), T.nodes.length=2*(quota wide n+1) ∧
   (∀ v, T.deg v≤slots wide+1) ∧ T.d x y=1 ∧ T.EC T (n+1) x y ∧ ¬T.Orbit x y := by
 obtain ⟨P,Q,a⟩ := narrowExists wide n
 have p := a.agree.up.1.keep a.agree.sym.plant 1
 have h := convert a.left a.right a.left a.right a.high a.deep a.high a.deep
 refine ⟨_,tree a.left a.right,.inl none,.inr none,?_,
    cappedLe (by cases wide <;> decide : 2≤slots wide) a.left a.right a.capL a.capR,rfl,
    (h _ _ _).mpr (p.trans (swap Q.plant P.plant 1 _ (.inl none))),?_⟩
 · change (P.linked Q).nodes.length=_
   simp only [linked,mix,plant,List.length_append,List.length_map,List.length_cons,a.sizeL,a.sizeR]
   omega
 · intro orbit
   have b := basicLinked a.left a.right
   have eq := shapeMatch b b ((h _ _ _).mp (orbit.same (2*n+1+1)))
   change (P.plant.mix Q.plant 1).shape (2*n+1+1) (.inl none)=
     (P.plant.mix Q.plant 1).shape (2*n+1+1) (.inr none) at eq
   rw [shapeLeft _ _ (by decide : 1≤1),shapeRight _ _ (by decide : 1≤1),
     plantShape,plantShape] at eq
   exact a.diff (bagEq.mp eq)

end
end Piece

namespace Tree
theorem cappedOrbitThreshold (wide : Bool) (n N : Nat) :
 (∃ (V : Type) (T : Tree V) (x y : V), T.nodes.length≤N ∧
   (∀ v, T.deg v≤slots wide+1) ∧ T.EC T (n+1) x y ∧ ¬T.Orbit x y) ↔ 2*(quota wide n+1)≤N := by
 constructor
 · rintro ⟨V,T,x,y,h,c,e,ne⟩
   exact Nat.le_trans (Nat.le_of_not_gt (fun lt => ne (narrowOrbit wide c lt e))) h
 · intro le
   obtain ⟨V,T,x,y,h,c,_,e,ne⟩ := Piece.narrowLate wide n
   exact ⟨V,T,x,y,h ▸ le,c,e,ne⟩

#print axioms cappedOrbitThreshold
end Tree
end Distance
