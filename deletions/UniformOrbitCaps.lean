import UniformDegrees
import NarrowOrbit
namespace Distance.Tree
open Classical
noncomputable section
variable {V : Type} {T : Tree V} {n : Nat} {x y : V}

def boundedTone (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1) (big : 18≤T.nodes.length)
 (n : Nat) : Control T (T.tone true (n+1)) (quota wide (n+1)) where
 level := Distance.altitude (n+1)
 altitude := T.toneHeight (full:=true) _
 size e := toneSize e
 up := by
   intro x y a b e u v k
   rw [←T.toneClip (full:=true) u n,←T.toneClip (full:=true) v n,k,e]
 gap := by
   intro x y e ne
   rw [←interiorQuota]
   exact toneSeparateAt (interiorCharge wide cap (quotaMin wide 1) (Nat.le_refl _)
     (capAt wide false cap cap big big) n (.refl _)) e ne

theorem cappedSpacing (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (e : T.Color T (n+2) x y) (no : ¬T.Orbit x y) :
 2*quota wide (n+1)+1+T.d x y≤T.nodes.length := by
 have big : 18≤T.nodes.length := by
   have h := spaceColor e no
   rw [price] at h
   have a : 4≤price n := by cases n with
     | zero => exact Nat.le_refl _
     | succ i => rw [price]; have := formula i; have : 0<4^i := Nat.pow_pos (by decide); omega
   omega
 exact Nat.le_of_not_gt (fun h => no ((boundedTone wide cap big n).orbit (toneRecover e) h))

theorem uniformOrbitDegrees (wide : Bool) (n N : Nat) :
 (∃ (V : Type) (T : Tree V) (x y : V), T.nodes.length≤N ∧
   (∀ v, T.deg v≤slots wide+1) ∧ T.Color T (n+1) x y ∧ ¬T.Orbit x y) ↔ 2*(quota wide n+1)≤N := by
 constructor
 · rintro ⟨V,T,x,y,h,c,e,ne⟩
   cases n with
   | zero => exact Nat.le_trans (Nat.le_of_not_gt (fun lt => ne (sharpOrbit lt e))) h
   | succ n =>
     have p := cappedSpacing wide c e ne
     have nz : T.d x y≠0 := by
       intro z
       have t := (T.zero x y).mp z
       subst y
       exact ne ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,rfl,fun _ _ => Iff.rfl⟩
     omega
 · intro le
   obtain ⟨V,T,x,y,h,c,_,e,ne⟩ := Piece.narrowLate wide n
   exact ⟨V,T,x,y,h ▸ le,c,e.weaken,ne⟩

#print axioms cappedSpacing
#print axioms uniformOrbitDegrees
end
end Distance.Tree
