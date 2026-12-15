import ChainCredit
namespace Distance.Tree
open Classical
noncomputable section
variable {V : Type} {T : Tree V} {x y : V} {n : Nat}

def shadeControl (T : Tree V) (n) : Control T (T.shade (n+1)) (price n) where
 level := height (n+1)
 altitude := T.heightShade _
 size e := sizeEq e
 up e u v k := along e u v k
 gap e ne := separation T T n _ _ e ne

def toneControl (T : Tree V) (n) : Control T (T.tone false (n+1)) (price (n+1)) where
 level := Distance.altitude (n+1)
 altitude := T.toneHeight (full:=false) _
 size e := toneSize e
 up := by
   intro x y a b e u v k
   rw [←T.toneClip (full:=false) u n,←T.toneClip (full:=false) v n,k,e]
 gap e ne := toneSeparate (toneCharge (full:=false) T T n) e ne

theorem spaceEC (e : T.EC T (n+1) x y) (no : ¬T.Orbit x y) :
 2*price n+1+T.d x y≤T.nodes.length := by
 exact Nat.le_of_not_gt (fun h => no ((T.shadeControl n).orbit (record e) h))

theorem spaceColor (e : T.Color T (n+2) x y) (no : ¬T.Orbit x y) :
 2*price (n+1)+1+T.d x y≤T.nodes.length := by
 exact Nat.le_of_not_gt (fun h => no ((T.toneControl n).orbit (toneRecover (full:=false) e) h))

/-- At minimum order only the central edge can hide a distinction. -/
theorem onlyCenters (e : T.Color T (n+2) x y) (no : ¬T.Orbit x y)
 (h : T.nodes.length=2*(price (n+1)+1)) : T.top x ∧ T.top y ∧ T.d x y=1 := by
 have z : x≠y := by
   intro a
   subst y
   exact no ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,rfl,fun _ _ => Iff.rfl⟩
 have := spaceColor e no
 have i : T.d x y=1 := by have := mt (T.zero x y).mp z; omega
 exact ⟨T.tied i e.radius,T.tied ((T.sym y x).trans i) e.radius.symm,i⟩

#print axioms spaceEC
#print axioms spaceColor
#print axioms onlyCenters
end
end Distance.Tree
