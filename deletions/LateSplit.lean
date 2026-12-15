import Motion
namespace Distance.Piece
open Tree

theorem centersAgree {P Q : Piece} {n} (a : Pair n P Q) :
 (tree a.left a.right).EC (tree a.left a.right) (n+1) (.inl none) (.inr none) := by
 have p := a.agree.up.1.keep a.agree.sym.plant 1
 exact (convert a.left a.right a.left a.right a.high a.deep a.high a.deep _ _ _).mpr
   (p.trans (swap Q.plant P.plant 1 _ (.inl none)))

theorem centersSplit {P Q : Piece} {n} (a : Pair n P Q) :
 ¬(tree a.left a.right).Color (tree a.left a.right) (n+2) (.inl none) (.inr none) := by
 rintro ⟨_,m,u⟩
 obtain ⟨x,⟨h,g⟩,_⟩ := a.oneL
 let v : (P.linked Q).V := .inl (some x)
 have here : (P.linked Q).red (n+1) v :=
   (redLeft _ _ (by decide) _ _).mpr ((P.redPlant _ _).mpr g)
 have there := readRed a.left a.right a.left a.right a.high a.deep a.high a.deep n
    v _ (u v).2 here
 have edge : (P.linked Q).d (.inr none) (m.f v)=1 :=
   (u v).1.symm.trans (congrArg Nat.succ h)
 have lev : (P.linked Q).ht (m.f v)=1 := by
   have z := (u v).2.radius
   rw [ecc _ _ a.high a.deep,ecc _ _ a.high a.deep] at z
   have l : (P.linked Q).ht v=1 := congrArg Nat.succ h
   omega
 generalize m.f v=w at there edge lev
 rcases w with w|(_|y)
 · change 0+P.plant.ht w+1=1 at edge
   change P.plant.ht w=1 at lev; omega
 · contradiction
 · exact a.noneR y ⟨Nat.succ.inj lev,(Q.redPlant _ _).mp
      ((redRight _ _ (by decide) _ _).mp there)⟩

theorem late (n) :
 ∃ (V : Type) (T : Tree V) (x y : V),
   T.nodes.length=2*(price n+1) ∧ T.EC T (n+1) x y ∧ ¬T.EC T (n+2) x y ∧
   T.Color T (n+1) x y ∧ ¬T.Color T (n+2) x y ∧ ¬T.Orbit x y := by
 obtain ⟨P,Q,p⟩ := pairs n
 have e := centersAgree p
 have f := centersSplit p
 refine ⟨_,tree p.left p.right,.inl none,.inr none,?_,e,
   fun h => f h.weaken,e.weaken,f,fun h => f (h.equal _)⟩
 change (P.linked Q).nodes.length=_
 simp only [linked,mix,plant,List.length_append,List.length_map,List.length_cons,p.sizeL,p.sizeR]
 omega

end Distance.Piece

namespace Distance.Tree

/-- A single tree can have an unresolved orbit at round r exactly
    when the order budget reaches twice the cost of a branch plus a root. -/
theorem exactOrbit (r N : Nat) (p : 1≤r) :
 (∃ (V : Type) (T : Tree V) (x y : V), T.nodes.length≤N ∧
   T.EC T r x y ∧ ¬T.Orbit x y) ↔ 7*4^r+2≤3*N := by
 cases r with
 | zero => omega
 | succ n =>
   have eq := formula n
   rw [Nat.pow_succ]
   constructor
   · rintro ⟨V,T,x,y,h,e,f⟩
     have g : ¬T.nodes.length<2*(price n+1) := fun g => f (orbitBound g e)
     omega
   · intro h
     obtain ⟨V,T,x,y,a,b,_,_,_,z⟩ := Piece.late n
     exact ⟨V,T,x,y,by omega,b,z⟩

theorem exactSplit (r N : Nat) (p : 1≤r) :
 (∃ (V : Type) (T : Tree V) (x y : V), T.nodes.length≤N ∧
   T.EC T r x y ∧ ¬T.EC T (r+1) x y) ↔ 7*4^r+2≤3*N := by
 constructor
 · rintro ⟨V,T,x,y,h,e,f⟩
   exact (exactOrbit r N p).mp ⟨V,T,x,y,h,e,fun g => f (g.same _)⟩
 · intro h
   cases r with
   | zero => omega
   | succ n =>
     have := formula n
     rw [Nat.pow_succ] at h
     obtain ⟨V,T,x,y,a,b,c,_⟩ := Piece.late n
     exact ⟨V,T,x,y,by omega,b,c⟩

#print axioms Piece.late
#print axioms exactOrbit
#print axioms exactSplit
end Distance.Tree
