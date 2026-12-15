import UniformRounds
namespace Distance
namespace Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {n : Nat} {x : V} {y : W}

theorem Color.init (h : T.Color U (n+1) x y) : T.EC U n x y := by
 induction n generalizing x y with
 | zero => exact h.radius
 | succ n ih =>
   obtain ⟨a,m,b⟩ := h
   exact ⟨ih a,m,fun z => ⟨(b z).1,ih (b z).2⟩⟩

theorem preserved (h : T.Isomorphic U) (n) : T.Alike U n := by
 obtain ⟨m,b⟩ := forget (invariant h (n+1))
 exact ⟨m,fun x => (b x).init⟩
end Tree

namespace Piece
variable {P Q R S : Piece} {k : Nat}

theorem convert (p : P.Sound) (q : Q.Sound) (r : R.Sound) (s : S.Sound)
 (a : P.Tall k) (b : Q.Tall k) (c : R.Tall k) (d : S.Tall k) (n x y) :
 (tree p q).EC (tree r s) n x y ↔ (P.linked Q).C (R.linked S) n x y := by
 induction n generalizing x y with
 | zero => rw [Tree.EC,C,ecc p q a b,ecc r s c d,Nat.add_right_cancel_iff]
 | succ n ih =>
   rw [Tree.EC,C,ih]
   constructor
   · rintro ⟨h,m,z⟩
     exact ⟨h,m,fun w => ⟨(z w).1,(ih _ _).mp (z w).2⟩⟩
   · rintro ⟨h,m,z⟩
     exact ⟨h,m,fun w => ⟨(z w).1,(ih _ _).mpr (z w).2⟩⟩

theorem fitsIff (p : P.Sound) (q : Q.Sound) (r : R.Sound) (s : S.Sound)
 (a : P.Tall k) (b : Q.Tall k) (c : R.Tall k) (d : S.Tall k) (n) :
 (tree p q).Alike (tree r s) n ↔ (P.linked Q).Fits (R.linked S) n := by
 unfold Tree.Alike Fits
 exact exists_congr fun _ => forall_congr' fun _ => convert p q r s a b c d _ _ _

open Tree
/-- For each positive r, both central-edge trees have exactly the size
    at which the upper bound for eccentricity initialization ends. -/
theorem examplePair (r : Nat) (positive : 1≤r) :
 ∃ (V W : Type) (T : Tree V) (U : Tree W),
   T.nodes.length=price r ∧ U.nodes.length=price r ∧
   T.Alike U r ∧ ¬T.Alike U (r+1) ∧ T.Same U r ∧ ¬T.Same U (r+1) ∧ ¬T.Isomorphic U := by
 cases r with
 | zero => omega
 | succ n =>
   obtain ⟨P,Q,a⟩ := pairs n
   have l := a.left.forest a.left
   have t := a.right.forest a.right
   have b := a.left.forest a.right
   have w := a.high.mixed a.deep 2
   have e := fitsIff l t b b (a.high.mixed a.high 2) (a.deep.mixed a.deep 2) w w
   have f := (e (n+1)).mpr (a.agree.arrange 1)
   have h := a.oneL.more a.noneR (by decide : 1≤1)
   have g := mt (e (n+2)).mp (conflict h.1 h.2)
   have j := uniformConflict l t b b (a.high.mixed a.high 2) (a.deep.mixed a.deep 2) w w (n+1) h.1 h.2
   refine ⟨_,_,tree l t,tree b b,(a.orders 1).1,(a.orders 1).2,f,g,?_,j,fun z => g (preserved z _)⟩
   obtain ⟨m,z⟩ := f
   exact ⟨m,fun x => (z x).weaken⟩

end Piece
namespace Tree
/-- Exact minimum order of a pair surviving r rounds with eccentricity
    initialization. The integer formulation avoids any rounding conventions. -/
theorem exactOrder (r N : Nat) (hr : 1≤r) :
 (∃ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length≤N ∧ U.nodes.length≤N ∧
    T.Alike U r ∧ ¬T.Isomorphic U) ↔ 14*4^r≤3*N+2 := by
 have eq := formula r
 constructor
 · rintro ⟨V,W,T,U,h,_,c,b⟩
   have : ¬ T.nodes.length<price r := fun g => b (initialized g c)
   omega
 · intro h
   obtain ⟨V,W,T,U,a,b,c,_,_,_,g⟩ := Piece.examplePair r hr
   exact ⟨V,W,T,U,by omega,by omega,c,g⟩

#print axioms Piece.examplePair
#print axioms exactOrder
end Tree
end Distance
