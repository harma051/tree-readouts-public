import InkBase
namespace Distance

namespace Tree
variable {V W : Type} (T : Tree V) (U : Tree W)

/-- Ordinary distance updates. At initialization only, supply eccentricity
    and the closed-walk counts for lengths 0 through L, inclusive. -/
def DC (L : Nat) : Nat → V → W → Prop
 | 0,x,y => T.ecc x=U.ecc y ∧ ∀ i≤L, T.walks x x i=U.walks y y i
 | n+1,x,y => DC L n x y ∧ ∃ m : Match V W, ∀ z,
      T.d x z=U.d y (m.f z) ∧ DC L n z (m.f z)

def Together (L n : Nat) := ∃ m : Match V W, ∀ v, T.DC U L n v (m.f v)

def AtRound (L n : Nat) := ¬T.Together U L n ∧ (∀ k, n=k+1 → T.Together U L k)

theorem DC.all {L n} (e : T.Together U L n) (k) (h : k≤n) : T.Together U L k := by
 induction n with
 | zero => rwa [show k=0 by omega]
 | succ n ih =>
   by_cases z : k=n+1
   · rwa [z]
   obtain ⟨m,p⟩ := e
   exact ih ⟨m,fun v => (p v).1⟩ (by omega)

theorem exactRound {L n} (e : T.AtRound U L n) (k) :
 T.Together U L k ↔ k<n := by
 constructor
 · intro g
   apply Classical.byContradiction
   intro h
   exact e.1 (DC.all T U g n (by omega))
 · intro g
   exact DC.all T U (e.2 (n-1) (by omega)) k (by omega)

theorem short {L} (h : L<2) (n x y) : T.DC U L n x y ↔ T.EC U n x y := by
 induction n generalizing x y with
 | zero =>
   rw [DC,EC]
   refine ⟨And.left,fun a => ⟨a,?_⟩⟩
   intro i e
   match i with
   | 0 => rw [walks,walks,if_pos ((T.zero _ _).mpr rfl),if_pos ((U.zero _ _).mpr rfl)]
   | 1 =>
     have loop {Z : Type} (G : Tree Z) (v) : G.walks v v 1=0 := by
       rw [walks]
       apply noOutput
       intro u
       rw [adj,walks]
       split <;> split <;> first | omega | rfl
     rw [loop,loop]
   | _+2 => omega
 | succ n ih =>
   rw [DC,EC,ih]
   exact and_congr Iff.rfl (exists_congr fun _ => forall_congr' fun _ => and_congr Iff.rfl (ih _ _))

end Tree
namespace Piece
open Tree
variable {P Q R S : Piece} {k L i n : Nat} {c : Int}

def painted (p : P.Sound) (q : Q.Sound) (L : Nat) : Ink :=
 ⟨P.linked Q,fun x => clip L ((tree p q).walks x x)⟩

theorem translate (p : P.Sound) (q : Q.Sound) (r : R.Sound) (s : S.Sound)
 (a : P.Tall k) (b : Q.Tall k) (c : R.Tall k) (d : S.Tall k) (n x y) :
 (tree p q).DC (tree r s) L n x y ↔ (painted p q L).C (painted r s L) n x y := by
 induction n generalizing x y with
 | zero =>
   rw [DC,Ink.C,ecc p q a b,ecc r s c d,Nat.add_right_cancel_iff]
   exact and_congr Iff.rfl clipped.symm
 | succ n ih =>
   rw [DC,Ink.C,ih]
   constructor
   · rintro ⟨h,m,z⟩
     exact ⟨h,m,fun w => ⟨(z w).1,(ih _ _).mp (z w).2⟩⟩
   · rintro ⟨h,m,z⟩
     exact ⟨h,m,fun w => ⟨(z w).1,(ih _ _).mpr (z w).2⟩⟩

theorem halvesInk (p : P.Sound) (q : Q.Sound) (L) :
 painted p q L =
 (((onLeft p q).ink L).plant (clip L (onLeft p q).row)).mix
   (((onRight p q).ink L).plant (clip L (onRight p q).row)) 1 := by
 apply congrArg (Ink.mk _)
 funext v
 rcases v with (_|_)|(_|_) <;> rfl

theorem closeInk (e : P.Lead Q i c)
 (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (b : (P.mix Q 2).Sound)
 (a : P.Tall k) (z : Q.Tall k) (w : P.Rule Q L n) (low : L<i+2) :
 (tree l r).AtRound (tree b b) L (n+1) ∧
 (painted l r L).SplitAt (painted b b L) (n+1) := by
 let A := onLeft l r
 let B := onRight l r
 let X := onLeft b b
 let Y := onRight b b
 have p : clip L A.row=clip L B.row :=
   clipped.mpr fun j h => Int.sub_eq_zero.mp ((e.doubleUp.diag l r).1 j (by omega))
 have q : clip L A.row=clip L X.row :=
   clipped.mpr fun j h => Int.sub_eq_zero.mp ((e.compare l r b).1 j (by omega))
 have y : clip L A.row=clip L Y.row := q.trans (clipped.mpr fun j _ =>
   (swapCopies (P.mix Q 2).plant 1).preserves b b (.inl none) j)
 have h : (painted l r L).SplitAt (painted b b L) (n+1) := by
   rw [halvesInk,halvesInk]
   change (((A.ink L).plant _).mix ((B.ink L).plant (clip L B.row)) _).SplitAt
     (((X.ink L).plant (clip L X.row)).mix ((Y.ink L).plant (clip L Y.row)) _) _
   rw [←p,←q,←y]
   exact painting A B X Y _ rfl p.symm q.symm y.symm (w A.fst B.fst p) _ (by decide)
 have m (j) : (tree l r).Together (tree b b) L j ↔ (painted l r L).Fits (painted b b L) j :=
   exists_congr fun _ => forall_congr' fun _ =>
     translate l r b b (a.mixed a 2) (z.mixed z 2) (a.mixed z 2) (a.mixed z 2) j _ _
 exact ⟨⟨fun d => h.fail ((m _).mp d),fun j u => (m _).mpr (h.1 j u)⟩,h⟩

#print axioms closeInk
end Piece
end Distance
