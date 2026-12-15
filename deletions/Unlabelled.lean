import BackEdge
import Staircase
namespace Distance.Piece
open Tree
variable {P Q R S : Piece} {k L n : Nat}

theorem flatConflict (p : P.Sound) (q : Q.Sound) (r : R.Sound) (s : S.Sound)
 (a : P.Tall k) (b : Q.Tall k) (c : R.Tall k) (d : S.Tall k)
 (e : (painted p q L).SplitAt (painted r s L) (n+1)) :
 ¬(tree p q).EqualAt (tree r s) L (n+1) := by
 obtain ⟨_,⟨f,g,h⟩,t,⟨x,⟨u,z⟩,_⟩,v⟩ := e
 change (P.linked Q).ht x=0 at u
 rintro ⟨m,l⟩
 have j := (l x).strip.radius
 rw [ecc p q a b,ecc r s c d] at j
 refine v (m.f x) ⟨show (R.linked S).ht (m.f x)=0 by omega,
    plainRed p q r s a b c d n x _ (l x) t ?_ z⟩
 intro i y eq low
 have gi := g i (show (P.linked Q).ht i<n+1 by omega)
 have hy := h y (show (R.linked S).ht y<n+1 by omega)
 exact gi.trans ((congrArg f eq).trans hy.symm)

theorem closeRule {i : Nat} {c : Int} (e : P.Lead Q i c)
 (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (b : (P.mix Q 2).Sound)
 (a : P.Tall k) (z : Q.Tall k) (w : P.Rule Q L n) (low : L<i+2) :
 (tree l r).AtRound (tree b b) L (n+1) ∧ ¬(tree l r).EqualAt (tree b b) L (n+1) := by
 obtain ⟨g,h⟩ := closeInk e l r b a z w low
 exact ⟨g,flatConflict l r b b (a.mixed a 2) (z.mixed z 2) (a.mixed z 2) (a.mixed z 2) h⟩

end Distance.Piece
namespace Distance.Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {r : Nat}

theorem plainTrade (base : ¬ T.Same U (r+1))
 (fast : ∃ a, T.freq (cutoff r) a%2=1 ∧ U.freq (cutoff r) a%2=0)
 (ladder : ∀ s k, r=s+k+1 → ∀ L, cutoff s≤L → L<cutoff (s+1) →
    T.AtRound U L (k+1) ∧ ¬T.EqualAt U L (k+1))
 (h : ∀ L k, T.Together U L k ↔ k≤r ∧ L<cutoff (r-k)) (L k) :
 T.EqualAt U L k ↔ k≤r ∧ L<cutoff (r-k) := by
 constructor
 · intro e
   have p : k≤r := by
     apply Nat.le_of_not_gt
     intro v
     obtain ⟨m,g⟩ := e.less (Nat.le_refl _) v
     exact base ⟨m,fun i => (g i).strip⟩
   refine ⟨p,?_⟩
   apply Nat.lt_of_not_ge
   intro w
   cases k with
   | zero =>
     obtain ⟨a,x,y⟩ := fast
     rw [Nat.sub_zero] at w
     rw [e.initial _ w a] at x
     omega
   | succ k =>
     exact (ladder (r-(k+1)) k (by omega) _ (Nat.le_refl _) (increase _)).2
       (e.less w (Nat.le_refl _))
 · intro g
   obtain ⟨m,v⟩ := (h L k).mpr g
   exact ⟨m,fun i => (v i).strip⟩

#print axioms plainTrade
end Distance.Tree
