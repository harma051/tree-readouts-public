import Extremes
namespace Distance.Piece
variable {P Q R S : Piece} {k : Nat}

theorem back (p : P.Sound) (q : Q.Sound) (x : (P.linked Q).V) :
 ∃ y, (P.linked Q).d x y=1 ∧ (P.linked Q).ht y≤(P.linked Q).ht x := by
 rcases x with x|x
 · rcases p.planted.up x with h|⟨u,f,g⟩
   · exact ⟨.inr none,by simp [linked,mix,h]; rfl,Nat.zero_le _⟩
   · exact ⟨.inl u,f,show P.plant.ht u≤P.plant.ht x by omega⟩
 · rcases q.planted.up x with h|⟨u,f,g⟩
   · exact ⟨.inl none,by simp [linked,mix,h]; rfl,Nat.zero_le _⟩
   · exact ⟨.inr u,f,show Q.plant.ht u≤Q.plant.ht x by omega⟩

theorem three (r : R.Sound) (s : S.Sound) (c : R.Tall k) (d : S.Tall k)
 {x i j u : (R.linked S).V} (e : i≠j) (f : i≠u) (g : j≠u)
 (a : (R.linked S).d x i=1) (b : (R.linked S).d x j=1) (v : (R.linked S).d x u=1) :
 (R.linked S).red 1 x := by
 let T := tree r s
 have high (y z) (p : T.d x y=1) (q : T.d x z=1) (ne : y≠z)
     (l : (R.linked S).ht y≠(R.linked S).ht x+1) :
     (R.linked S).ht z=(R.linked S).ht x+1 := by
   have m := T.lip x y
   have n := T.lip x z
   have t := ecc r s c d
   change ∀ w, T.ecc w=_ at t
   have := t x
   have := t y
   have := t z
   by_cases h : T.ecc z≤T.ecc x
   · exact False.elim (ne (T.downhill _ _ _ p q (by omega) h))
   omega
 by_cases t : (R.linked S).ht i=(R.linked S).ht x+1
 · by_cases h : (R.linked S).ht j=(R.linked S).ht x+1
   · exact ⟨i,j,e,⟨a,t,trivial⟩,b,h,trivial⟩
   · exact ⟨i,u,f,⟨a,t,trivial⟩,v,high _ _ b v g h,trivial⟩
 · exact ⟨j,u,g,⟨b,high _ _ a b e t,trivial⟩,v,high _ _ a v f t,trivial⟩

theorem readRed (p : P.Sound) (q : Q.Sound) (r : R.Sound) (s : S.Sound)
 (a : P.Tall k) (b : Q.Tall k) (c : R.Tall k) (d : S.Tall k) (n x y)
 (e : (tree p q).Color (tree r s) (n+1) x y) (h : (P.linked Q).red (n+1) x) :
 (R.linked S).red (n+1) y := by
 have eq {j i u} (g : (tree p q).Color (tree r s) (j+1) i u) :
     (P.linked Q).ht i=(R.linked S).ht u := by
   have t := g.radius
   rw [ecc p q a b,ecc r s c d] at t; omega
 induction n generalizing x y with
 | zero =>
   obtain ⟨_,m,z⟩ := e
   obtain ⟨i,j,ne,⟨u,f,_⟩,v,g,_⟩ := h
   obtain ⟨w,l,t⟩ := back p q x
   have inject {i j} (h : i≠j) : m.f i≠m.f j := by
     intro k
     have := congrArg m.g k
     rw [m.left,m.left] at this; contradiction
   exact three r s c d (inject ne)
     (inject (show i≠w by intro a; subst i; omega))
     (inject (show j≠w by intro a; subst j; omega))
     ((z i).1.symm.trans u) ((z j).1.symm.trans v) ((z w).1.symm.trans l)
 | succ n ih =>
   have w := eq e
   obtain ⟨_,m,z⟩ := e
   obtain ⟨i,j,ne,⟨u,f,l⟩,v,g,t⟩ := h
   refine ⟨m.f i,m.f j,?_,⟨(z i).1.symm.trans u,
     (eq (z i).2).symm.trans (by rw [f,w]),ih _ _ (z i).2 l⟩,
     (z j).1.symm.trans v,(eq (z j).2).symm.trans (by rw [g,w]),ih _ _ (z j).2 t⟩
   intro k
   have := congrArg m.g k
   rw [m.left,m.left] at this; contradiction

theorem uniformConflict (p : P.Sound) (q : Q.Sound) (r : R.Sound) (s : S.Sound)
 (a : P.Tall k) (b : Q.Tall k) (c : R.Tall k) (d : S.Tall k) (n)
 (l : (P.linked Q).one (n+1)) (f : (R.linked S).noneGood (n+1)) :
 ¬(tree p q).Same (tree r s) (n+1) := by
 rintro ⟨m,z⟩
 obtain ⟨x,⟨g,h⟩,_⟩ := l
 have v := (z x).radius
 rw [ecc p q a b,ecc r s c d] at v
 exact f (m.f x) ⟨by omega,readRed p q r s a b c d n x _ (z x) h⟩

end Distance.Piece
