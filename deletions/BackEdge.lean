import Flat
namespace Distance.Piece
open Tree
variable {P Q R S : Piece} {k L n : Nat}

theorem exchangeParent (p : P.Sound) (q : Q.Sound) (r : R.Sound) (s : S.Sound)
 (c : R.Tall k) (d : S.Tall k)
 (x y) (e : (tree p q).RC (tree r s) L 1 x y) (t)
 (tags : ∀ i j, (P.linked Q).ht i=(P.linked Q).ht x-1 →
    (R.linked S).ht j=(R.linked S).ht y-1 →
    (painted p q L).tag i=(painted r s L).tag j)
 (h : (painted p q L).red t 1 x) : (painted r s L).red t 1 y := by
 obtain ⟨w,v,u⟩ := previous p q x
 obtain ⟨z,l,o⟩ := previous r s y
 obtain ⟨_,m,f⟩ := e
 obtain ⟨i,j,g,⟨a,b,ai⟩,a',b',aj⟩ := h
 change (P.linked Q).ht i=(P.linked Q).ht x+1 at b
 change (P.linked Q).ht j=(P.linked Q).ht x+1 at b'
 have inject {i j} (h : i≠j) : m.f i≠m.f j := by
   intro w
   have := congrArg m.g w
   rw [m.left,m.left] at this; contradiction
 have hi := inject (show i≠w by intro e; subst i; omega)
 have hj := inject (show j≠w by intro e; subst j; omega)
 have ne := inject g
 have marks (i) : (painted r s L).tag (m.f i)=(painted p q L).tag i :=
   (clipped.mpr (f i).2).symm
 have f1 : (R.linked S).d y (m.f i)=1 := (f i).1.symm.trans a
 have f2 : (R.linked S).d y (m.f j)=1 := (f j).1.symm.trans a'
 have f3 : (R.linked S).d y (m.f w)=1 := (f w).1.symm.trans v
 have red1 : (painted r s L).tag (m.f i)=t := (marks i).trans ai
 have red2 : (painted r s L).tag (m.f j)=t := (marks j).trans aj
 have high := outward r s c d y z
 have backtag := (marks w).trans (tags w z u o)
 by_cases h1 : m.f i=z
 · subst z
   exact ⟨m.f j,m.f w,hj,⟨f2,high _ l o f2 ne.symm,red2⟩,
     f3,high _ l o f3 hi.symm,backtag.trans red1⟩
 by_cases h2 : m.f j=z
 · subst z
   exact ⟨m.f i,m.f w,hi,⟨f1,high _ l o f1 ne,red1⟩,
     f3,high _ l o f3 hj.symm,backtag.trans red2⟩
 exact ⟨m.f i,m.f j,ne,⟨f1,high _ l o f1 h1,red1⟩,f2,high _ l o f2 h2,red2⟩

theorem plainRed (p : P.Sound) (q : Q.Sound) (r : R.Sound) (s : S.Sound)
 (a : P.Tall k) (b : Q.Tall k) (c : R.Tall k) (d : S.Tall k)
 (n x y) (e : (tree p q).RC (tree r s) L (n+1) x y) (t)
 (tags : ∀ i j, (P.linked Q).ht i=(R.linked S).ht j →
    (P.linked Q).ht i<(P.linked Q).ht x+(n+1) →
    (painted p q L).tag i=(painted r s L).tag j)
 (h : (painted p q L).red t (n+1) x) : (painted r s L).red t (n+1) y := by
 have eq {j i u} (g : (tree p q).RC (tree r s) L (j+1) i u) :
     (P.linked Q).ht i=(R.linked S).ht u := by
   have v := g.strip.radius
   rw [ecc p q a b,ecc r s c d] at v; omega
 induction n generalizing x y with
 | zero =>
   have := eq e
   exact exchangeParent p q r s c d x y e t (fun i j u v => tags i j (by omega) (by omega)) h
 | succ n ih =>
   have w := eq e
   obtain ⟨_,m,z⟩ := e
   obtain ⟨i,j,ne,⟨u,f,l⟩,v,g,b'⟩ := h
   change (P.linked Q).ht i=(P.linked Q).ht x+1 at f
   change (P.linked Q).ht j=(P.linked Q).ht x+1 at g
   refine ⟨m.f i,m.f j,?_,⟨(z i).1.symm.trans u,
     (eq (z i).2).symm.trans (by rw [f,w]; rfl),ih _ _ (z i).2
       (fun i j u v => tags i j u (by omega)) l⟩,
     (z j).1.symm.trans v,(eq (z j).2).symm.trans (by rw [g,w]; rfl),
     ih _ _ (z j).2 (fun i j u v => tags i j u (by omega)) b'⟩
   intro u
   have := congrArg m.g u
   rw [m.left,m.left] at this; contradiction

#print axioms plainRed
end Distance.Piece
