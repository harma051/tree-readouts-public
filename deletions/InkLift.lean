import InkRise
namespace Distance.Piece
open Series Tree
variable {P Q : Piece} {V W : Type} {T : Tree V} {U : Tree W}
variable {L i n : Nat} {c : Int}

theorem Lead.plus (e : P.Lead Q i c) :
 (P.mix P 2).Lead (P.mix Q 2) i c := by
 intro t
 obtain ⟨d,a,b,h,g,p,q⟩ := e t
 exact ⟨_,_,_,h,by rw [show a+a-(a+b)=a-b by omega]; exact g,p.sum p,p.sum q⟩

theorem Lead.under (e : P.Lead Q i c) (p : P.Sound) (q : Q.Sound)
 (A : Block P.plant T) (B : Block Q.plant U)
 (h : clip L A.row=clip L B.row) (small : L<i+2) :
 clip L A.child.row=clip L B.child.row := by
 by_cases z : i≤L
 · have g := e.localGap p q A B (fun k v => clipped.mp h k (by omega))
   exact clipped.mpr (fun k u => Int.sub_eq_zero.mp (g.1 k (by omega)))
 · have g := e.raise.output p.planted q.planted
   have v (k) (w : k≤L) := Int.sub_eq_zero.mp (g.1 k (by omega))
   apply clipped.mpr
   intro k u
   rw [A.decompose,B.decompose,v k u]
   match k with
   | 0 | 1 => rfl
   | j+2 =>
     simp only [later]
     exact congrArg (_+·) (sameConv (fun _ w => v _ (by omega)) (fun _ w =>
       sameConv (fun _ r => v _ (by omega)) (fun _ r => clipped.mp h _ (by omega))))

theorem painting
 (a : Block (P.mix P 2) T) (b : Block (Q.mix Q 2) T)
 (x y : Block (P.mix Q 2) U) (tag : Seq)
 (l : clip L a.row=tag) (r : clip L b.row=tag)
 (u : clip L x.row=tag) (v : clip L y.row=tag)
 (h : (a.fst.ink L).SplitAt (b.fst.ink L) n)
 (k) (pos : 1≤k) :
 (((a.ink L).plant tag).mix ((b.ink L).plant tag) k).SplitAt
   (((x.ink L).plant tag).mix ((y.ink L).plant tag) k) (n+1) := by
 rw [a.mixInk,b.mixInk,x.mixInk,y.mixInk,a.snd.sameInk a.fst (L:=L) rfl,
    b.snd.sameInk b.fst (L:=L) rfl,x.fst.sameInk a.fst (u.trans l.symm),
    x.snd.sameInk b.fst (u.trans r.symm),y.fst.sameInk a.fst (v.trans l.symm),
    y.snd.sameInk b.fst (v.trans r.symm)]
 exact h.more tag pos

def Rule (P Q : Piece) (L n : Nat) :=
 ∀ {V W : Type} {T : Tree V} {U : Tree W} (A : Block P T) (B : Block Q U),
   clip L A.row=clip L B.row → (A.ink L).SplitAt (B.ink L) n

theorem Rule.up (w : P.Rule Q L n) (e : P.Lead Q i c)
 (p : P.Sound) (q : Q.Sound) (low : L<i+2) :
 (P.parallel Q 2).Rule (P.crossed Q 2) L (n+1) := by
 intro V W T U A B h
 let a := A.fst.child
 let b := A.snd.child
 let x := B.fst.child
 let y := B.snd.child
 let tag := clip L a.row
 have r : clip L b.row=tag := (e.doubleUp.under (p.forest p) (q.forest q)
   A.fst A.snd rfl low).symm
 have u : clip L x.row=tag := (e.plus.under (p.forest p) (p.forest q)
   A.fst B.fst h low).symm
 have v : clip L y.row=tag := (e.plus.under (p.forest p) (p.forest q)
   A.fst B.snd h low).symm
 have root (R : Piece) (D : Block R.plant T) (g : clip L D.child.row=tag) :
    D.ink L=(D.child.ink L).plant tag := by
   rw [←g]
   apply congrArg (Ink.mk _)
   funext z; cases z <;> rfl
 have root' (R : Piece) (D : Block R.plant U) (g : clip L D.child.row=tag) :
    D.ink L=(D.child.ink L).plant tag := by
   rw [←g]
   apply congrArg (Ink.mk _)
   funext z; cases z <;> rfl
 rw [A.mixInk,B.mixInk,root _ A.fst rfl,root _ A.snd r,root' _ B.fst u,root' _ B.snd v]
 exact painting a b x y tag rfl r u v (w a.fst b.fst r.symm) _ (by decide)

#print axioms Rule.up
end Distance.Piece
