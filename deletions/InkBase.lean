import InkLift
namespace Distance.Piece
open Tree
variable {P Q R S : Piece} {V W : Type} {T : Tree V} {U : Tree W} {L i : Nat} {c : Int}

theorem singleTag (A : Block (P.mix Q 2) T) (B : Block (R.mix R 2) U)
 (x : P.V) (p : P.ht x=0) (u : ∀ z, P.ht z=0 → x=z)
 (q : Q.V) (v : ∀ z, Q.ht z=0 → q=z)
 (y : R.V) (w : ∀ z, R.ht z=0 → y=z)
 (k) (h : k≤L)
 (l : T.walks (A.fst.atV x) (A.fst.atV x) k≠T.walks (A.snd.atV q) (A.snd.atV q) k)
 (a : T.walks (A.fst.atV x) (A.fst.atV x) k≠U.walks (B.fst.atV y) (B.fst.atV y) k)
 (b : T.walks (A.fst.atV x) (A.fst.atV x) k≠U.walks (B.snd.atV y) (B.snd.atV y) k) :
 (A.ink L).SplitAt (B.ink L) 0 := by
 refine ⟨by intro m e; omega,Ink.zeroLayers _ _,(A.ink L).tag (.inl x),⟨.inl x,⟨p,rfl⟩,?_⟩,?_⟩
 · rintro (z|z) ⟨e,t⟩
   · exact congrArg Sum.inl (u z e)
   · obtain rfl := v z e
     exact False.elim (l (clipped.mp t k h).symm)
 · rintro (z|z) ⟨e,t⟩
   · obtain rfl := w z e
     exact a (clipped.mp t k h).symm
   · obtain rfl := w z e
     exact b (clipped.mp t k h).symm

theorem uniqueRoot (P : Piece) (z : P.plant.V) (h : P.plant.ht z=0) : none=z := by
 cases z
 · rfl
 · simp [plant] at h

theorem highRule (e : P.Lead Q i c) (p : P.Sound) (q : Q.Sound)
 (pos : 0<c) (large : i+2≤L) :
 (P.parallel Q 2).Rule (P.crossed Q 2) L 0 := by
 intro V W T U A B g
 have l := (e.doubleUp.localGap (p.forest p) (q.forest q) A.fst A.snd (fun _ _ => rfl)).2
 have a := (e.plus.localGap (p.forest p) (p.forest q) A.fst B.fst
   (fun k z => clipped.mp g k (by omega))).2
 have b := (e.plus.localGap (p.forest p) (p.forest q) A.fst B.snd
   (fun k z => clipped.mp g k (by omega))).2
 apply singleTag A B none rfl (uniqueRoot _) none (uniqueRoot _) none (uniqueRoot _) (i+2) large
 · intro d
   change A.fst.child.row _=A.snd.child.row _ at d
   dsimp only at l
   rw [d,Int.sub_self] at l; omega
 · intro d
   change A.fst.child.row _=B.fst.child.row _ at d
   dsimp only at a
   rw [d,Int.sub_self] at a; omega
 · intro d
   change A.fst.child.row _=B.snd.child.row _ at d
   dsimp only at b
   rw [d,Int.sub_self] at b; omega

theorem second (A : Block P.plant T) :
 A.child.row 2=P.plant.output 2+1 := by
 rw [A.decompose]
 have e : P.plant.output 0=1 := P.readRoot _
 have z : A.row 0=1 := by rw [Block.row,Tree.walks,if_pos ((T.zero _ _).mpr rfl)]
 simp only [Series.later,Series.conv,e,z,Int.one_mul]

theorem leafTwo (A : Block leaf T) :
 T.walks (A.atV ()) (A.atV ()) 2=1 := by
 rw [A.update,T.reverseWalk,A.update]
 change T.walks A.center A.center 0+0+0=1
 rw [Tree.walks,if_pos ((T.zero _ _).mpr rfl)]; rfl

theorem baseRule (h : 2≤L) : startL.Rule startR L 0 := by
 intro V W T U A B _
 apply singleTag A B none rfl (uniqueRoot _) () (fun _ _ => rfl) none (uniqueRoot _) 2 h
 · change A.fst.child.row 2≠_
   rw [second,leafTwo]; decide
 · change A.fst.child.row 2≠B.fst.child.row 2
   rw [second,second]; decide
 · change A.fst.child.row 2≠B.snd.child.row 2
   rw [second,second]; decide

#print axioms highRule
#print axioms baseRule
end Distance.Piece
