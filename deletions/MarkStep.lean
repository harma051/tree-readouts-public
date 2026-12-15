import Red
namespace Distance.Piece
variable {P Q : Piece} {n k : Nat}

theorem one.noPair (a : P.one n) : ¬two (P.good n) := by
 obtain ⟨x,_,u⟩ := a
 rintro ⟨y,z,ne,g,h⟩
 exact ne ((u _ g).symm.trans (u _ h))

theorem one.double (a : P.one n) : two ((P.mix P 2).good n) := by
 obtain ⟨x,g,_⟩ := a
 exact ⟨.inl x,.inr x,by simp,(goodL _ _ (by decide) _ _).mpr g,
   (goodR _ _ (by decide) _ _).mpr g⟩

theorem one.left (a : P.one n) (b : Q.noneGood n) (h : 1≤k) : (P.mix Q k).one n := by
 obtain ⟨x,g,u⟩ := a
 refine ⟨.inl x,(goodL _ _ h _ _).mpr g,?_⟩
 rintro (y|y) e
 · exact congrArg Sum.inl (u _ ((goodL _ _ h _ _).mp e))
 · exact False.elim (b y ((goodR _ _ h _ _).mp e))

theorem noneGood.mix (a : P.noneGood n) (b : Q.noneGood n) (h : 1≤k) :
 (P.mix Q k).noneGood n := by
 rintro (y|y) e
 · exact a y ((goodL _ _ h _ _).mp e)
 · exact b y ((goodR _ _ h _ _).mp e)

theorem justOne (h : two (P.good n)) : P.plant.one (n+1) := by
 refine ⟨none,⟨rfl,(P.markRoot n).mpr h⟩,?_⟩
 rintro (_|x) e
 · rfl
 · have := e.1; simp [plant] at this

theorem noMark (h : ¬two (P.good n)) : P.plant.noneGood (n+1) := by
 rintro (_|x) e
 · exact h ((P.markRoot n).mp e.2)
 · have := e.1; simp [plant] at this

theorem one.more (a : P.one n) (b : Q.noneGood n) (h : 1≤k) :
 (P.parallel Q k).one (n+1) ∧ (P.crossed Q k).noneGood (n+1) := by
 have r := justOne a.double
 have l : (Q.box Q).noneGood (n+1) := noMark (by
   rintro ⟨x,_,_,u,_⟩; exact (b.mix b (by decide : 1≤2)) x u)
 have c := noMark (a.left b (by decide : 1≤2)).noPair
 exact ⟨r.left l h,c.mix c h⟩

theorem conflict (a : P.one n) (b : Q.noneGood n) : ¬P.Fits Q n := by
 obtain ⟨x,⟨e,g⟩,_⟩ := a
 rintro ⟨m,h⟩
 exact b (m.f x) ⟨(h x).depth.symm.trans e,(h x).redImp g⟩
end Distance.Piece
