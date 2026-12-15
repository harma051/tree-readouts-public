import InkStep
namespace Distance.Ink

def two {V : Type} (f : V → Prop) := ∃ x y, x≠y ∧ f x ∧ f y

def red (P : Ink) (t : Series.Seq) : Nat → P.V → Prop
 | 0,x => P.tag x=t
 | n+1,x => two (fun z => P.d x z=1 ∧ P.ht z=P.ht x+1 ∧ red P t n z)

def good (P : Ink) (t : Series.Seq) (n : Nat) (x) := P.ht x=0 ∧ P.red t n x

def one (P : Ink) (t : Series.Seq) (n : Nat) := ∃ x, P.good t n x ∧ ∀ y, P.good t n y → x=y
def noneGood (P : Ink) (t : Series.Seq) (n : Nat) := ∀ x, ¬ P.good t n x

variable {P Q : Ink} {n k : Nat} {t a : Series.Seq}

theorem C.redImp {x y} (e : P.C Q n x y) (h : P.red t n x) : Q.red t n y := by
 induction n generalizing x y with
 | zero => exact e.2.symm.trans h
 | succ n ih =>
   have w := e.depth
   obtain ⟨_,m,z⟩ := e
   obtain ⟨i,j,ne,⟨a,b,c⟩,d,f,g⟩ := h
   refine ⟨m.f i,m.f j,?_,⟨(z i).1.symm.trans a,
     (z i).2.depth.symm.trans (by rw [b,w]),ih (z i).2 c⟩,
     (z j).1.symm.trans d,(z j).2.depth.symm.trans (by rw [f,w]),ih (z j).2 g⟩
   intro v
   have := congrArg m.g v
   rw [m.left,m.left] at this; contradiction

theorem redLeft (P Q : Ink) (h : 1≤k) (n x) :
 (P.mix Q k).red t n (.inl x) ↔ P.red t n x := by
 induction n generalizing x with
 | zero => exact Iff.rfl
 | succ n ih =>
   have aux (z) : ¬ (P.ht x+Q.ht z+k=1 ∧ Q.ht z=P.ht x+1 ∧
        (P.mix Q k).red t n (.inr z)) := by omega
   constructor
   · rintro ⟨u,v,ne,a,b⟩
     cases u with
     | inr z => exact False.elim (aux z a)
     | inl i =>
       cases v with
       | inr z => exact False.elim (aux z b)
       | inl j =>
         exact ⟨i,j,fun e => ne (congrArg Sum.inl e),⟨a.1,a.2.1,(ih _).mp a.2.2⟩,
           b.1,b.2.1,(ih _).mp b.2.2⟩
   · rintro ⟨u,v,ne,a,b⟩
     exact ⟨.inl u,.inl v,fun e => ne (Sum.inl.inj e),⟨a.1,a.2.1,(ih _).mpr a.2.2⟩,
       b.1,b.2.1,(ih _).mpr b.2.2⟩

theorem redRight (P Q : Ink) (h : 1≤k) (n x) :
 (P.mix Q k).red t n (.inr x) ↔ Q.red t n x := by
 have v := swap P Q k n (.inr x)
 exact Iff.trans ⟨v.redImp,v.sym.redImp⟩ (redLeft Q P h n x)

theorem redPlant (P : Ink) (n x) : (P.plant a).red t n (some x) ↔ P.red t n x := by
 induction n generalizing x with
 | zero => exact Iff.rfl
 | succ n ih =>
   constructor
   · rintro ⟨u,v,ne,a,b⟩
     cases u with
     | none => have f := a.2.1; simp [plant,ht,Piece.plant] at f
     | some i =>
       cases v with
       | none => have f := b.2.1; simp [plant,ht,Piece.plant] at f
       | some j =>
         exact ⟨i,j,fun e => ne (congrArg some e),⟨a.1,Nat.succ.inj a.2.1,(ih _).mp a.2.2⟩,
           b.1,Nat.succ.inj b.2.1,(ih _).mp b.2.2⟩
   · rintro ⟨u,v,ne,a,b⟩
     exact ⟨some u,some v,fun e => ne (Option.some.inj e),
       ⟨a.1,congrArg Nat.succ a.2.1,(ih _).mpr a.2.2⟩,
       b.1,congrArg Nat.succ b.2.1,(ih _).mpr b.2.2⟩

theorem markRoot (P : Ink) (n) : (P.plant a).red t (n+1) none ↔ two (P.good t n) := by
 constructor
 · rintro ⟨u,v,ne,a,b⟩
   cases u with
   | none => have f := a.1; contradiction
   | some i =>
     cases v with
     | none => have f := b.1; contradiction
     | some j =>
       exact ⟨i,j,fun e => ne (congrArg some e),⟨Nat.succ.inj a.1,(P.redPlant (t:=t) _ _).mp a.2.2⟩,
         Nat.succ.inj b.1,(P.redPlant (t:=t) _ _).mp b.2.2⟩
 · rintro ⟨u,v,ne,a,b⟩
   exact ⟨some u,some v,fun e => ne (Option.some.inj e),
     ⟨congrArg Nat.succ a.1,congrArg Nat.succ a.1,(P.redPlant (t:=t) _ _).mpr a.2⟩,
     congrArg Nat.succ b.1,congrArg Nat.succ b.1,(P.redPlant (t:=t) _ _).mpr b.2⟩

theorem goodL (P Q : Ink) (h : 1≤k) (n x) :
 (P.mix Q k).good t n (.inl x) ↔ P.good t n x :=
 and_congr Iff.rfl (redLeft P Q h n x)

theorem goodR (P Q : Ink) (h : 1≤k) (n x) :
 (P.mix Q k).good t n (.inr x) ↔ Q.good t n x :=
 and_congr Iff.rfl (redRight P Q h n x)

variable {P Q : Ink} {n k : Nat} {t a : Series.Seq}

theorem one.noPair (a : P.one t n) : ¬two (P.good t n) := by
 obtain ⟨x,_,u⟩ := a
 rintro ⟨y,z,ne,g,h⟩
 exact ne ((u _ g).symm.trans (u _ h))

theorem one.double (a : P.one t n) : two ((P.mix P 2).good t n) := by
 obtain ⟨x,g,_⟩ := a
 exact ⟨.inl x,.inr x,by simp,(goodL _ _ (by decide) _ _).mpr g,
   (goodR _ _ (by decide) _ _).mpr g⟩

theorem one.left (a : P.one t n) (b : Q.noneGood t n) (h : 1≤k) : (P.mix Q k).one t n := by
 obtain ⟨x,g,u⟩ := a
 refine ⟨.inl x,(goodL _ _ h _ _).mpr g,?_⟩
 rintro (y|y) e
 · exact congrArg Sum.inl (u _ ((goodL _ _ h _ _).mp e))
 · exact False.elim (b y ((goodR _ _ h _ _).mp e))

theorem noneGood.mix (a : P.noneGood t n) (b : Q.noneGood t n) (h : 1≤k) :
 (P.mix Q k).noneGood t n := by
 rintro (y|y) e
 · exact a y ((goodL _ _ h _ _).mp e)
 · exact b y ((goodR _ _ h _ _).mp e)

theorem justOne (h : two (P.good t n)) : (P.plant a).one t (n+1) := by
 refine ⟨none,⟨rfl,(P.markRoot (a:=a) (t:=t) n).mpr h⟩,?_⟩
 rintro (_|x) e
 · rfl
 · have := e.1; simp [plant,ht,Piece.plant] at this

theorem noMark (h : ¬two (P.good t n)) : (P.plant a).noneGood t (n+1) := by
 rintro (_|x) e
 · exact h ((P.markRoot (a:=a) (t:=t) n).mp e.2)
 · have := e.1; simp [plant,ht,Piece.plant] at this

theorem one.more (p : P.one t n) (b : Q.noneGood t n) (h : 1≤k) :
 (P.parallel Q k a).one t (n+1) ∧ (P.crossed Q k a).noneGood t (n+1) := by
 have r := justOne (a:=a) p.double
 have l : (Q.box Q a).noneGood t (n+1) := noMark (by
   rintro ⟨x,_,_,u,_⟩; exact (b.mix b (by decide : 1≤2)) x u)
 have c := noMark (a:=a) (p.left b (by decide : 1≤2)).noPair
 exact ⟨r.left l h,c.mix c h⟩

theorem conflict (a : P.one t n) (b : Q.noneGood t n) : ¬P.Fits Q n := by
 obtain ⟨x,⟨e,g⟩,_⟩ := a
 rintro ⟨m,h⟩
 exact b (m.f x) ⟨(h x).depth.symm.trans e,(h x).redImp g⟩
end Distance.Ink
