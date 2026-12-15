import Ink
namespace Distance.Ink
variable {P Q R S : Ink} {n : Nat}

theorem C.keep {x y} (a : P.C Q (n+1) x y) (b : R.Fits S n) (k) :
 (P.mix R k).C (Q.mix S k) (n+1) (.inl x) (.inl y) := by
 induction n generalizing P Q R S with
 | zero =>
   have e := a.depth
   obtain ⟨u,i,f⟩ := a
   obtain ⟨j,g⟩ := b
   refine ⟨u,i.add j,?_⟩
   rintro (z|z)
   · exact ⟨(f z).1,(f z).2⟩
   · exact ⟨congrArg (· + k) ((congrArg (· + R.ht z) e).trans (congrArg (Q.ht y + ·) (g z).depth)),(g z)⟩
 | succ n ih =>
   have e := a.depth
   have prev := b.old
   obtain ⟨u,i,f⟩ := a
   obtain ⟨j,g⟩ := b
   refine ⟨ih u prev,i.add j,?_⟩
   rintro (z|z)
   · exact ⟨(f z).1,ih (f z).2 prev⟩
   · have t := ih (g z) (show P.Fits Q n from ⟨i,fun w => (f w).2.1⟩)
     exact ⟨congrArg (· + k) ((congrArg (· + R.ht z) e).trans (congrArg (Q.ht y + ·) (g z).depth)),
       ((swap P R k _ (.inr z)).trans t).trans (swap S Q k _ (.inl (j.f z)))⟩

theorem C.other {x y} (a : R.C S (n+1) x y) (b : P.Fits Q n) (k) :
 (P.mix R k).C (Q.mix S k) (n+1) (.inr x) (.inr y) :=
 ((swap P R k _ (.inr x)).trans (a.keep b k)).trans (swap S Q k _ (.inl y))

theorem Fits.mix (a : P.Fits Q n) (b : R.Fits S n) (k) :
 (P.mix R k).Fits (Q.mix S k) n := by
 cases n with
 | zero =>
   obtain ⟨i,f⟩ := a
   obtain ⟨j,g⟩ := b
   refine ⟨i.add j,?_⟩
   rintro (z|z)
   · exact f z
   · exact g z
 | succ n =>
   have c := a.old
   have d := b.old
   obtain ⟨i,f⟩ := a
   obtain ⟨j,g⟩ := b
   refine ⟨i.add j,?_⟩
   rintro (z|z)
   · exact (f z).keep d k
   · exact (g z).other c k

def box (P Q : Ink) (a : Series.Seq) := (P.mix Q 2).plant a

def parallel (P Q : Ink) (k : Nat) (a : Series.Seq) := (P.box P a).mix (Q.box Q a) k
def crossed (P Q : Ink) (k : Nat) (a : Series.Seq) := (P.box Q a).mix (P.box Q a) k

/-- Match the four blocks by identity, moving the middle two.
    Every other block need only agree for the preceding number of rounds. -/
theorem Fits.arrange (h : P.Fits Q n) (k) (tag : Series.Seq) :
 (P.parallel Q k tag).Fits (P.crossed Q k tag) (n+1) := by
 have a := (P.fitsSelf n).mix h 2
 have b := h.sym.mix (Q.fitsSelf n) 2
 let f : (P.parallel Q k tag).V → (P.crossed Q k tag).V
   | .inl none => .inl none
   | .inr none => .inr none
   | .inl (some (.inl x)) => .inl (some (.inl x))
   | .inl (some (.inr x)) => .inr (some (.inl x))
   | .inr (some (.inl y)) => .inl (some (.inr y))
   | .inr (some (.inr y)) => .inr (some (.inr y))
 let g : (P.crossed Q k tag).V → (P.parallel Q k tag).V
   | .inl none => .inl none
   | .inr none => .inr none
   | .inl (some (.inl x)) => .inl (some (.inl x))
   | .inr (some (.inl x)) => .inl (some (.inr x))
   | .inl (some (.inr y)) => .inr (some (.inl y))
   | .inr (some (.inr y)) => .inr (some (.inr y))
 refine ⟨⟨f,g,by rintro ((_ | (_|_))|(_ | (_|_))) <;> rfl,
     by rintro ((_ | (_|_))|(_ | (_|_))) <;> rfl⟩,?_⟩
 rintro ((_ | (x|x))|(_ | (y|y)))
 · exact (a.up tag).1.keep (b.plant tag) k
 · exact ((a.up tag).2 _ _ ((P.self _ x).keep h 2)).keep (b.plant tag) k
 · have v := (swap P P 2 (n+1) (.inr x)).trans ((P.self _ x).keep h 2)
   exact (((a.up tag).2 _ _ v).keep (b.plant tag) k).trans
     (swap (P.box Q tag) (P.box Q tag) k _ (.inl (some (.inl x))))
 · exact (b.up tag).1.other (a.plant tag) k
 · have v := (swap Q Q 2 (n+1) (.inl y)).trans ((Q.self _ y).other h.sym 2)
   exact (((b.up tag).2 _ _ v).other (a.plant tag) k).trans
     (swap (P.box Q tag) (P.box Q tag) k _ (.inr (some (.inr y))))
 · exact ((b.up tag).2 _ _ ((Q.self _ y).other h.sym 2)).other (a.plant tag) k

#print axioms Fits.arrange
end Distance.Ink
