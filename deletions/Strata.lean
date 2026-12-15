import InkMark
namespace Distance.Ink
variable {P Q : Ink} {n : Nat} {f : Nat → Series.Seq}

def Strata (P : Ink) (n : Nat) (f : Nat → Series.Seq) :=
 ∀ x, P.ht x<n → P.tag x=f (P.ht x)

theorem Strata.mix (p : P.Strata n f) (q : Q.Strata n f) (k) :
 (P.mix Q k).Strata n f := by
 rintro (x|x) h
 · exact p x h
 · exact q x h

def extend (f : Nat → Series.Seq) (t : Series.Seq) : Nat → Series.Seq
 | 0 => t
 | i+1 => f i

theorem Strata.box (p : P.Strata n f) (q : Q.Strata n f) (t) :
 (P.box Q t).Strata (n+1) (extend f t) := by
 rintro (_|x) h
 · rfl
 · exact p.mix q 2 x (Nat.lt_of_succ_lt_succ h)

def Layers (P Q : Ink) (n : Nat) := ∃ f, P.Strata n f ∧ Q.Strata n f

theorem zeroLayers (P Q : Ink) : P.Layers Q 0 :=
 ⟨fun _ _ => 0,fun _ u => False.elim (Nat.not_lt_zero _ u),
   fun _ u => False.elim (Nat.not_lt_zero _ u)⟩

theorem Layers.more (p : P.Layers Q n) (k a) :
 (P.parallel Q k a).Layers (P.crossed Q k a) (n+1) := by
 obtain ⟨f,g,h⟩ := p
 exact ⟨extend f a,(g.box g a).mix (h.box h a) k,(g.box h a).mix (g.box h a) k⟩
end Distance.Ink
