import Arrange
namespace Distance.Piece

def two {V : Type} (f : V → Prop) := ∃ x y, x≠y ∧ f x ∧ f y

def red (P : Piece) : Nat → P.V → Prop
 | 0,_ => True
 | n+1,x => two (fun z => P.d x z=1 ∧ P.ht z=P.ht x+1 ∧ red P n z)

def good (P : Piece) (n : Nat) (x) := P.ht x=0 ∧ P.red n x

def one (P : Piece) (n : Nat) := ∃ x, P.good n x ∧ ∀ y, P.good n y → x=y
def noneGood (P : Piece) (n : Nat) := ∀ x, ¬ P.good n x

variable {P Q : Piece} {n k : Nat}

theorem C.redImp {x y} (e : P.C Q n x y) (h : P.red n x) : Q.red n y := by
 induction n generalizing x y with
 | zero => trivial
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

theorem redLeft (P Q : Piece) (h : 1≤k) (n x) :
 (P.mix Q k).red n (.inl x) ↔ P.red n x := by
 induction n generalizing x with
 | zero => exact Iff.rfl
 | succ n ih =>
   have aux (z) : ¬ (P.ht x+Q.ht z+k=1 ∧ Q.ht z=P.ht x+1 ∧
        (P.mix Q k).red n (.inr z)) := by omega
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

theorem redRight (P Q : Piece) (h : 1≤k) (n x) :
 (P.mix Q k).red n (.inr x) ↔ Q.red n x := by
 have v := swap P Q k n (.inr x)
 exact Iff.trans ⟨v.redImp,v.sym.redImp⟩ (redLeft Q P h n x)

theorem redPlant (P : Piece) (n x) : P.plant.red n (some x) ↔ P.red n x := by
 induction n generalizing x with
 | zero => exact Iff.rfl
 | succ n ih =>
   constructor
   · rintro ⟨u,v,ne,a,b⟩
     cases u with
     | none => have f := a.2.1; simp [plant] at f
     | some i =>
       cases v with
       | none => have f := b.2.1; simp [plant] at f
       | some j =>
         exact ⟨i,j,fun e => ne (congrArg some e),⟨a.1,Nat.succ.inj a.2.1,(ih _).mp a.2.2⟩,
           b.1,Nat.succ.inj b.2.1,(ih _).mp b.2.2⟩
   · rintro ⟨u,v,ne,a,b⟩
     exact ⟨some u,some v,fun e => ne (Option.some.inj e),
       ⟨a.1,congrArg Nat.succ a.2.1,(ih _).mpr a.2.2⟩,
       b.1,congrArg Nat.succ b.2.1,(ih _).mpr b.2.2⟩

theorem markRoot (P : Piece) (n) : P.plant.red (n+1) none ↔ two (P.good n) := by
 constructor
 · rintro ⟨u,v,ne,a,b⟩
   cases u with
   | none => have f := a.1; contradiction
   | some i =>
     cases v with
     | none => have f := b.1; contradiction
     | some j =>
       exact ⟨i,j,fun e => ne (congrArg some e),⟨Nat.succ.inj a.1,(P.redPlant _ _).mp a.2.2⟩,
         Nat.succ.inj b.1,(P.redPlant _ _).mp b.2.2⟩
 · rintro ⟨u,v,ne,a,b⟩
   exact ⟨some u,some v,fun e => ne (Option.some.inj e),
     ⟨congrArg Nat.succ a.1,congrArg Nat.succ a.1,(P.redPlant _ _).mpr a.2⟩,
     congrArg Nat.succ b.1,congrArg Nat.succ b.1,(P.redPlant _ _).mpr b.2⟩

theorem goodL (P Q : Piece) (h : 1≤k) (n x) :
 (P.mix Q k).good n (.inl x) ↔ P.good n x :=
 and_congr Iff.rfl (redLeft P Q h n x)

theorem goodR (P Q : Piece) (h : 1≤k) (n x) :
 (P.mix Q k).good n (.inr x) ↔ Q.good n x :=
 and_congr Iff.rfl (redRight P Q h n x)

end Distance.Piece
