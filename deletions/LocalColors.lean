import CenterEdge
namespace Distance

def Match.add {A B C D : Type} (m : Match A C) (n : Match B D) :
 Match (Sum A B) (Sum C D) :=
 ⟨Sum.map m.f n.f,Sum.map m.g n.g,by rintro (x|x) <;> simp [m.left,n.left],
 by rintro (x|x) <;> simp [m.right,n.right]⟩

def Match.opt {A B : Type} (m : Match A B) : Match (Option A) (Option B) :=
 ⟨Option.map m.f,Option.map m.g,by rintro (_|x) <;> simp [m.left],
 by rintro (_|x) <;> simp [m.right]⟩

namespace Piece
variable (P Q : Piece)

def C : Nat → P.V → Q.V → Prop
 | 0,x,y => P.ht x=Q.ht y
 | n+1,x,y => C n x y ∧ ∃ m : Match P.V Q.V, ∀ z,
      P.d x z=Q.d y (m.f z) ∧ C n z (m.f z)

def Fits (n : Nat) := ∃ m : Match P.V Q.V, ∀ x, P.C Q n x (m.f x)

variable {P Q} {R S : Piece} {n : Nat} {x : P.V} {y : Q.V} {z : R.V}

theorem C.depth (h : P.C Q n x y) : P.ht x=Q.ht y := by
 induction n with
 | zero => exact h
 | succ n ih => exact ih h.1

theorem C.trans (a : P.C Q n x y) (b : Q.C R n y z) : P.C R n x z := by
 induction n generalizing x y z with
 | zero => exact a.depth.trans b.depth
 | succ n ih =>
   obtain ⟨u,i,h⟩ := a
   obtain ⟨v,j,k⟩ := b
   exact ⟨ih u v,⟨j.f ∘ i.f,i.g ∘ j.g,by simp [j.left,i.left],by simp [i.right,j.right]⟩,
     fun w => ⟨(h w).1.trans (k _).1,ih (h w).2 (k _).2⟩⟩

theorem C.sym (h : P.C Q n x y) : Q.C P n y x := by
 induction n generalizing x y with
 | zero => exact h.depth.symm
 | succ n ih =>
   obtain ⟨u,i,a⟩ := h
   refine ⟨ih u,⟨i.g,i.f,i.right,i.left⟩,?_⟩
   intro w
   have v := a (i.g w)
   rw [i.right] at v
   exact ⟨v.1.symm,ih v.2⟩

theorem isoC (m : Match P.V Q.V) (a : ∀ v, P.ht v=Q.ht (m.f v))
 (b : ∀ v w, P.d v w=Q.d (m.f v) (m.f w)) (j v) : P.C Q j v (m.f v) := by
 induction j generalizing v with
 | zero => exact a v
 | succ j ih => exact ⟨ih v,m,fun w => ⟨b v w,ih w⟩⟩

theorem self (P : Piece) (n x) : P.C P n x x :=
 isoC (P:=P) (Q:=P) ⟨id,id,fun _ => rfl,fun _ => rfl⟩ (fun _ => rfl) (fun _ _ => rfl) n x

theorem fitsSelf (P : Piece) (n) : P.Fits P n :=
 ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,P.self n⟩

theorem swap (P Q : Piece) (k n) (x : Sum P.V Q.V) :
 (P.mix Q k).C (Q.mix P k) n x (Sum.swap x) :=
 isoC (P:=P.mix Q k) (Q:=Q.mix P k)
   ⟨Sum.swap,Sum.swap,by rintro (_|_) <;> rfl,by rintro (_|_) <;> rfl⟩
   (by rintro (_|_) <;> rfl) (by rintro (_|_) (_|_) <;> rfl) n x

theorem Fits.sym (h : P.Fits Q n) : Q.Fits P n := by
 obtain ⟨m,z⟩ := h
 refine ⟨⟨m.g,m.f,m.right,m.left⟩,?_⟩
 intro x
 have := (z (m.g x)).sym
 rwa [m.right] at this

theorem Fits.old (h : P.Fits Q (n+1)) : P.Fits Q n := by
 obtain ⟨m,z⟩ := h
 exact ⟨m,fun v => (z v).1⟩

theorem Fits.up (h : P.Fits Q n) :
 P.plant.C Q.plant (n+1) none none ∧
 ∀ x y, P.C Q (n+1) x y → P.plant.C Q.plant (n+1) (some x) (some y) := by
 induction n with
 | zero =>
   constructor
   · obtain ⟨m,z⟩ := h
     refine ⟨rfl,m.opt,?_⟩
     rintro (_|w)
     · exact ⟨rfl,rfl⟩
     · exact ⟨congrArg Nat.succ (z w).depth,congrArg Nat.succ (z w).depth⟩
   · intro i j e
     have g := congrArg Nat.succ e.depth
     obtain ⟨_,m,z⟩ := e
     refine ⟨g,m.opt,?_⟩
     rintro (_|w)
     · exact ⟨g,rfl⟩
     · exact ⟨(z w).1,congrArg Nat.succ (z w).2.depth⟩
 | succ n ih =>
   obtain ⟨a,b⟩ := ih h.old
   constructor
   · obtain ⟨m,z⟩ := h
     refine ⟨a,m.opt,?_⟩
     rintro (_|w)
     · exact ⟨rfl,a⟩
     · exact ⟨congrArg Nat.succ (z w).depth,b _ _ (z w)⟩
   · intro i j e
     have g := congrArg Nat.succ e.depth
     obtain ⟨f,m,z⟩ := e
     refine ⟨b _ _ f,m.opt,?_⟩
     rintro (_|w)
     · exact ⟨g,a⟩
     · exact ⟨(z w).1,b _ _ (z w).2⟩

theorem Fits.plant (h : P.Fits Q n) : P.plant.Fits Q.plant n := by
 cases n with
 | zero =>
   obtain ⟨m,z⟩ := h
   refine ⟨m.opt,?_⟩
   rintro (_|x)
   · rfl
   · exact congrArg Nat.succ (z x).depth
 | succ n =>
   obtain ⟨a,b⟩ := h.old.up
   obtain ⟨m,z⟩ := h
   refine ⟨m.opt,?_⟩
   rintro (_|x)
   · exact a
   · exact b _ _ (z x)
end Piece
end Distance
