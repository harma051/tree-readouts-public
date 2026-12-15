import Cutoffs
namespace Distance
namespace Tree
variable {V W : Type} (T : Tree V) (U : Tree W)

/-- Distance refinement initialized only by a finite diagonal prefix. -/
def RC (L : Nat) : Nat → V → W → Prop
 | 0,x,y => ∀ i≤L, T.walks x x i=U.walks y y i
 | n+1,x,y => RC L n x y ∧ ∃ m : Match V W, ∀ z,
      T.d x z=U.d y (m.f z) ∧ RC L n z (m.f z)

def EqualAt (L n : Nat) := ∃ m : Match V W, ∀ v, T.RC U L n v (m.f v)

variable {T U} {n L : Nat} {x : V} {y : W}
theorem DC.strip (h : T.DC U L n x y) : T.RC U L n x y := by
 induction n generalizing x y with
 | zero => exact h.2
 | succ n ih =>
   obtain ⟨a,m,z⟩ := h
   exact ⟨ih a,m,fun i => ⟨(z i).1,ih (z i).2⟩⟩

theorem RC.strip (h : T.RC U L n x y) : T.Color U n x y := by
 induction n generalizing x y with
 | zero => trivial
 | succ n ih =>
   obtain ⟨a,m,z⟩ := h
   exact ⟨ih a,m,fun i => ⟨(z i).1,ih (z i).2⟩⟩

theorem EqualAt.initial (h : T.EqualAt U L n) (j) (u : j≤L) (a) : T.freq j a=U.freq j a := by
 obtain ⟨m,g⟩ := h
 have zero {x y} (e : T.RC U L n x y) : T.walks x x j=U.walks y y j := by
   induction n with
   | zero => exact e j u
   | succ n ih => exact ih (fun i => (g i).1) e.1
 exact counts (T:=T) (U:=U) m (fun i => T.walks i i j) (fun i => U.walks i i j)
    (fun i => zero (g i)) a

theorem EqualAt.less {k M} (e : T.EqualAt U L n) (u : M≤L) (w : k≤n) : T.EqualAt U M k := by
 have aux {x y} (h : T.RC U L n x y) : T.RC U M k x y := by
   clear e
   induction n generalizing k x y with
   | zero =>
     rw [show k=0 by omega]
     exact fun i z => h i (by omega)
   | succ n ih =>
     obtain ⟨a,m,b⟩ := h
     cases k with
     | zero => exact ih (by omega) a
     | succ k => exact ⟨ih (by omega) a,m,fun v => ⟨(b v).1,ih (by omega) (b v).2⟩⟩
 obtain ⟨m,g⟩ := e
 exact ⟨m,fun i => aux (g i)⟩
end Tree

namespace Piece
open Tree
variable {P Q R S : Piece} {k L n : Nat}

theorem previous (p : P.Sound) (q : Q.Sound) (x : (P.linked Q).V) :
 ∃ w, (P.linked Q).d x w=1 ∧ (P.linked Q).ht w=(P.linked Q).ht x-1 := by
 rcases x with x|x
 · rcases p.planted.up x with h|⟨u,f,g⟩
   · exact ⟨.inr none,by simp [linked,mix,h]; rfl,by change 0=P.plant.ht x-1; omega⟩
   · exact ⟨.inl u,f,show P.plant.ht u=P.plant.ht x-1 by omega⟩
 · rcases q.planted.up x with h|⟨u,f,g⟩
   · exact ⟨.inl none,by simp [linked,mix,h]; rfl,by change 0=Q.plant.ht x-1; omega⟩
   · exact ⟨.inr u,f,show Q.plant.ht u=Q.plant.ht x-1 by omega⟩

theorem outward (p : P.Sound) (q : Q.Sound) (a : P.Tall k) (b : Q.Tall k)
 (x w z : (P.linked Q).V) (v : (P.linked Q).d x w=1)
 (u : (P.linked Q).ht w=(P.linked Q).ht x-1)
 (h : (P.linked Q).d x z=1) (d : z≠w) :
 (P.linked Q).ht z=(P.linked Q).ht x+1 := by
 let T := tree p q
 have m := T.lip x z
 have t := ecc p q a b
 change ∀ y, T.ecc y=_ at t
 have := t x
 have := t w
 have := t z
 by_cases h' : T.ecc z≤T.ecc x
 · exact False.elim (d (T.downhill _ _ _ h v h' (by omega)))
 change _ ≤ _ + (P.linked Q).d x z at m
 omega

end Piece
end Distance
