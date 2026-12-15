import Eccentric
namespace Distance
/-- Trees in a forest share a virtual parent, omitted from the vertex set. -/
structure Piece where
 V : Type
 nodes : List V
 ht : V → Nat
 d : V → V → Nat

namespace Piece
def leaf : Piece := ⟨Unit,[()],fun _ => 0,fun _ _ => 0⟩

def mix (P Q : Piece) (k : Nat) : Piece where
 V := Sum P.V Q.V
 nodes := P.nodes.map Sum.inl ++ Q.nodes.map Sum.inr
 ht := Sum.elim P.ht Q.ht
 d
 | .inl x,.inl y => P.d x y
 | .inr x,.inr y => Q.d x y
 | .inl x,.inr y => P.ht x+Q.ht y+k
 | .inr x,.inl y => Q.ht x+P.ht y+k

def plant (P : Piece) : Piece where
 V := Option P.V
 nodes := none :: P.nodes.map some
 ht
 | none => 0
 | some x => P.ht x+1
 d
 | none,none => 0
 | some x,none | none,some x => P.ht x+1
 | some x,some y => P.d x y

def Next (P : Piece) (x y : P.V) := ∃ z, P.d x z=1 ∧ P.d z y+1=P.d x y

structure Basic (P : Piece) : Prop where
 once : P.nodes.Nodup
 all : ∀ x, x∈P.nodes
 zero : ∀ x y, P.d x y=0 ↔ x=y
 sym : ∀ x y, P.d x y=P.d y x
 tri : ∀ x y z, P.d x z≤P.d x y+P.d y z
 split : ∀ x y u v, P.d x u=1 → P.d x v=1 → u≠v →
    P.d u y=P.d x y+1 ∨ P.d v y=P.d x y+1

structure Sound (P : Piece)  : Prop extends Basic P where
 lip : ∀ x y, P.ht x≤P.ht y+P.d x y
 bound : ∀ x y, P.d x y≤P.ht x+P.ht y+2
 up : ∀ x, P.ht x=0 ∨ ∃ y, P.d x y=1 ∧ P.ht y+1=P.ht x
 down : ∀ x u v, P.d x u=1 → P.d x v=1 → u≠v →
    P.ht u=P.ht x+1 ∨ P.ht v=P.ht x+1
 step : ∀ x y, x≠y → P.Next x y ∨ P.ht x=0 ∧ P.d x y=P.ht y+2
 branch : ∀ x y, P.ht x=0 → P.d x y=P.ht y ∨ P.d x y=P.ht y+2
 away : ∀ x y z, P.ht x=0 → P.d x y=P.ht y+2 → P.d x z=1 → P.d z y=P.d x y+1
 separate : ∀ x y z, P.ht x=0 → P.ht y=0 → x≠y →
    P.d x z=P.ht z+2 ∨ P.d y z=P.ht z+2
 grow : ∀ x y, P.ht x=0 → P.d x y=1 → P.ht y=1

variable {P Q : Piece}

theorem singleton : leaf.Sound := by
 constructor
 · constructor <;> simp [leaf]
 all_goals simp [leaf]

theorem Sound.planted (p : P.Sound) : P.plant.Sound := by
 constructor
 · constructor
   · apply List.nodup_cons.mpr
     exact ⟨by simp [plant],List.Pairwise.map some (fun _ _ ne h => ne (Option.some.inj h)) p.once⟩
   · intro x; cases x <;> simp [plant,p.all]
   · intro x y; cases x <;> cases y <;> simp [plant,p.zero]
   · intro x y; cases x <;> cases y <;> simp [plant,p.sym]
   · intro x y z
     rcases x with _|x <;> rcases y with _|y <;> rcases z with _|z <;>
       simp only [plant] <;> try omega
     · have := p.lip z y; rw [p.sym z y] at this; omega
     · have := p.bound x z; omega
     · have := p.lip x y; omega
     · exact p.tri _ _ _
   · intro x y u v a b ne
     rcases x with _|x <;> rcases y with _|y <;> rcases u with _|u <;> rcases v with _|v <;>
       simp only [plant,ne_eq,Option.some.injEq,not_true_eq_false] at * <;> first | contradiction | omega | skip
     · exact p.separate u v y (by omega) (by omega) ne
     · have := p.grow x v (by omega) b; omega
     · have := p.grow x u (by omega) a; omega
     · have := p.down x u v a b ne; omega
     · rcases p.branch x y (by omega) with e|e
       · left; omega
       · exact Or.inr (p.away x y v (by omega) e b)
     · rcases p.branch x y (by omega) with e|e
       · right; omega
       · exact Or.inl (p.away x y u (by omega) e a)
     · exact p.split _ _ _ _ a b ne
 · intro x y
   rcases x with _|x <;> rcases y with _|y <;> simp only [plant] <;> try omega
   have := p.lip x y; omega
 · intro x y
   rcases x with _|x <;> rcases y with _|y <;> simp only [plant] <;> try omega
   have := p.bound x y; omega
 · rintro (_|x)
   · exact Or.inl rfl
   right
   rcases p.up x with h|⟨z,e,h⟩
   · exact ⟨none,by simp [plant,h]⟩
   · exact ⟨some z,e,by simp [plant,h]⟩
 · intro x u v a b ne
   rcases x with _|x <;> rcases u with _|u <;> rcases v with _|v <;>
     simp only [plant,ne_eq,Option.some.injEq,not_true_eq_false] at * <;> first | contradiction | omega | skip
   · have := p.grow x v (by omega) b; omega
   · have := p.grow x u (by omega) a; omega
   · have := p.down x u v a b ne; omega
 · intro x y ne
   left
   rcases x with _|x <;> rcases y with _|y
   · contradiction
   · induction e : P.ht y using Nat.strongRecOn generalizing y with
     | ind m ih =>
       rcases p.up y with h|⟨z,a,b⟩
       · exact ⟨some y,by simp [plant,h,p.zero]⟩
       obtain ⟨w,c,f⟩ := ih (P.ht z) (by omega) z (by simp) rfl
       cases w with
       | none => contradiction
       | some w =>
         refine ⟨some w,c,?_⟩
         simp only [plant] at c f ⊢
         have := p.tri w z y
         have := p.lip y w
         rw [p.sym y w] at this
         rw [p.sym y z] at a; omega
   · rcases p.up x with h|⟨z,a,b⟩
     · exact ⟨none,by simp [plant,h]⟩
     · exact ⟨some z,a,by simp [plant,b]⟩
   · rcases p.step x y (fun h => ne (congrArg some h)) with ⟨z,a,b⟩|⟨a,b⟩
     · exact ⟨some z,a,b⟩
     · exact ⟨none,by simp [plant,a,b]⟩
 · intro x y; cases x <;> cases y <;> simp [plant]
 · intro x y z; cases x <;> cases y <;> simp [plant]
 · intro x y z; cases x <;> cases y <;> simp [plant]
 · intro x y; cases x <;> cases y <;> simp [plant]

end Piece
end Distance
