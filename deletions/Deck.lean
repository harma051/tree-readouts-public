import Std
namespace Deletion

/-- The characteristic polynomial of a forest, represented by its
integer values. The second polynomial deletes the root, or is zero
if the root was already removed. -/
abbrev Poly := Int → Int
structure Card where
 size : Nat
 d : Poly
 e : Poly

def keep (x y : Card) : Card :=
 ⟨x.size+y.size, fun z => z*x.d z*y.d z - x.e z*y.d z - x.d z*y.e z,
  fun z => x.d z*y.d z⟩
def erase (x y : Card) : Card :=
 ⟨x.size+y.size+1, fun z => x.d z*y.d z, fun _ => 0⟩
def blank : Card := ⟨0,fun _ => 1,fun _ => 0⟩

theorem keepComm (x y) : keep x y = keep y x := by
 unfold keep
 congr 1
 · omega
 · funext z
   rw [Int.mul_assoc,Int.mul_assoc,Int.mul_comm (y.d z) (x.d z),
     Int.mul_comm (y.e z),Int.mul_comm (y.d z)]
   omega
 · funext z; exact Int.mul_comm _ _

theorem eraseComm (x y) : erase x y = erase y x := by
 unfold erase
 rw [Nat.add_comm x.size y.size]
 simp only [Int.mul_comm]

abbrev Obs := Card → Int
abbrev Func := Obs → Int
def atom (x : Card) : Func := fun f => f x
def diff (X Y : Func) : Func := fun f => X f - Y f
def add (X Y : Func) : Func := fun f => X f + Y f
def both (f : Obs) (x y : Card) := f (keep x y) + f (erase x y)
def join (X Y : Func) : Func := fun f => X fun x => Y (both f x)

inductive Finite : Func → Prop where
 | single (x) : Finite (atom x)
 | plus {X Y} : Finite X → Finite Y → Finite (add X Y)
 | minus {X Y} : Finite X → Finite Y → Finite (diff X Y)

variable {X Y U W : Func}
theorem Finite.linear (h : Finite X) (f g : Obs) (a : Int) :
 X (fun x => f x + g x) = X f + X g ∧
 X (fun x => f x - g x) = X f - X g ∧
 X (fun x => a * f x) = a * X f ∧ X (fun _ => 0) = 0 := by
 induction h with
 | single => exact ⟨rfl,rfl,rfl,rfl⟩
 | plus _ _ ih ig => simp only [add,ih.1,ig.1,ih.2.1,ig.2.1,ih.2.2.1,ig.2.2.1,
       ih.2.2.2,ig.2.2.2,Int.mul_add]; repeat' first | constructor | omega
 | minus _ _ ih ig => simp only [diff,ih.1,ig.1,ih.2.1,ig.2.1,ih.2.2.1,ig.2.2.1,
       ih.2.2.2,ig.2.2.2,Int.mul_sub]; repeat' first | constructor | omega

theorem Finite.zero (h : Finite X) : X (fun _ => 0) = 0 :=
 (h.linear (fun _ => 0) (fun _ => 0) 0).2.2.2
theorem Finite.sum (h : Finite X) (f g : Obs) :
 X (fun x => f x + g x) = X f + X g := (h.linear f g 0).1
theorem Finite.sub (h : Finite X) (f g : Obs) :
 X (fun x => f x - g x) = X f - X g := (h.linear f g 0).2.1
theorem Finite.mul (h : Finite X) (a : Int) (f : Obs) :
 X (fun x => a * f x) = a * X f := (h.linear f f a).2.2.1
theorem Finite.right (h : Finite X) (f : Obs) (a : Int) :
 X (fun x => f x * a) = X f * a := by
 simp only [Int.mul_comm _ a]; exact h.mul _ _

theorem Finite.exchange (h : Finite X) (g : Finite Y) (f : Card → Card → Int) :
 X (fun x => Y (f x)) = Y (fun y => X (fun x => f x y)) := by
 induction h with
 | single => rfl
 | plus _ _ ih ig => unfold add; rw [g.sum,ih,ig]
 | minus _ _ ih ig => unfold diff; rw [g.sub,ih,ig]

theorem Finite.joined (h : Finite X) (g : Finite Y) : Finite (join X Y) := by
 induction h with
 | single x =>
   induction g with
   | single y => exact .plus (.single (keep x y)) (.single (erase x y))
   | plus _ _ ih ig => exact .plus ih ig
   | minus _ _ ih ig => exact .minus ih ig
 | plus _ _ ih ig => exact .plus ih ig
 | minus _ _ ih ig => exact .minus ih ig

theorem commute (h : Finite X) (g : Finite Y) : join X Y = join Y X := by
 funext f
 unfold join
 rw [h.exchange g]
 have s (x y) : both f x y = both f y x := by
   unfold both; rw [keepComm x y,eraseComm x y]
 exact congrArg Y (funext fun y => congrArg X (funext fun x => s x y))

theorem distribute (h : Finite X) (Y U : Func) :
 join X (diff Y U) = diff (join X Y) (join X U) := by
 funext f
 exact h.sub _ _

/-- Bilinear cancellation of the two arrangements. -/
theorem switch (x : Finite X) (y : Finite Y) (u : Finite U) (w : Finite W) :
 diff (join (join X U) (join Y W)) (join (join X W) (join Y U)) =
 diff (join (join (diff X Y) (diff U W)) (join Y W))
      (join (join (diff X Y) W) (join Y (diff U W))) := by
 rw [distribute (.minus x y),distribute y,distribute ((Finite.minus x y).joined w)]
 have dl (a b c : Func) : join (diff a b) c = diff (join a c) (join b c) := rfl
 simp only [dl]
 rw [commute (y.joined w) (y.joined u)]
 funext f; unfold diff; omega
end Deletion
