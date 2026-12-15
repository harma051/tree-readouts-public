import Impulse
namespace Distance

theorem totalDiff {V : Type} (l : List V) (f g : V → Int) :
 total l (fun i => f i-g i)=total l f-total l g := by
 induction l with
 | nil => rfl
 | cons a l ih =>
   unfold total at *
   simp only [List.map_cons,List.sum_cons,ih]; omega

namespace Series

def later (f : Seq) : Seq
 | 0 => 0
 | n+1 => f n

theorem shift (f g : Seq) : conv f (later g)=later (conv f g) := by
 funext n
 cases n with
 | zero => exact Int.mul_zero _
 | succ n =>
   rw [right,later,Int.mul_zero,Int.zero_add]
   rfl
end Series

namespace Piece
open Series
variable {P : Piece} {V W : Type} {T : Tree V} {U : Tree W}

theorem convInput (P : Piece) (x : P.V) (g : Seq) (n : Nat) :
 conv (tail (P.pulse x)) g n=P.input x (fun y => conv (P.pulse y) g n) := by
 let f (y : P.V) (i : Nat) := if P.d x y=1 then P.pulse y i else 0
 have h : tail (P.pulse x)=(fun i => total P.nodes (fun y => f y i)) := by
   funext i; unfold tail; rw [pulse]; rfl
 rw [h,←totalConv]
 apply congrArg (total _)
 funext y
 by_cases e : P.d x y=1
 · simp [f,e]
 · rw [if_neg e]
   exact zeroL _ _ (i:=n+1) (fun _ _ => if_neg e) (by omega)

theorem Block.transmit (A : Block P T) (B : Block P U) (z w)
 (init : ∀ x, z=A.atV x ↔ w=B.atV x) (x) :
 (fun k => T.walks z (A.atV x) k-U.walks w (B.atV x) k)=
 later (conv (P.pulse x) (fun i => T.walks z A.center i-U.walks w B.center i)) := by
 let g := fun i => T.walks z A.center i-U.walks w B.center i
 funext k
 induction k generalizing x with
 | zero =>
   have e := A.transport B z w init (j:=0) (by intro i u; omega) 0 (by omega) x
   rw [e,Int.sub_self]; rfl
 | succ k ih =>
   rw [A.update,B.update,later]
   have e : P.input x (fun y => T.walks z (A.atV y) k) -
       P.input x (fun y => U.walks w (B.atV y) k) =
       P.input x (fun y => later (conv (P.pulse y) g) k) := by
     unfold input
     rw [←totalDiff]
     apply congrArg (total _)
     funext y
     split
     · exact ih y
     · omega
   have a : P.source x (T.walks z A.center k)-P.source x (U.walks w B.center k)=P.pulse x 0*g k := by
     rw [pulse]; unfold source g; split <;> simp
   change _=conv (P.pulse x) g k
   cases k with
   | zero =>
     have v : P.input x (fun y => later (conv (P.pulse y) g) 0)=0 :=
       noOutput _ _ (fun y => by simp [later])
     rw [v] at e
     rw [conv]; omega
   | succ k =>
     rw [conv,convInput]
     simp only [later] at e
     omega

def Block.subtrace (A : Block P T) (n) :=
 total P.nodes (fun x => T.walks (A.atV x) (A.atV x) n)

theorem Block.contribution (A : Block P T) (B : Block P U) (p : P.Sound) (n) :
 A.subtrace n-B.subtrace n =
 later (later (conv P.weighted (fun k => T.walks A.center A.center k-U.walks B.center B.center k))) n := by
 let g := fun k => T.walks A.center A.center k-U.walks B.center B.center k
 have a (x) :
     (fun k => T.walks (A.atV x) (A.atV x) k-U.walks (B.atV x) (B.atV x) k)=
     later (later (conv (conv (P.pulse x) (P.pulse x)) g)) := by
   have c : (fun i => T.walks (A.atV x) A.center i-U.walks (B.atV x) B.center i)=
      later (conv (P.pulse x) g) := by
     simp only [T.reverseWalk (A.atV x) A.center,U.reverseWalk (B.atV x) B.center]
     exact A.transmit B _ _ (fun y => iff_of_false (A.apart y) (B.apart y)) x
   rw [A.transmit B _ _ (fun y =>
     ⟨fun h => congrArg B.atV (A.inj _ _ h),fun h => congrArg A.atV (B.inj _ _ h)⟩) x,c,shift]
   exact congrArg (fun s => later (later s)) (funext fun i => (assoc _ _ _ i).symm)
 unfold Block.subtrace
 rw [←totalDiff]
 have u (x) := congrFun (a x) n
 simp only [u]
 match n with
 | 0 => exact noOutput _ _ (fun _ => rfl)
 | 1 => exact noOutput _ _ (fun _ => rfl)
 | n+2 =>
   simp only [later]
   rw [totalConv g _ (fun x => conv (P.pulse x) (P.pulse x)),funext (P.norm p)]

#print axioms Block.contribution
end Piece
end Distance
