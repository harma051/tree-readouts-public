import Layer
import Threshold
namespace Deletion
open Threshold
def red (z : Int) : Nat := (z%5).toNat
def reduce (x : Triple) : V := (red x.1,red x.2.1,red x.2.2)
theorem r5 (x) : red (x%5) = red x := by unfold red; omega
theorem ra (x y) : red (x+y) = (red x+red y)%5 := by unfold red; omega
theorem rs (x y) : red (x-y) = (red x+4*red y)%5 := by unfold red; omega
theorem rm (x y) : red (x*y) = (red x*red y)%5 := by
 have h := Int.mul_emod x y 5
 have p : (red x : Int) = x%5 := by unfold red; omega
 have t : (red y : Int) = y%5 := by unfold red; omega
 have c : ((red x * red y : Nat) : Int) = x%5 * (y%5) := by rw [Int.natCast_mul,p,t]
 have q := congrArg (fun n : Int => n%5) c
 dsimp at q
 unfold red at *
 omega

theorem reduceMinus (x y) : reduce (minus x y) = Threshold.sub (reduce x) (reduce y) := by
 simp only [reduce,minus,rs,Threshold.sub]
theorem reduceBil (x y) : reduce (bil x y) = B (reduce x) (reduce y) := by
 rcases x with ⟨a,b,c⟩; rcases y with ⟨d,e,f⟩
 simp only [reduce,bil,B,ra,rs,rm,show red 4=4 by rfl,show red 2=2 by rfl,
   Nat.mul_mod_mod,Nat.mod_mul_mod,Nat.mod_add_mod,Nat.add_mod_mod,Prod.mk.injEq]
 simp only [Nat.mul_assoc]
 repeat' first | constructor | omega
end Deletion
