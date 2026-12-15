import Fifth
namespace Deletion.Mixed
open Signal Messages Expansion Hierarchy Tree

def tune (t : Tree) := node (node (node (node t nil) nil) tip) leaf
def adjust (z : Triple) :=
 bil (bil (bil (bil z (1,0,0)) (1,0,0)) (16,16,16)) (4,2,1)

def factor (i : Int) := power i * power i * 4096

variable {x y : Tree} {q : Nat} {i : Int}

theorem tuneAgree (p : Agree q x y) : Agree q (tune x) (tune y) :=
 lhs (lhs (lhs (lhs p _) _) _) _

theorem tuneGap (p : Agree q x y) :
 gap q (tune x) (tune y) = adjust (gap q x y) := by
 unfold tune
 rw [through (lhs (lhs (lhs p _) _) _),through (lhs (lhs p _) _),through (lhs p _),through p,
     zeroFull tip,zeroFull leaf,zeroFull nil]
 rfl

theorem adjustValue (z : Triple) :
 test (adjust z) = 16*(z.1-6*z.2.1+9*z.2.2) := by
 rcases z with ⟨a,b,c⟩
 simp only [adjust,test,bil]
 omega

theorem adjustOne (z : Triple) (j : Int) :
 test (adjust (bil z (mul j unitV))) = 16*j*test z := by
 rw [adjustValue]
 rcases z with ⟨a,b,c⟩
 simp only [bil,mul,unitV,test,Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,
   Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
 simp only [← Int.mul_assoc]
 omega

theorem tunedZero (g : Good q x y i) (a b c d : Bool) :
 atZero (tune (node (component x y a b) (component x y c d))) = mul (factor i) unitV := by
 have t : atZero tip=mul 1 (16,16,16) := by rw [zeroFull]; rfl
 have n : atZero nil=mul 1 (1,0,0) := by rw [zeroFull]; rfl
 have u : atZero leaf=mul 1 (4,2,1) := by rw [zeroFull]; rfl
 simp only [tune,zeroNode,scaleCell g,t,n,u,mulBil,Int.mul_one]
 change mul _ (mul 4096 unitV) = _
 rw [mulMul]; rfl

theorem nontrivial (g : Good q x y i) : factor i ≠ 0 :=
 Int.mul_ne_zero (Int.mul_ne_zero (powerNZ g) (powerNZ g)) (by decide)

theorem redPower (g : Good q x y i) :
 reduce (atZero (component x y false false)) = Threshold.v := by
 rw [scaleCell g]
 have s := g.scalar
 simp only [mul,unitV,reduce,rm,power,sq]
 rcases s with u|u <;> rw [u] <;> decide

def checkV (x : Threshold.V) := (x.1+4*x.2.1+4*x.2.2)%5 ≠ 0
instance (x) : Decidable (checkV x) := by unfold checkV; infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem transfer (u z) (hu : sign u) (hz : ok z) :
 checkV (fifth u z) := by
 rcases hu with rfl|rfl <;> rcases hz with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def last (x y : Tree) (q : Nat) :=
 test (gap (5*q) (tune (arrangement x y false)) (tune (arrangement x y true)))

theorem lastGap (g : Good q x y i) (h : 0<q) :
 Agree (5*q) (tune (arrangement x y false)) (tune (arrangement x y true)) ∧ last x y q ≠ 0 := by
 obtain ⟨p,e⟩ := jointFormula g.small h (redPower g)
 refine ⟨tuneAgree p,?_⟩
 have hs : sign (reduce (atZero y)) := by rw [g.right]; exact signOf _ g.scalar
 have a := transfer _ _ hs g.live
 rw [←e] at a
 unfold last; rw [tuneGap p,adjustValue]
 refine Int.mul_ne_zero (by decide) ?_
 unfold checkV reduce red at a
 unfold gap
 simp only at a
 omega

#print axioms lastGap
end Deletion.Mixed
