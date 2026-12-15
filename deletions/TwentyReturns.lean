import ReducedInputs
namespace Distance.GF.Twenty
open Distance.GF
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option Elab.async false

open Series
def approx (a : Seq) : Nat → Seq
 | 0 => one
 | q+1 => fun k => match k with
   | 0 => 1
   | j+1 => -conv (tail a) (approx a q) j

theorem approxEq (a : Seq) (q i : Nat) (h : i≤q) : approx a q i=inv a i := by
 induction q generalizing i with
 | zero =>
   obtain rfl : i=0 := by omega
   rw [inv];rfl
 | succ q ih =>
   cases i with
   | zero => rw [inv];rfl
   | succ i =>
     rw [inv,approx]
     apply congrArg Neg.neg
     apply sameConv (fun _ _ => rfl)
     intro j e
     rw [dif_pos e,ih j (by omega)]

theorem compute (a : Seq) : inv (den a) = fun i => approx (one ⊟ later (later a)) i i := by
 funext i
 rw [den,zz,approxEq _ _ _ (Nat.le_refl _)]

def leaf := roof empty
def edge1 := roof leaf
def cherry := roof (join leaf leaf)
def path3 := roof edge1

theorem case1 :
 (join (roof (roof (join leaf (join cherry path3)))) (roof (join (roof path3) (roof (join leaf (join edge1 edge1)))))).r 10 -
 (join (roof (roof (join edge1 (join edge1 path3)))) (roof (join (roof path3) (roof (join leaf (join leaf cherry)))))).r 10 = -4 := by
 simp only [leaf,edge1,cherry,path3,roof,join,empty,compute]
 decide +kernel

theorem case2 :
 (join (roof (join leaf (join leaf (join leaf (join cherry cherry))))) (roof (join leaf (join edge1 (join edge1 (join edge1 edge1)))))).r 12 -
 (join (roof (join leaf (join leaf (join edge1 (join edge1 cherry))))) (roof (join leaf (join leaf (join edge1 (join edge1 cherry)))))).r 12 = 8 := by
 simp only [leaf,edge1,cherry,path3,roof,join,empty,compute]
 decide +kernel

theorem case3 :
 (join (roof (join leaf (join leaf (join cherry (roof (join leaf (join leaf leaf))))))) (roof (join edge1 (join edge1 (join edge1 cherry))))).r 12 -
 (join (roof (join leaf (join edge1 (join edge1 (roof (join leaf (join leaf leaf))))))) (roof (join leaf (join edge1 (join cherry cherry))))).r 12 = 16 := by
 simp only [leaf,edge1,cherry,path3,roof,join,empty,compute]
 decide +kernel

theorem case4 :
 (join (roof (join leaf (join leaf (join cherry (roof (join leaf edge1)))))) (roof (join edge1 (join edge1 (join edge1 path3))))).r 12 -
 (join (roof (join leaf (join edge1 (join edge1 (roof (join leaf edge1)))))) (roof (join leaf (join edge1 (join cherry path3))))).r 12 = 8 := by
 simp only [leaf,edge1,cherry,path3,roof,join,empty,compute]
 decide +kernel

theorem case5 :
 (join (roof (join leaf (join cherry (roof (join leaf cherry))))) (roof (join edge1 (join edge1 (roof (join edge1 edge1)))))).r 14 -
 (join (roof (join leaf (join cherry (roof (join edge1 edge1))))) (roof (join edge1 (join edge1 (roof (join leaf cherry)))))).r 14 = 8 := by
 simp only [leaf,edge1,cherry,path3,roof,join,empty,compute]
 decide +kernel

theorem case6 :
 (join (roof (roof (join leaf (join leaf (join cherry cherry))))) (roof (roof (join edge1 (join edge1 (join edge1 edge1)))))).r 14 -
 (join (roof (roof (join leaf (join edge1 (join edge1 cherry))))) (roof (roof (join leaf (join edge1 (join edge1 cherry)))))).r 14 = 8 := by
 simp only [leaf,edge1,cherry,path3,roof,join,empty,compute]
 decide +kernel

#print axioms case1
#print axioms case2
#print axioms case3
#print axioms case4
#print axioms case5
#print axioms case6
end
end Distance.GF.Twenty
