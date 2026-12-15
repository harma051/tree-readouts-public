import Hierarchy
import Middle
namespace Deletion

theorem bracket (q : Nat) (h : 1≤q) : ∃ j : Nat, 2^j≤q ∧ q≤2*2^j := by
 induction q using Nat.strongRecOn with
 | ind q ih =>
   by_cases e : q<2
   · exact ⟨0,by simp; omega,by simp; omega⟩
   obtain ⟨j,a,b⟩ := ih (q/2) (by omega) (by omega)
   by_cases t : q/2=2*2^j
   · refine ⟨j+2,?_,?_⟩ <;> simp only [Nat.pow_succ] <;> omega
   · refine ⟨j+1,?_,?_⟩ <;> simp only [Nat.pow_succ] <;> omega

theorem quadBound (q m : Nat) :
 72*m*q ≤ 27*q*q+48*m*m := by
 have sq (x : Int) : 0≤x*x := by
   by_cases h : 0≤x
   · exact Int.mul_nonneg h h
   · have k : 0 ≤ -x := by omega
     simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg k k
 have h := sq (3*(q:Int)-4*(m:Int))
 simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at h
 simp only [←Int.mul_assoc] at h
 have e : (72:Int)*m*q ≤ 27*q*q+48*m*m := by
   simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
   simp only [←Int.mul_assoc]
   omega
 apply Int.ofNat_le.mp
 simpa only [Int.natCast_add,Int.natCast_mul] using e

theorem upper (q) (h : 1≤q) (b) : 2*(vertices (family q b)+1) ≤ 27*q*q := by
 obtain ⟨j,l,u⟩ := bracket q h
 have e := order j q l u b
 have p := quadBound q (2^j)
 rw [show 72*2^j*q=2*(36*2^j*q) by rw [←Nat.mul_assoc,←Nat.mul_assoc],
     show 48*2^j*2^j=2*(24*2^j*2^j) by rw [←Nat.mul_assoc,←Nat.mul_assoc]] at p
 omega

theorem uniform (q N : Nat) (h : 2≤q) (cap : 27*q*q ≤ 2*(N+1)) :
 ∃ x y, vertices x=N ∧ vertices y=N ∧ Hierarchy.FirstAt q x y := by
 have := upper q (by omega) false
 exact everyOrder q N h (by omega)

theorem Hierarchy.cubic (q d : Nat) (hq : 2≤q) :
 2 * Hierarchy.cost q d ≤ 22 + d * (27*(q+d)*(q+d)) := by
 induction d generalizing q with
 | zero => simp [Hierarchy.cost]
 | succ d ih =>
   have e := ih (q+1) (by omega)
   rw [show q+1+d=q+(d+1) by omega] at e
   have h := upper q (by omega) false
   have k : 27*q*q ≤ 27*(q+(d+1))*(q+(d+1)) :=
     Nat.mul_le_mul (Nat.mul_le_mul_left 27 (by omega)) (by omega)
   rw [Hierarchy.cost,Nat.succ_mul d]
   omega

#print axioms uniform
#print axioms Hierarchy.cubic
end Deletion
