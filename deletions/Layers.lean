import Collective
import Simultaneous

namespace Deletion.Messages
open Signal Expansion Hierarchy Threshold
variable {k q : Nat} {x y : Tree}

def point (n : Nat) (D : Func) : Int := test (coeff D n)
def weight (z : V) := (z.1+4*z.2.1+4*z.2.2)%5

theorem pointPlus (n a b) :
 point n (add a b) = point n a + point n b := by
 simp only [point,test,coeff,mom,layer,add]; omega
theorem pointMinus (n a b) :
 point n (diff a b) = point n a - point n b := by
 simp only [point,test,coeff,mom,layer,diff]; omega
theorem project (x) : red (test x) = weight (reduce x) := by
 simp only [weight,test,reduce,red]; omega

def exactTerms (k : Nat) (s : Shape) := (rest k s).filter fun a => decide (degree a=k)

def residue (w z : V) : List Shape → Nat
 | [] => 0
 | a::l => (weight (eval w z a)+residue w z l)%5

theorem degEq (k s) : ∀ a ∈ exactTerms k s, degree a=k := by
 intro a ha; simpa using (List.mem_filter.mp ha).2

theorem residueCorrect (p : Agree q x y) {l} (e : ∀ a∈l, degree a=k) :
 red (point (k*q) (total x y l)) =
 residue (reduce (atZero y)) (reduce (gap q x y)) l := by
 induction l with
 | nil => rfl
 | cons a l ih =>
   rw [total,pointPlus,ra,ih (fun t ht => e t (by simp [ht])),residue,point,project,
       ←e a (by simp),termValue p a]
   rfl

theorem lowEqual (p : Agree q x y) {s t} (e : (onlyLow k s).Perm (onlyLow k t)) :
 Agree (k*q) (fill x y s) (fill x y t) := by
 unfold Agree
 rw [splitExpansion x y s k,splitExpansion x y t k,rearrange e]
 intro f g h
 have l := startsTotal p (above k s) f g h
 have r := startsTotal p (above k t) f g h
 unfold diff add; omega

theorem dropHigher (p : Agree q x y) (hq : 0<q) (s : Shape) :
 point (k*q) (total x y (rest k s)) = point (k*q) (total x y (exactTerms k s)) := by
 let l := (rest k s).filter fun a => !(decide (degree a=k))
 have a : ∀ t ∈ l, k+1≤degree t := by
   intro t ht
   have u := List.mem_filter.mp ht
   have b := above k s t u.1
   have c : degree t≠k := by simpa using u.2
   omega
 have z (f : Obs) : layer (total x y l) (k*q) f=0 := by
   have h := startsTotal p a (low (k*q) f) (fun _ => 0) (by
     intro t ht; rw [Nat.succ_mul] at ht; exact if_neg (by omega))
   have aux (r : List Shape) : total x y r (fun _ => 0)=0 := by
     induction r with
     | nil => rfl
     | cons t r ih => rw [total,add,(finiteTerm _ _ _).zero,ih,Int.add_zero]
   exact h.trans (aux _)
 have eq : (exactTerms k s ++ l).Perm (rest k s) :=
   List.filter_append_perm (fun a => decide (degree a=k)) _
 rw [←rearrange eq,totalAppend,pointPlus]
 simp only [point,test,coeff,mom,z]; omega

theorem value (p : Agree q x y) (hq : 0<q) {s t} (e : (onlyLow k s).Perm (onlyLow k t)) :
 test (gap (k*q) (fill x y s) (fill x y t)) =
 point (k*q) (total x y (exactTerms k s)) - point (k*q) (total x y (exactTerms k t)) := by
 change point _ (diff _ _) = _
 rw [pointMinus,splitExpansion x y s k,splitExpansion x y t k,rearrange e,
    pointPlus,pointPlus,dropHigher p hq,dropHigher p hq]
 omega

theorem different (p : Agree q x y) (hq : 0<q) {s t} (e : (onlyLow k s).Perm (onlyLow k t))
 (h : residue (reduce (atZero y)) (reduce (gap q x y)) (exactTerms k s) ≠
      residue (reduce (atZero y)) (reduce (gap q x y)) (exactTerms k t)) :
 test (gap (k*q) (fill x y s) (fill x y t)) ≠ 0 := by
 rw [value p hq e]
 intro eq
 apply h
 rw [←residueCorrect p (degEq k s),←residueCorrect p (degEq k t),Int.sub_eq_zero.mp eq]

end Deletion.Messages
