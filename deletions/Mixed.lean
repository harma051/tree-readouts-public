import Messages
namespace Deletion.Mixed
open Expansion Messages Signal Hierarchy Threshold

def sumV (x y : V) : V :=
 ((x.1+y.1)%5,(x.2.1+y.2.1)%5,(x.2.2+y.2.2)%5)

theorem reducePlus (x y : Triple) : reduce (plus x y) = sumV (reduce x) (reduce y) := by
 simp only [reduce,plus,sumV,ra]

def vector (w z : V) : List Shape → V
 | [] => (0,0,0)
 | a::l => sumV (eval w z a) (vector w z l)

variable {x y : Tree} {q n : Nat} {i : Int}
theorem vectorCorrect (p : Agree q x y) {l} (e : ∀ a∈l, degree a=n) :
 reduce (coeff (total x y l) (n*q)) =
 vector (reduce (atZero y)) (reduce (gap q x y)) l := by
 induction l with
 | nil => rfl
 | cons a l ih =>
   have v := termValue p a
   rw [e a (by simp)] at v
   rw [total,vector]
   change reduce (plus (coeff (term x y a) (n*q)) (coeff (total x y l) (n*q))) = _
   rw [reducePlus,v,ih (fun t ht => e t (by simp [ht]))]
   rfl

theorem truncate (p : Agree q x y) (hq : 0<q) (s : Shape) :
 coeff (total x y (rest n s)) (n*q) = coeff (total x y (exactTerms n s)) (n*q) := by
 let l := (rest n s).filter fun a => !(decide (degree a=n))
 have a : ∀ t ∈ l, n+1≤degree t := by
   intro t ht
   have u := List.mem_filter.mp ht
   have b := above n s t u.1
   have c : degree t≠n := by simpa using u.2
   omega
 have z (f : Obs) : layer (total x y l) (n*q) f=0 := by
   have h := startsTotal p a (low (n*q) f) (fun _ => 0) (by
     intro t ht; rw [Nat.succ_mul] at ht; exact if_neg (by omega))
   have aux (r : List Shape) : total x y r (fun _ => 0)=0 := by
     induction r with
     | nil => rfl
     | cons t r ih => rw [total,add,(finiteTerm _ _ _).zero,ih,Int.add_zero]
   exact h.trans (aux _)
 have eq : (exactTerms n s ++ l).Perm (rest n s) :=
   List.filter_append_perm (fun a => decide (degree a=n)) _
 rw [←rearrange eq,totalAppend]
 have c : layer (add (total x y (exactTerms n s)) (total x y l)) (n*q) =
     layer (total x y (exactTerms n s)) (n*q) := by
   funext f
   change _ + layer (total x y l) (n*q) f = _
   rw [z,Int.add_zero]; rfl
 unfold coeff; rw [c]

def atDegree (w z : V) (n : Nat) (a : Shape) := vector w z (exactTerms n a)

theorem atDegreeEq (p : Agree q x y) (hq : 0<q) (a) :
 reduce (coeff (total x y (rest n a)) (n*q)) =
   atDegree (reduce (atZero y)) (reduce (gap q x y)) n a := by
 rw [truncate p hq,vectorCorrect p (degEq _ _)]; rfl

theorem vectorGap (p : Agree q x y) (hq : 0<q) {a b} (e : (onlyLow n a).Perm (onlyLow n b)) :
 reduce (gap (n*q) (fill x y a) (fill x y b)) =
 sub (atDegree (reduce (atZero y)) (reduce (gap q x y)) n a)
     (atDegree (reduce (atZero y)) (reduce (gap q x y)) n b) := by
 have eq : diff (deck (fill x y a)) (deck (fill x y b)) =
   diff (total x y (rest n a)) (total x y (rest n b)) := by
   rw [splitExpansion x y a n,splitExpansion x y b n,rearrange e]
   funext f; simp only [diff,add]; omega
 unfold gap
 rw [eq,coeffDiff,reduceMinus,atDegreeEq p hq,atDegreeEq p hq]
 rfl

def mixed (a b c d : Func) := diff (add a d) (add b c)
def change (x y : Tree) (a b : Bool) := deck (component x y a b)
def interaction (x y : Tree) :=
 mixed (change x y false false) (change x y false true)
       (change x y true false) (change x y true true)

def joint (w z : V) :=
 let f a b := atDegree w z 5 (cell a b)
 sub (sumV (f false false) (f true true)) (sumV (f false true) (f true false))

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem fourCancel :
 (onlyLow 5 (cell false false) ++ onlyLow 5 (cell true true)).Perm
 (onlyLow 5 (cell false true) ++ onlyLow 5 (cell true false)) := by
 apply List.isPerm_iff.mp
 decide +kernel

theorem mixedGap (p : Agree q x y) (hq : 0<q) :
 Starts (interaction x y) (5*q) ∧
 reduce (coeff (interaction x y) (5*q)) = joint (reduce (atZero y)) (reduce (gap q x y)) := by
 let rem (a b : Bool) := total x y (rest 5 (cell a b))
 have e : interaction x y = mixed (rem false false) (rem false true) (rem true false) (rem true true) := by
   have u := rearrange (x:=x) (y:=y) fourCancel
   rw [totalAppend,totalAppend] at u
   unfold interaction mixed change component rem
   simp only [splitExpansion x y _ 5]
   funext f
   have a := congrFun u f
   simp only [diff,add] at a ⊢
   omega
 rw [e]
 constructor
 · have h (a b) : Starts (rem a b) (5*q) := startsTotal p (above _ _)
   intro f g v
   unfold mixed diff add
   rw [h _ _ f g v,h _ _ f g v,h _ _ f g v,h _ _ f g v]
 · have plusEq (u v) : coeff (add u v) (5*q) = plus (coeff u (5*q)) (coeff v (5*q)) := rfl
   unfold mixed rem
   rw [coeffDiff,plusEq,plusEq,reduceMinus,reducePlus,reducePlus]
   simp only [atDegreeEq p hq,joint]
end Deletion.Mixed
