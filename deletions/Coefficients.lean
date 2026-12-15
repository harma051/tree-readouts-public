import Determinant
namespace Deletion
namespace Coeff

abbrev P := List Int
def eval (z : Int) : P → Int
 | [] => 0
 | a::as => a + z * eval z as
def sum : P → P → P
 | [],b => b
 | a,[] => a
 | a::as,b::bs => (a+b)::sum as bs
def neg (p : P) := p.map (-·)
def mul : P → P → P
 | [],_ => []
 | a::as,b => sum (b.map (a*·)) (0::mul as b)

theorem valSum (z a b) : eval z (sum a b)=eval z a + eval z b := by
 induction a generalizing b with
 | nil => simp [eval,sum]
 | cons a l ih =>
   cases b with
   | nil => simp [eval,sum]
   | cons b s => simp only [eval,sum,ih,Int.mul_add]; omega
theorem valNeg (z p) : eval z (neg p) = -eval z p := by
 induction p with
 | nil => rfl
 | cons a l ih =>
   unfold neg at *
   simp only [List.map_cons,eval,ih,Int.mul_neg]; omega
theorem scale (z a b) : eval z (b.map (a*·)) = a*eval z b := by
 induction b with
 | nil => simp [eval]
 | cons b s ih =>
   simp only [List.map_cons,eval,ih,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
theorem valMul (z a b) : eval z (mul a b) = eval z a * eval z b := by
 induction a with
 | nil => simp [eval,mul]
 | cons x l ih => simp only [mul,valSum,eval,scale,ih,Int.zero_add,Int.add_mul,Int.mul_assoc]

def next (gone : Bool) (l r : P × P) : P × P :=
 let p := mul l.1 r.1
 if gone then (p,[])
 else (sum (0::p) (neg (sum (mul l.2 r.1) (mul l.1 r.2))),p)
def compute : (t : Tree) → Mask t → P × P
 | .nil,_ => ([1],[])
 | .node a b,m => next m.1 (compute a m.2.1) (compute b m.2.2)

theorem coeffCorrect (t) (m : Mask t) (z : Int) :
 eval z (compute t m).1 = (card t m).d z ∧ eval z (compute t m).2 = (card t m).e z := by
 induction t with
 | nil => simp [compute,card,blank,eval]
 | node a b ih ig =>
   rw [card,compute]
   cases h : m.1 <;> simp only [next,Bool.false_eq_true,if_false,if_true,keep,erase,
     valSum,valNeg,valMul,eval,(ih m.2.1).1,(ih m.2.1).2,(ig m.2.2).1,(ig m.2.2).2,Int.mul_assoc]
   all_goals repeat' first | constructor | omega

theorem polynomial (t) (m : Mask t) :
 characteristic t m = fun z => eval z (compute t m).1 := by
 rw [correct]; funext z; exact (coeffCorrect t m z).1.symm
end Coeff
end Deletion
