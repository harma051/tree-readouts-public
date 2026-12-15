import Diagonal
namespace Distance
namespace Series
abbrev Seq := Nat → Int
def tail (f : Seq) : Seq := fun n => f (n+1)
def conv (f g : Seq) : Seq
 | 0 => f 0*g 0
 | n+1 => f 0*g (n+1)+conv (tail f) g n

variable (f g h : Seq)

theorem right (n : Nat) : conv f g (n+1)=f (n+1)*g 0+conv f (tail g) n := by
 induction n generalizing f with
 | zero => simp only [conv,tail]; omega
 | succ n ih =>
   rw [conv,ih,conv.eq_2 f]
   simp only [tail]; omega

theorem comm (n) : conv f g n=conv g f n := by
 induction n generalizing f with
 | zero => exact Int.mul_comm _ _
 | succ n ih => rw [conv,right,ih,Int.mul_comm]

theorem diff (n) :
 conv (fun m => f m-g m) h n=conv f h n-conv g h n := by
 induction n generalizing f g with
 | zero => exact Int.sub_mul _ _ _
 | succ n ih =>
   rw [conv,conv.eq_2 f,conv.eq_2 g,Int.sub_mul]
   rw [show tail (fun m => f m-g m)=(fun m => tail f m-tail g m) by rfl,ih]
   omega

theorem lin (a : Int) (n) :
 conv (fun m => a*f m+g m) h n=a*conv f h n+conv g h n := by
 induction n generalizing f g with
 | zero => simp only [conv,Int.add_mul,Int.mul_assoc]
 | succ n ih =>
   rw [conv,conv.eq_2 f,conv.eq_2 g,Int.add_mul,Int.mul_assoc,Int.mul_add]
   rw [show tail (fun m => a*f m+g m)=(fun m => a*tail f m+tail g m) by rfl,ih]
   omega

theorem assoc (n) : conv (conv f g) h n=conv f (conv g h) n := by
 induction n generalizing f with
 | zero => exact Int.mul_assoc _ _ _
 | succ n ih =>
   rw [conv,conv.eq_2 f (conv g h),conv.eq_1 f g,conv.eq_2 g h]
   rw [show tail (conv f g)=(fun m => f 0*tail g m+conv (tail f) g m) by funext m; exact conv.eq_2 ..,
      lin,ih,Int.mul_add,Int.mul_assoc,Int.add_assoc]

theorem totalConv {V : Type} (l : List V) (p : V → Seq) (n) :
 total l (fun v => conv (p v) g n)=conv (fun i => total l (fun v => p v i)) g n := by
 induction n generalizing p with
 | zero =>
   rw [conv,Int.mul_comm]
   exact factor l _ _ _ (fun _ => Int.mul_comm _ _)
 | succ n ih =>
   simp only [conv,totalAdd]
   rw [ih (fun v => tail (p v))]
   apply congrArg (· + _)
   rw [Int.mul_comm _ (g _)]
   exact factor l _ _ _ (fun _ => Int.mul_comm _ _)

open Tree
theorem zeroL {i n} (e : ∀ k<i, f k=0) (u : n<i) : conv f g n=0 := by
 induction n generalizing g with
 | zero => rw [conv,e _ u,Int.zero_mul]
 | succ n ih => rw [right,e _ u,ih _ (by omega),Int.zero_mul,Int.zero_add]

theorem lead {i j c d} (a : First f i c) (b : First g j d) :
 First (conv f g) (i+j) (c*d) := by
 induction i generalizing f with
 | zero =>
   rw [Nat.zero_add]
   refine ⟨fun k e => (comm _ _ _).trans (zeroL _ _ b.1 e),?_⟩
   cases j with
   | zero => rw [conv,a.2,b.2]
   | succ j => rw [conv,a.2,b.2,comm,zeroL _ _ b.1 (by omega),Int.add_zero]
 | succ i ih =>
   have e := a.1 0 (by omega)
   have t := ih (tail f) ⟨fun k h => a.1 _ (Nat.succ_lt_succ h),a.2⟩
   rw [show i+1+j=i+j+1 by omega]
   refine ⟨?_,?_⟩
   · rintro (_|n) u
     · rw [conv,e,Int.zero_mul]
     · rw [conv,e,Int.zero_mul,Int.zero_add,t.1 n (by omega)]
   · rw [conv,e,Int.zero_mul,Int.zero_add,t.2]

end Series
end Distance
