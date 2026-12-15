import Cauchy
namespace Distance.Piece
open Series Tree
variable (P : Piece)

def pulse (x : P.V) : Seq
 | 0 => P.source x 1
 | n+1 => P.input x (fun y => pulse y n)

def output (n : Nat) := P.roots (fun x => P.pulse x n)
def weighted (n : Nat) := ((n:Int)+1)*P.output n

theorem selfAdjoint (p : P.Sound) (f g : P.V → Int) :
 total P.nodes (fun i => P.input i f*g i)=total P.nodes (fun i => f i*P.input i g) := by
 let F (i j : P.V) := (if P.d i j=1 then f j else 0)*g i
 refine Eq.trans (b:=total P.nodes (fun i => total P.nodes (F i))) ?_ ?_
 · apply congrArg (total _)
   funext i
   rw [Int.mul_comm]
   symm
   exact factor _ _ _ _ (fun j => Int.mul_comm _ _)
 rw [reorder]
 apply congrArg (total _)
 funext j
 apply factor
 intro i
 unfold F
 rw [p.sym i j]
 split <;> simp

theorem atZero (g : P.V → Int) :
 total P.nodes (fun i => P.pulse i 0*g i)=P.roots g := by
 apply congrArg (total _)
 funext i
 rw [pulse,source]
 split <;> simp

theorem dot (p : P.Sound) (m n) :
 total P.nodes (fun x => P.pulse x m*P.pulse x n)=P.output (m+n) := by
 induction m generalizing n with
 | zero => rw [Nat.zero_add]; exact P.atZero _
 | succ m ih =>
   simp only [pulse]
   rw [P.selfAdjoint p,Nat.succ_add]
   exact ih (n+1)

theorem normAux (p : P.Sound) (m n) :
 total P.nodes (fun x => conv (fun i => P.pulse x (m+i)) (P.pulse x) n)=
 ((n:Int)+1)*P.output (m+n) := by
 induction n generalizing m with
 | zero =>
   simp only [conv,Nat.add_zero,Int.natCast_zero,Int.zero_add,Int.one_mul]
   exact P.dot p m 0
 | succ n ih =>
   simp only [conv,Nat.add_zero,totalAdd]
   rw [P.dot p]
   have e : (fun x => tail (fun i => P.pulse x (m+i)))=
       (fun x i => P.pulse x (m+1+i)) := by
     funext x i; simp only [tail]; rw [show m+(i+1)=m+1+i by omega]
   have a := ih (m+1)
   rw [show m+1+n=m+(n+1) by omega] at a
   have b (x) : tail (fun i => P.pulse x (m+i))=(fun i => P.pulse x (m+1+i)) := congrFun e x
   simp only [b,a,Int.natCast_succ,Int.add_mul,Int.one_mul]; omega

theorem norm (p : P.Sound) (n) :
 total P.nodes (fun x => conv (P.pulse x) (P.pulse x) n)=P.weighted n := by
 simpa only [weighted,Nat.zero_add] using P.normAux p 0 n

theorem residual (p : P.Sound) {t d a} (l : P.Response t d a) :
 ∃ w : Seq, w 0=a ∧ ∀ n, w n=d*P.output n+t*w (n+1) := by
 obtain ⟨v,e,h⟩ := l
 refine ⟨fun n => total P.nodes (fun i => P.pulse i n*v i),(P.atZero _).trans e,?_⟩
 intro n
 dsimp only
 simp only [pulse]
 rw [P.selfAdjoint p]
 unfold output
 rw [←P.atZero]
 apply extractLinear
 intro i
 conv => lhs; rw [h i]
 rw [pulse]
 simp only [source,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
 split <;> simp [Int.mul_comm]

variable {P} {Q : Piece}

theorem Lead.output {i c} (e : P.Lead Q i c) (p : P.Sound) (q : Q.Sound) :
 First (fun n => P.output n-Q.output n) i c := by
 apply coefficient
 intro t _
 obtain ⟨d,a,b,h,g,l,r⟩ := e t
 obtain ⟨v,x,s⟩ := P.residual p l
 obtain ⟨w,y,u⟩ := Q.residual q r
 refine ⟨d,h,fun n => v n-w n,by dsimp only; rw [x,y]; exact g,?_⟩
 intro n
 dsimp only
 rw [s n,u n,Int.mul_sub,Int.mul_sub]; omega

theorem Lead.weighted {i c} (e : P.Lead Q i c) (p : P.Sound) (q : Q.Sound) :
 First (fun n => P.weighted n-Q.weighted n) i (((i:Int)+1)*c) := by
 have k := e.output p q
 constructor
 · intro n h
   simp only [Piece.weighted,←Int.mul_sub,k.1 n h,Int.mul_zero]
 · simp only [Piece.weighted,←Int.mul_sub,k.2]

#print axioms Lead.weighted
end Distance.Piece
