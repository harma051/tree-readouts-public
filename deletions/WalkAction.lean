import VertexSum
namespace Deletion.Play
open Tree

def basis : (x : Tree) → Pos x → Val x
 | nil,p => nomatch p
 | node a b,none => (1,flat 0 a,flat 0 b)
 | node a b,some (.inl p) => (0,basis a p,flat 0 b)
 | node a b,some (.inr p) => (0,flat 0 a,basis b p)

theorem erase (x) :
 minusV x (flat 1 x) (cut x (mask false x) (flat 1 x))=flat 0 x := by
 induction x <;> simp_all [mask,cut,flat,minusV]

theorem signal (x) (p : Pos x) :
 minusV x (flat 1 x) (cut x (one x p) (flat 1 x))=basis x p := by
 induction x with
 | nil => exact nomatch p
 | node a b l r =>
   rcases p with _|(_|_) <;> simp [one,basis,cut,flat,minusV,erase,l,r]

theorem probe (x) (v) (p : Pos x) : dot x v (basis x p)=value x v p := by
 induction x with
 | nil => exact nomatch p
 | node a b l r =>
   rcases p with _|(_|_) <;> simp [basis,dot,value,zeroDot,l,r]

theorem adjoint (x) (v w : Val x) (s t : Int) :
 dot x (tick x v s) w + t*root x v = dot x v (tick x w t) + s*root x w := by
 induction x generalizing s t with
 | nil => simp [dot,root]
 | node a b l r =>
   have h := l v.2.1 w.2.1 v.1 w.1
   have k := r v.2.2 w.2.2 v.1 w.1
   simp only [dot,tick,root,Int.mul_add,Int.add_mul,Int.mul_comm] at *
   omega

def act (x) (v : Val x) : Nat → Val x
 | 0 => v
 | n+1 => tick x (act x v n) 0

theorem commutes (x v n) : act x (tick x v 0) n=tick x (act x v n) 0 := by
 induction n with
 | zero => rfl
 | succ n ih => rw [act,act,ih]

theorem adjointPower (x) (v w : Val x) (n : Nat) :
 dot x (act x v n) w=dot x v (act x w n) := by
 induction n generalizing w with
 | zero => rfl
 | succ n ih =>
   have e := adjoint x (act x v n) w 0 0
   simp only [Int.zero_mul,Int.add_zero] at e
   rw [act,e,ih,commutes,act]

theorem walkEntry (x p q n) : walk x p q n = value x (act x (basis x p) n) q := by
 have e (m) :
     runExpr x (fun i : Bool => one x (if i then q else p)) (steps m)=act x (basis x p) m := by
   induction m with
   | zero => exact signal _ _
   | succ m ih => rw [steps,runExpr,ih,act]
 unfold walk
 dsimp only
 rw [e]
 change dot x _ (minusV x (flat 1 x) (cut x (one x q) (flat 1 x)))=_
 rw [signal,probe]

theorem action (x) (v : Val x) (n) (p) :
 value x (act x v n) p=total x (fun q => walk x p q n * value x v q) := by
 rw [←probe,dotComm,←adjointPower,totals]
 simp only [walkEntry]

theorem nodeRoot (x y) (v : Val (node x y)) : root (node x y) v=v.1 := rfl

theorem plainRoot (x i) : root x (tick x (flat 0 x) i) = root x (flat i x) := by
 have h (t) : root t (flat 0 t)=0 := by cases t <;> rfl
 cases x with
 | nil => rfl
 | node a b => simp only [flat,tick,nodeRoot,h,Int.add_zero]

theorem backtrack (x) (p : Pos x) (s : Int) :
 value x (tick x (tick x (basis x p) 0) (s*root x (basis x p))) p =
 value x (tick x (flat 1 x) s) p := by
 have h (t) : root t (flat 0 t)=0 := by cases t <;> rfl
 induction x generalizing s with
 | nil => exact nomatch p
 | node a b l r =>
   rcases p with _|(p|p)
   · simp only [basis,tick,value,nodeRoot,flat,plainRoot,Int.mul_one]
   · simpa only [basis,tick,value,nodeRoot,flat,h,Int.zero_add,Int.add_zero,Int.one_mul] using l p 1
   · simpa only [basis,tick,value,nodeRoot,flat,h,Int.zero_add,Int.add_zero,Int.one_mul] using r p 1

theorem degree (x p) : walk x p p 2=value x (tick x (flat 1 x) 0) p := by
 rw [walkEntry]
 have h := backtrack x p 0
 rw [Int.zero_mul] at h
 exact h

end Deletion.Play
