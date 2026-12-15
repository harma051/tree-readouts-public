import Hierarchy
namespace Deletion.Three
open Tree
variable {X Y : Func} {a b : Nat}

/- The second moment at 3. The layer and deck theorems are independent
   of the evaluation point. -/
def mom (X : Func) : Triple :=
 (X (fun x => x.d 3 * x.d 3),X (fun x => x.d 3 * x.e 3),X (fun x => x.e 3 * x.e 3))
def bil (x y : Triple) : Triple :=
 let (a,b,c) := x
 let (d,e,f) := y
 (9*(a*d) - 6*(b*d+a*e) + c*d + a*f + 2*(b*e),3*(a*d)-b*d-a*e,a*d)
theorem quad (x y u w : Int) :
 let d := 3*x*u-y*u-x*w
 let e := x*u
 (d*d,d*e,e*e) = bil (x*x,x*y,y*y) (u*u,u*w,w*w) := by
 simp only [bil,Prod.mk.injEq, show (9:Int) = 3*3 by rfl,show (6:Int) = 3+3 by rfl,show (3:Int) = 2+1 by rfl,show (2:Int) = 1+1 by rfl,Int.one_mul,Int.mul_one,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
 repeat' first | constructor | omega

theorem bilAdd (x y z) : bil (plus x y) z = plus (bil x z) (bil y z) := by
 rcases x with ⟨a,b,c⟩; rcases y with ⟨d,e,f⟩; rcases z with ⟨i,j,k⟩
 simp only [bil,plus,Int.add_mul,Int.mul_add,Prod.mk.injEq]
 repeat' first | constructor | omega
theorem bilSub (x y z) : bil (minus x y) z = minus (bil x z) (bil y z) := by
 rcases x with ⟨a,b,c⟩; rcases y with ⟨d,e,f⟩; rcases z with ⟨i,j,k⟩
 simp only [bil,minus,Int.sub_mul,Int.mul_sub,Int.mul_add,Prod.mk.injEq]
 repeat' first | constructor | omega
theorem bilComm (x y) : bil x y = bil y x := by
 simp only [bil,Int.mul_comm,Prod.mk.injEq]
 repeat' first | constructor | omega

theorem mulMoment (p : Finite X) (q : Finite Y) :
 mom (onlyKeep X Y) = bil (mom X) (mom Y) := by
 induction p with
 | single x =>
   induction q with
   | single y => exact quad (x.d 3) (x.e 3) (y.d 3) (y.e 3)
   | @plus A B _ _ ih ig =>
     change plus (mom (onlyKeep (atom x) A)) (mom (onlyKeep (atom x) B)) =
        bil _ (plus (mom A) (mom B))
     rw [ih,ig,bilComm _ (plus _ _),bilAdd,bilComm (mom A),bilComm (mom B)]
   | @minus A B _ _ ih ig =>
     change minus (mom (onlyKeep (atom x) A)) (mom (onlyKeep (atom x) B)) =
        bil _ (minus (mom A) (mom B))
     rw [ih,ig,bilComm _ (minus _ _),bilSub,bilComm (mom A),bilComm (mom B)]
 | @plus A B _ _ ih ig =>
   change plus (mom (onlyKeep A Y)) (mom (onlyKeep B Y)) = bil (plus (mom A) (mom B)) _
   rw [ih,ig,bilAdd]
 | @minus A B _ _ ih ig =>
   change minus (mom (onlyKeep A Y)) (mom (onlyKeep B Y)) = bil (minus (mom A) (mom B)) _
   rw [ih,ig,bilSub]

def coeff (X : Func) (n : Nat) := mom (layer X n)
theorem coeffJoin (x : Finite X) (y : Finite Y) (p : Starts X a) (q : Starts Y b) :
 coeff (join X Y) (a+b) = bil (coeff X a) (coeff Y b) := by
 have h : layer (join X Y) (a+b) = onlyKeep (layer X a) (layer Y b) := funext (leading y p q)
 unfold coeff; rw [h]; exact mulMoment (x.layered _) (y.layered _)
theorem coeffDiff (X Y : Func) (a) :
 coeff (diff X Y) a = minus (coeff X a) (coeff Y a) := rfl

def atZero (t) := coeff (deck t) 0
def gap (q x y) := coeff (diff (deck x) (deck y)) q
theorem zeroNode (t u) : atZero (node t u) = bil (atZero t) (atZero u) :=
 coeffJoin (finite t) (finite u) (base _) (base _)
theorem zeroFull (t) : atZero t = mom (atom (full t)) := by
 unfold atZero coeff
 rw [show layer (deck t) 0 = atom (full t) from funext (emptySet t)]

open Hierarchy
variable {q a b : Nat} {x y u w : Tree}
theorem switchGap (p : Agree a x y) (r : Agree b u w) :
 Agree (a+b) (fork x u y w) (fork x w y u) ∧
 gap (a+b) (fork x u y w) (fork x w y u) =
 minus (bil (bil (gap a x y) (gap b u w)) (bil (atZero y) (atZero w)))
       (bil (bil (gap a x y) (atZero w)) (bil (atZero y) (gap b u w))) := by
 have da := Finite.minus (finite x) (finite y)
 have db := Finite.minus (finite u) (finite w)
 have e := base (deck y)
 have f := base (deck w)
 have z := switch (finite x) (finite y) (finite u) (finite w)
 have l := (p.prod r).prod (e.prod f)
 have g := (p.prod f).prod (e.prod r)
 have j := coeffJoin (da.joined db) ((finite y).joined (finite w)) (p.prod r) (e.prod f)
 have k := coeffJoin (da.joined (finite w)) ((finite y).joined db) (p.prod f) (e.prod r)
 rw [coeffJoin da db p r,coeffJoin (finite y) (finite w) e f] at j
 rw [coeffJoin da (finite w) p f,coeffJoin (finite y) db e r] at k
 simp only [Nat.add_zero,Nat.zero_add] at g j k
 unfold Agree gap fork
 simp only [nodeDeck,z,coeffDiff] at *
 exact ⟨l.minus g,by rw [j,k]; rfl⟩

theorem separate (p : Agree q x y) (h : (gap q x y).1 ≠ 0) : FirstAt q x y := by
 have g : Finite (diff (deck x) (deck y)) := .minus (finite _) (finite _)
 constructor
 · intro j hj
   apply (sameDeck _ _ _).mpr
   funext f
   have e := p (fun r => if r.size=j then f r.d else 0) (fun _ => 0)
      (fun r hr => if_neg (by omega))
   rw [g.zero] at e
   exact Int.sub_eq_zero.mp e
 · intro eq
   have e := p (low q (fun r => r.d 3*r.d 3))
       (fun r => if r.size=q then r.d 3*r.d 3 else 0)
       (by intro r hr; simp only [low]; split <;> split <;> first | rfl | omega)
   have k := congrFun ((sameDeck _ _ _).mp eq) (fun f => f 3*f 3)
   exact h (e.trans (Int.sub_eq_zero.mpr k))

end Deletion.Three
