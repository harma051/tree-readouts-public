import Deck
namespace Deletion
variable {X Y : Func} {a b : Nat}

/-- Two signed decks agree below a when their difference starts at a. -/
def Starts (X : Func) (a : Nat) := ∀ f g : Obs, (∀ x, a ≤ x.size → f x = g x) → X f = X g
def low (a : Nat) (f : Obs) : Obs := fun x => if x.size ≤ a then f x else 0
def layer (X : Func) (a : Nat) : Func := fun f => X (low a f)

theorem base (X) : Starts X 0 := fun _ _ h => congrArg X (funext fun x => h x (Nat.zero_le _))
theorem Starts.minus (p : Starts X a) (q : Starts Y a) : Starts (diff X Y) a := by
 intro f g h
 rw [diff,diff,p f g h,q f g h]

theorem Starts.prod (p : Starts X a) (q : Starts Y b) : Starts (join X Y) (a+b) := by
 intro f g h
 apply p; intro x hx
 apply q; intro y hy
 unfold both
 rw [h _ (show a+b ≤ x.size+y.size by omega),h _ (show a+b ≤ x.size+y.size+1 by omega)]

theorem leading (g : Finite Y) (p : Starts X a) (q : Starts Y b) (f : Obs) :
 layer (join X Y) (a+b) f =
 layer X a (fun x => layer Y b (fun y => f (keep x y))) := by
 apply p
 intro x hx
 simp only [low]
 split
 · apply q
   intro y hy
   simp only [both,low,keep,erase]
   split <;> split <;> first | omega | simp_all
 · have t := g.zero
   rw [←t]
   apply q; intro y hy
   simp only [both,low,keep,erase,ite_eq_right_iff]
   split <;> split <;> omega

theorem Finite.layered (p : Finite X) (n : Nat) : Finite (layer X n) := by
 induction p with
 | single x =>
   by_cases h : x.size ≤ n
   · have e : layer (atom x) n = atom x := by funext f; simp [layer,atom,low,h]
     rw [e]; exact .single _
   · have e : layer (atom x) n = diff (atom x) (atom x) := by funext f; simp [layer,atom,low,h,diff]
     rw [e]; exact .minus (.single _) (.single _)
 | plus _ _ ih ig => exact .plus ih ig
 | minus _ _ ih ig => exact .minus ih ig

abbrev Triple := Int × Int × Int
def mom (X : Func) : Triple :=
 (X (fun x => x.d 2 * x.d 2),X (fun x => x.d 2 * x.e 2),X (fun x => x.e 2 * x.e 2))
def bil (x y : Triple) : Triple :=
 let (a,b,c) := x
 let (d,e,f) := y
 (4*(a*d) - 4*(b*d+a*e) + c*d + a*f + 2*(b*e),2*(a*d)-b*d-a*e,a*d)
def minus (x y : Triple) : Triple := (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2)

theorem quad (x y u w : Int) :
 let d := 2*x*u-y*u-x*w
 let e := x*u
 (d*d,d*e,e*e) = bil (x*x,x*y,y*y) (u*u,u*w,w*w) := by
 simp only [bil,Prod.mk.injEq, show (4:Int) = 2+2 by rfl,show (2:Int) = 1+1 by rfl,Int.one_mul,Int.mul_one,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
 repeat' first | constructor | omega

def plus (x y : Triple) : Triple := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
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

def onlyKeep (X Y : Func) : Func := fun f => X (fun x => Y (fun y => f (keep x y)))
theorem mulMoment (p : Finite X) (q : Finite Y) :
 mom (onlyKeep X Y) = bil (mom X) (mom Y) := by
 induction p with
 | single x =>
   induction q with
   | single y => exact quad (x.d 2) (x.e 2) (y.d 2) (y.e 2)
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
end Deletion
