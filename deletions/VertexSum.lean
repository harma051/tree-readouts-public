import Profiles
namespace Deletion.Play
open Tree

def value : (x : Tree) → Val x → Pos x → Int
 | nil,_,p => nomatch p
 | node _ _,v,none => v.1
 | node a _,v,some (.inl p) => value a v.2.1 p
 | node _ b,v,some (.inr p) => value b v.2.2 p

def total : (x : Tree) → (Pos x → Int) → Int
 | nil,_ => 0
 | node a b,f => f none + total a (fun i => f (some (.inl i))) +
   total b (fun i => f (some (.inr i)))

theorem totals (x) (v w : Val x) :
 dot x v w=total x (fun p => value x v p * value x w p) := by
 induction x with
 | nil => rfl
 | node a b l r => simp only [dot,total,value,l,r]

theorem flatValue (x i) (p : Pos x) : value x (flat i x) p=i := by
 induction x with
 | nil => exact nomatch p
 | node a b l r => rcases p with _|(_|_) <;> simp only [flat,value,l,r]

theorem totalZero (x) : total x (fun _ => 0)=0 := by
 induction x <;> simp_all [total]

theorem totalAdd (x) (f g) :
 total x (fun p => f p+g p)=total x f+total x g := by
 induction x with
 | nil => rfl
 | node a b l r => simp only [total,l,r]; omega

theorem exchange (x y) (f : Pos x → Pos y → Int) :
 total x (fun i => total y (f i)) = total y (fun j => total x (fun i => f i j)) := by
 induction x with
 | nil => exact (totalZero y).symm
 | node a b l r =>
   rw [total]
   have u := l (fun i => f (some (.inl i)))
   have v := r (fun i => f (some (.inr i)))
   simp only [total,totalAdd]
   rw [u,v]

open Classical in
theorem single (x) (p : Pos x) (f : Pos x → Int) :
 total x (fun i => if i=p then f i else 0)=f p := by
 classical
 induction x with
 | nil => exact nomatch p
 | node a b l r =>
   rcases p with _|(p|p) <;> simp [total,Pos,totalZero]
   · exact l p (fun i => f (some (.inl i)))
   · exact r p (fun i => f (some (.inr i)))

theorem reindex {x y} (f : Pos x → Pos y) (g : Pos y → Pos x)
 (a : ∀ p, g (f p)=p) (b : ∀ q, f (g q)=q)
 (u : Pos x → Int) (v : Pos y → Int) (e : ∀ p, u p = v (f p)) :
 total x u=total y v := by
 classical
 let M (i : Pos x) (j : Pos y) := if j=f i then v j else 0
 have h (i) : total y (M i)=u i := (single _ _ _).trans (e i).symm
 have k (j) : total x (fun i => M i j)=v j := by
   have z (i) : M i j = if i=g j then u i else 0 := by
     unfold M
     by_cases l : j=f i
     · rw [l,a,e]; simp
     · have t : i≠g j := fun w => l (by rw [w,b])
       rw [if_neg l,if_neg t]
   simp only [z,single,e,b]
 have t := exchange x y M
 simp only [h,k] at t
 exact t

end Deletion.Play
