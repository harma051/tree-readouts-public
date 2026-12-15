import Excursion
namespace Distance.Piece
open Series Tree Classical
variable {P Q : Piece}

def leftGap (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (m : (P.mix Q 2).Sound) (k) :=
 (tree l r).walks (.inl none) (.inl none) k-(tree m m).walks (.inl none) (.inl none) k

def rightGap (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (m : (P.mix Q 2).Sound) (k) :=
 (tree l r).walks (.inr none) (.inr none) k-(tree m m).walks (.inl none) (.inl none) k

theorem otherColumn (p : P.Sound) (q : Q.Sound) {t d a b}
 (l : P.Response t d a) (r : Q.Response t d b) :
 ∃ f, (tree p q).Forced (.inr none) t (det2 t d (d-t*t*a) (d-t*t*b)) f ∧
   f (.inr none)=(d-t*t*a)*d := by
 let u := d-t*t*a
 let v := d-t*t*b
 obtain ⟨f,_,s,h⟩ := injected (P:=P) (Q:=Q) (l.raise.scale (t*d)) (r.raise.scale u)
 refine ⟨f,?_,s⟩
 apply forceBoth
 intro x
 have zero : t*d*u-t*(u*d)=0 := by rw [Int.mul_assoc,Int.mul_comm d u,Int.sub_self]
 specialize h x
 change f x=((if x=.inl none then t*d*u-t*(u*d) else 0)+(if x=.inr none then
   u*v-t*(t*d*d) else 0))+_ at h
 simpa only [zero,ite_self,Int.zero_add,det2] using h

theorem centerAlgebra (t d u v s h : Int) (a : s-u=h) (b : v-s=h) :
 det2 t d s s*(v*d)-det2 t d u v*(s*d) +
 (det2 t d s s*(u*d)-det2 t d u v*(s*d)) =
 d*(s*(h*h+h*h)) := by
 rw [show u=s-h by omega,show v=s+h by omega]
 unfold det2
 simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
 omega

theorem Lead.central {i c} (e : P.Lead Q i c)
 (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (m : (P.mix Q 2).Sound) :
 First (fun k => leftGap l r m k+rightGap l r m k) (i+2+(i+2)) (c*c+c*c) := by
 apply coefficient
 intro t _
 obtain ⟨d,a,b,h,g,p,q⟩ := e t
 let u := d-t*t*(a+a)
 let v := d-t*t*(b+b)
 let s := d-t*t*(a+b)
 let k := det2 t d u v
 let z := det2 t d s s
 obtain ⟨f,F,x⟩ := column l r (p.sum p) (q.sum q)
 obtain ⟨w,W,y⟩ := column m m (p.sum q) (p.sum q)
 obtain ⟨o,O,j⟩ := otherColumn l r (p.sum p) (q.sum q)
 have G := W.scale k
 rw [Int.mul_comm k] at G
 let T := tree l r
 let U := tree m m
 let A (n) := T.evolve (fun i => z*f i) n (.inl none)
 let B (n) := T.evolve (fun i => z*o i) n (.inr none)
 let C (n) := U.evolve (fun i => k*w i) n (.inl none)
 have one : sourceOne t (z*k) := (normalized h _ _).prod (normalized h _ _)
 refine ⟨z*k,one,fun n => A n-C n+(B n-C n),?_,?_⟩
 · change term t _ _ (z*f (.inl none)-k*w (.inl none)+(z*o (.inr none)-k*w (.inl none)))
   rw [x,y,j]
   change term t _ _ (z*(v*d)-k*(s*d)+(z*(u*d)-k*(s*d)))
   unfold z k
   rw [centerAlgebra _ _ _ _ _ (t*t*(a-b)) (by unfold u s; rw [Int.mul_sub]; simp only [Int.mul_add]; omega)
     (by unfold v s; rw [Int.mul_sub]; simp only [Int.mul_add]; omega)]
   exact ((g.shift.prod g.shift).twice.scale (h.cut _)).scale h
 · intro n
   unfold A B C T U leftGap rightGap
   dsimp only
   rw [Tree.dynamics _ (F.scale z) n,Tree.dynamics _ G n,Tree.dynamics _ (O.scale z) n]
   simp only [Int.mul_sub,Int.mul_add,k,z,u,v,s]
   omega

#print axioms Lead.central
end Distance.Piece
