import ParityWalk
namespace Distance
namespace Tree
variable {V : Type} {T : Tree V}

theorem Forced.scale {z t k f} (p : T.Forced z t k f) (b : Int) :
 T.Forced z t (b*k) (fun x => b*f x) := by
 intro i
 have e : T.evolve (fun x => b*f x) 1 i=b*T.evolve f 1 i := by
   rw [evolve,evolve]
   apply factor
   intro x
   exact Int.mul_left_comm _ _ _
 dsimp only
 rw [e,p i,Int.mul_add,Int.mul_assoc,Int.mul_left_comm b t]

end Tree
namespace Piece
open Tree Classical
variable {P Q : Piece}

def det2 (t d u v : Int) := u*v-t*(t*d*d)

theorem normalized {t d : Int} (h : sourceOne t d) (a b) :
 sourceOne t (det2 t d (d-t*t*a) (d-t*t*b)) := by
 unfold det2
 rw [Int.mul_assoc t d d,←Int.mul_assoc t t]
 exact ((h.cut _).prod (h.cut _)).cut _

theorem column (p : P.Sound) (q : Q.Sound) {t d a b}
 (l : P.Response t d a) (r : Q.Response t d b) :
 ∃ f, (tree p q).Forced (.inl none) t (det2 t d (d-t*t*a) (d-t*t*b)) f ∧
   f (.inl none)=(d-t*t*b)*d := by
 let u := d-t*t*a
 let v := d-t*t*b
 obtain ⟨f,s,_,h⟩ := injected (P:=P) (Q:=Q) (l.raise.scale v) (r.raise.scale (t*d))
 refine ⟨f,?_,s⟩
 apply forceBoth
 intro x
 have zero : t*d*v-t*(v*d)=0 := by rw [Int.mul_assoc,Int.mul_comm d v,Int.sub_self]
 specialize h x
 change f x=((if x=.inl none then v*u-t*(t*d*d) else 0)+(if x=.inr none then
   t*d*v-t*(v*d) else 0))+_ at h
 simpa only [zero,ite_self,Int.add_zero,Int.mul_comm v u,det2] using h

theorem cancel (t d u v s h : Int) (a : s-u=h) (b : v-s=h) :
 det2 t d s s*(v*d)-det2 t d u v*(s*d) =
 d*(det2 t d s v*h) := by
 rw [show u=s-h by omega]
 have p : v=s+h := by omega
 rw [p]
 unfold det2
 simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
 omega

theorem Lead.compare {i c} (e : P.Lead Q i c)
 (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (m : (P.mix Q 2).Sound) :
 First (fun k => (tree l r).walks (.inl none) (.inl none) k -
    (tree m m).walks (.inl none) (.inl none) k) (i+2) c := by
 apply probe
 intro t _
 obtain ⟨d,a,b,h,g,p,q⟩ := e t
 let u := d-t*t*(a+a)
 let v := d-t*t*(b+b)
 let s := d-t*t*(a+b)
 obtain ⟨f,F,x⟩ := column l r (p.sum p) (q.sum q)
 obtain ⟨w,W,y⟩ := column m m (p.sum q) (p.sum q)
 have G := W.scale (det2 t d u v)
 rw [Int.mul_comm (det2 t d u v)] at G
 refine ⟨_,(normalized h _ _).prod (normalized h _ _),_,_,F.scale (det2 t d s s),G,?_⟩
 dsimp only
 rw [x,y]
 change term t (i+2) c (det2 t d s s*(v*d)-det2 t d u v*(s*d))
 rw [cancel _ _ _ _ _ (t*t*(a-b)) (by unfold u s; rw [Int.mul_sub]; simp only [Int.mul_add]; omega)
   (by unfold v s; rw [Int.mul_sub]; simp only [Int.mul_add]; omega)]
 exact (g.shift.scale (normalized h _ _)).scale h

#print axioms Lead.compare
end Piece
end Distance
