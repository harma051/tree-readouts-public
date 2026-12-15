import VertexTrace
namespace Distance.Tree

theorem term.add {t i c d x y} (a : term t i c x) (b : term t i d y) :
 term t i (c+d) (x+y) := by
 obtain ⟨u,rfl⟩ := a
 obtain ⟨v,rfl⟩ := b
 exact ⟨u+v,by simp only [Int.mul_add]; omega⟩

theorem sourceOne.bump {t z : Int} (h : sourceOne t z) (a w : Int) :
 sourceOne t (z+(t*t*a)*w) := by
 have f := h.cut (-(a*w))
 rw [Int.mul_neg,←Int.mul_assoc (t*t)] at f
 rwa [show z+(t*t*a)*w=z- -((t*t*a)*w) by omega]

variable {V W : Type} {T : Tree V} {U : Tree W}

def ColumnData (T : Tree V) (U : Tree W) (x y : V) (v w : W) (i j : Nat) (a b : Int) :=
 ∀ t : Int, ∃ d, sourceOne t d ∧ ∃ f g h k, T.Forced x t d f ∧ T.Forced y t d g ∧
   U.Forced v t d h ∧ U.Forced w t d k ∧ term t j b (f x-h v) ∧ term t i a (f x-k w) ∧
   term t (i+j) (a*b+a*b) (f x-h v+(g y-k w))

theorem readColumns {x y : V} {v w : W} {i j a b} (p : T.ColumnData U x y v w i j a b) :
 First (fun n => T.walks x x n-U.walks v v n) j b ∧
 First (fun n => T.walks x x n-U.walks w w n) i a ∧
 First (fun n => T.walks x x n-U.walks v v n+(T.walks y y n-U.walks w w n)) (i+j) (a*b+a*b) := by
 refine ⟨?_,?_,?_⟩
 · apply probe
   intro t _
   obtain ⟨d,o,f,_,h,_,F,_,H,_,e,_⟩ := p t
   exact ⟨d,o,f,h,F,H,e⟩
 · apply probe
   intro t _
   obtain ⟨d,o,f,_,_,k,F,_,_,K,_,e,_⟩ := p t
   exact ⟨d,o,f,k,F,K,e⟩
 · apply coefficient
   intro t _
   obtain ⟨d,o,f,g,h,k,F,G,H,K,_,_,e⟩ := p t
   refine ⟨d,o,fun n => T.evolve f n x-U.evolve h n v+(T.evolve g n y-U.evolve k n w),e,?_⟩
   intro n
   dsimp only
   rw [T.dynamics F n,U.dynamics H n,T.dynamics G n,U.dynamics K n]
   simp only [Int.mul_add,Int.mul_sub]; omega

end Distance.Tree

namespace Distance.Piece
open Tree
variable {P Q R S : Piece} {i j : Nat} {a b : Int}

/-- The two exchanges can have unrelated response orders.
    Normalize all four forests to one source. -/
theorem commonSource (e : P.Lead Q i a) (g : R.Lead S j b) (t : Int) :
 ∃ d x y v w, sourceOne t d ∧ term t i a (x-y) ∧ term t j b (v-w) ∧
   P.Response t d x ∧ Q.Response t d y ∧ R.Response t d v ∧ S.Response t d w := by
 obtain ⟨d,x,y,u,h,p,q⟩ := e t
 obtain ⟨z,v,w,o,k,r,s⟩ := g t
 have rp := r.scale d
 have sp := s.scale d
 rw [Int.mul_comm d z] at rp sp
 exact ⟨z*d,z*x,z*y,d*v,d*w,o.prod u,by rw [←Int.mul_sub]; exact h.scale o,
   by rw [←Int.mul_sub]; exact k.scale u,p.scale z,q.scale z,rp,sp⟩

theorem exchangeDet (t d u v s w G H : Int)
 (l : s=u+H) (r : w=u+G) (x : v=w+H) :
 det2 t d s w-det2 t d u v=G*H := by
 subst v w s
 unfold det2
 simp only [Int.mul_add,Int.add_mul,Int.mul_comm]; omega

theorem exchangeAlgebra {t u v s w G H z k d : Int} {m n : Nat}
 (o : sourceOne t d) (p : sourceOne t z)
 (l : sourceOne t u) (r : sourceOne t v)
 (g : term t m a (t*t*G)) (h : term t n b (t*t*H))
 (x : v=w+t*t*H) (y : v=s+t*t*G) (balance : s+w=u+v)
 (diff : z-k=(t*t*G)*(t*t*H)) :
 term t n b (z*(v*d)-k*(w*d)) ∧ term t m a (z*(v*d)-k*(s*d)) ∧
 term t (m+n) (a*b+a*b) (z*(v*d)-k*(w*d)+(z*(u*d)-k*(s*d))) := by
 have id (X Y A B : Int) (v0 : X=Y+t*t*B) (dk : z-k=(t*t*A)*(t*t*B)) :
     z*(X*d)-k*(Y*d)=d*((z+(t*t*A)*Y)*(t*t*B)) := by
   rw [v0,show k=z-(t*t*A)*(t*t*B) by omega]
   simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
     Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]; omega
 refine ⟨?_,?_,?_⟩
 · rw [id v w G H x diff]
   exact (h.scale (p.bump G w)).scale o
 · rw [id v s H G y (diff.trans (Int.mul_comm _ _))]
   exact (g.scale (p.bump H s)).scale o
 · have eq : z*(v*d)-k*(w*d)+(z*(u*d)-k*(s*d))=d*(u*(z-k)+v*(z-k)) := by
     have A := congrArg (fun q => k*(q*d)) balance
     simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at A ⊢
     omega
   rw [eq,diff]
   exact (((g.prod h).scale l).add ((g.prod h).scale r)).scale o

theorem rectColumns (e : P.Lead Q i a) (g : R.Lead S j b)
 (l : (P.mix R 2).Sound) (r : (Q.mix S 2).Sound)
 (m : (P.mix S 2).Sound) (n : (Q.mix R 2).Sound) :
 (tree l r).ColumnData (tree m n) (.inl none) (.inr none) (.inl none) (.inr none)
   (i+2) (j+2) a b := by
 intro t
 obtain ⟨d,x,y,v,w,o,h,k,p,q,u,s⟩ := commonSource e g t
 let A := d-t*t*(x+v)
 let B := d-t*t*(y+w)
 let C := d-t*t*(x+w)
 let D := d-t*t*(y+v)
 let z := det2 t d C D
 let f := det2 t d A B
 obtain ⟨F,a1,a2⟩ := column l r (p.sum u) (q.sum s)
 obtain ⟨G,b1,b2⟩ := otherColumn l r (p.sum u) (q.sum s)
 obtain ⟨H,c1,c2⟩ := column m n (p.sum s) (q.sum u)
 obtain ⟨K,d1,d2⟩ := otherColumn m n (p.sum s) (q.sum u)
 have c3 := c1.scale f
 have d3 := d1.scale f
 rw [Int.mul_comm f] at c3 d3
 have z1 : sourceOne t z := normalized o _ _
 have f1 : sourceOne t f := normalized o _ _
 refine ⟨_,z1.prod f1,_,_,_,_,a1.scale z,b1.scale z,c3,d3,?_⟩
 dsimp only
 rw [a2,b2,c2,d2]
 have X : B=D+t*t*(v-w) := by unfold B D; simp only [Int.mul_add,Int.mul_sub];omega
 have Y : B=C+t*t*(x-y) := by unfold B C; simp only [Int.mul_add,Int.mul_sub];omega
 have I : C=A+t*t*(v-w) := by unfold C A; simp only [Int.mul_add,Int.mul_sub];omega
 have J : D=A+t*t*(x-y) := by unfold D A; simp only [Int.mul_add,Int.mul_sub];omega
 have L : sourceOne t A := o.cut _
 have R : sourceOne t B := o.cut _
 exact exchangeAlgebra o z1 L R h.shift k.shift X Y (by omega) (exchangeDet t d A B C D _ _ I J X)

#print axioms rectColumns
end Distance.Piece
