import Response
namespace Distance
namespace Tree
variable {d e x y t c b : Int} {i j : Nat}

theorem sourceOne.prod (p : sourceOne t d) (q : sourceOne t e) :
 sourceOne t (d*e) := by
 obtain ⟨a,rfl⟩ := p
 obtain ⟨v,rfl⟩ := q
 refine ⟨a+v+t*a*v,?_⟩
 simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one,Int.mul_assoc,
   Int.mul_left_comm,Int.mul_comm]
 omega

theorem sourceOne.cut (p : sourceOne t d) (a) : sourceOne t (d-t*t*a) := by
 obtain ⟨v,rfl⟩ := p
 exact ⟨v-t*a,by rw [Int.mul_assoc,Int.mul_sub]; omega⟩

theorem powers (t : Int) (i j : Nat) : t^(i+j)=t^i*t^j := by
 induction j with
 | zero => simp
 | succ j ih => rw [←Nat.add_assoc,Int.pow_succ,ih,Int.pow_succ t j,Int.mul_assoc]

theorem term.prod (p : term t i c x) (q : term t j b y) :
 term t (i+j) (c*b) (x*y) := by
 obtain ⟨a,rfl⟩ := p
 obtain ⟨v,rfl⟩ := q
 refine ⟨a*b+c*v+t*a*v,?_⟩
 rw [powers]
 simp only [Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
 omega

theorem term.scale (p : term t i c x) (q : sourceOne t d) : term t i c (d*x) := by
 have g : term t 0 1 d := by simpa [term] using q
 simpa using g.prod p

theorem term.shift (p : term t i c x) : term t (i+2) c (t*t*x) := by
 have g : term t 2 1 (t*t) := ⟨0,by simp [Int.pow_succ]⟩
 rw [Nat.add_comm]
 simpa using g.prod p

theorem term.twice (p : term t i c x) : term t i (c+c) (x+x) := by
 obtain ⟨a,rfl⟩ := p
 exact ⟨a+a,by simp only [Int.mul_add]; omega⟩

end Tree

namespace Piece
open Tree
variable {P Q : Piece}

/-- The forests are measured at a common source. Their output difference
    is specified to its first nonzero term. -/
def Lead (P Q : Piece) (j : Nat) (c : Int) :=
 ∀ t : Int, ∃ d a b, sourceOne t d ∧ term t j c (a-b) ∧
   P.Response t d a ∧ Q.Response t d b

theorem firstLead : startL.Lead startR 4 2 := by
 intro t
 let u := 1-t*t*(1+1)
 let v := 1-t*t*1
 have l : startL.Response t u (1+u) := by
   have e := (seed t).scale u
   rw [Int.mul_one] at e
   exact ((seed t).sum (seed t)).raise.sum e
 have r : startR.Response t v (1+1) := (seed t).raise.sum (seed t).raise
 have w := r.scale u
 rw [Int.mul_comm u v] at w
 have one : sourceOne t 1 := ⟨0,by simp⟩
 refine ⟨_,_,_,(one.cut 1).prod (one.cut (1+1)),⟨0,?_⟩,l.scale v,w⟩
 unfold u v
 simp only [Int.pow_succ,Int.pow_zero,Int.mul_zero,Int.add_zero,
    show (2:Int)=1+1 by rfl,Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,
    Int.mul_one,Int.one_mul,Int.mul_assoc]
 omega

theorem identity (d t a b : Int) :
 let u := d-t*t*(a+a)
 let v := d-t*t*(b+b)
 let s := d-t*t*(a+b)
 s*(v*d+u*d)-u*v*(d+d) =
 d*((t*t*(a-b))*(t*t*(a-b))+(t*t*(a-b))*(t*t*(a-b))) := by
 dsimp
 simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
 omega

theorem Lead.more {i c} (e : P.Lead Q i c) :
 (P.parallel Q 2).Lead (P.crossed Q 2) (i+2+(i+2)) (c*c+c*c) := by
 intro t
 obtain ⟨d,a,b,h,g,p,q⟩ := e t
 let u := d-t*t*(a+a)
 let v := d-t*t*(b+b)
 let s := d-t*t*(a+b)
 have l : (P.box P).Response t u d := (p.sum p).raise
 have r : (Q.box Q).Response t v d := (q.sum q).raise
 have k : (P.box Q).Response t s d := (p.sum q).raise
 have z := l.scale v
 rw [Int.mul_comm v u] at z
 have w := (z.sum (r.scale u)).scale s
 rw [Int.mul_comm s (u*v)] at w
 refine ⟨_,_,_,((h.cut _).prod (h.cut _)).prod (h.cut _),?_,w,(k.sum k).scale (u*v)⟩
 unfold u v s
 rw [identity]
 exact (g.shift.prod g.shift).twice.scale h

def amount (n : Nat) : Int := (2:Int)^(2^(n+1)-1 : Nat)

theorem amountPos (n) : 0<amount n := by
 unfold amount
 exact Int.pow_pos (by decide)

theorem family (n) : ∃ P Q, Pair n P Q ∧ P.Lead Q (4*2^(n+1)-4) (amount n) := by
 induction n with
 | zero => exact ⟨_,_,start,firstLead⟩
 | succ n ih =>
   obtain ⟨P,Q,p,e⟩ := ih
   have z := Nat.two_pow_pos (n+1)
   have h : amount (n+1)=amount n*amount n+amount n*amount n := by
     unfold amount
     rw [show 2^(n+1+1)-1=(2^(n+1)-1)+(2^(n+1)-1)+1 by rw [Nat.pow_succ _ (n+1)]; omega,
       Int.pow_succ,powers]
     omega
   rw [h,show 4*2^(n+1+1)-4 = 4*2^(n+1)-4+2+(4*2^(n+1)-4+2) by rw [Nat.pow_succ _ (n+1)]; omega]
   exact ⟨_,_,p.more,e.more⟩

#print axioms family
end Piece
end Distance
