import LateSplit
namespace Distance

def total {V : Type} (l : List V) (f : V → Int) := (l.map f).sum

theorem extractLinear {V : Type} (l : List V) (a b : Int) (f g h : V → Int)
 (e : ∀ v, h v=a*f v+b*g v) :
 total l h=a*total l f+b*total l g := by
 induction l with
 | nil => simp [total]
 | cons v l ih =>
   unfold total at *
   simp only [List.map_cons,List.sum_cons,e,ih,Int.mul_add]
   omega

namespace Tree
variable {V W : Type} (T : Tree V)

def evolve (w : V→Int) : Nat → V→Int
 | 0 => w
 | n+1 => fun x => total T.nodes (fun z => T.adj x z * evolve w n z)

def Forced (x : V) (t b : Int) (w : V→Int) :=
 ∀ z, w z=b*T.walks x z 0+t*T.evolve w 1 z

theorem dynamics {x t b w} (h : T.Forced x t b w) (n z) :
 T.evolve w n z=b*T.walks x z n+t*T.evolve w (n+1) z := by
 induction n generalizing z with
 | zero => exact h z
 | succ n ih =>
   rw [evolve,walks]
   conv => rhs; rhs; rhs; rw [evolve]
   refine extractLinear _ _ _ _ _ _ ?_
   intro y
   conv => lhs; rw [ih y]
   simp only [Int.mul_add,Int.mul_left_comm,Int.mul_comm,Int.mul_assoc]

def sourceOne (t b : Int) := ∃ k, b=1+t*k
def term (t : Int) (j : Nat) (c u : Int) := ∃ z, u=t^j*(c+t*z)

def First (s : Nat → Int) (j : Nat) (c : Int) := (∀ i<j, s i=0) ∧ s j=c

theorem coefficient {f : Nat→Int} {m : Nat} {c : Int}
 (h : ∀ t : Int, 0<t → ∃ b : Int, sourceOne t b ∧ ∃ w : Nat→Int,
   term t m c (w 0) ∧ ∀ i, w i=b*f i+t*w (i+1)) :
 First f m c := by
 have first {f : Nat → Int} (z : Int)
     (p : ∀ t : Int, 0<t → ∃ b, sourceOne t b ∧ ∃ r k : Int, b*f 0+t*r=z+t*k) :
     f 0=z := by
   let t := (↑(f 0-z).natAbs : Int)+1
   obtain ⟨b,⟨i,rfl⟩,r,k,u⟩ := p t (by unfold t; omega)
   apply Int.sub_eq_zero.mp
   apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=t)
   · refine ⟨k-i*f 0-r,?_⟩
     rw [Int.add_mul,Int.one_mul,Int.mul_assoc] at u
     rw [Int.mul_sub,Int.mul_sub]; omega
   · unfold t; omega
 induction m generalizing f with
 | zero =>
   refine ⟨by intro i e; omega,?_⟩
   apply first c
   intro t e
   obtain ⟨b,l,w,⟨i,q⟩,g⟩ := h t e
   rw [g,Int.pow_zero,Int.one_mul] at q
   exact ⟨b,l,w 1,i,q⟩
 | succ m ih =>
   have z : f 0=0 := by
     apply first 0
     intro t e
     obtain ⟨b,l,w,⟨i,q⟩,g⟩ := h t e
     rw [g,Int.pow_succ,Int.mul_comm (t^m),Int.mul_assoc] at q
     exact ⟨b,l,w 1,_,by rw [Int.zero_add]; exact q⟩
   have tail : First (fun i => f (i+1)) m c := by
     apply ih
     intro t e
     obtain ⟨b,l,w,⟨i,q⟩,g⟩ := h t e
     rw [g,z,Int.mul_zero,Int.zero_add,Int.pow_succ,Int.mul_comm (t^m),Int.mul_assoc] at q
     exact ⟨b,l,fun i => w (i+1),⟨i,Int.eq_of_mul_eq_mul_left (by omega : t≠0) q⟩,fun i => g (i+1)⟩
   refine ⟨?_,tail.2⟩
   rintro (_|i) u
   · exact z
   · exact tail.1 i (by omega)

variable {T} {U : Tree W}

/-- Recover an exact first discrepancy from integer responses to I-tA.
    The terms are read one at a time by divisibility at arbitrary t. -/
theorem probe {x y m c} (h : ∀ t : Int, 0<t → ∃ b, sourceOne t b ∧
    ∃ f g, T.Forced x t b f ∧ U.Forced y t b g ∧ term t m c (f x-g y)) :
 First (fun i => T.walks x x i-U.walks y y i) m c := by
 apply coefficient
 intro t e
 obtain ⟨b,l,f,g,p,q,h⟩ := h t e
 refine ⟨b,l,fun n => T.evolve f n x-U.evolve g n y,h,?_⟩
 intro n
 change T.evolve f n x-U.evolve g n y=_
 rw [T.dynamics p n x,U.dynamics q n y]
 simp only [Int.mul_sub]; omega

#print axioms probe
end Tree
end Distance
