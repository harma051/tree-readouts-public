import Reading
namespace Deletion.Sums
open Tree Signal Hierarchy Threshold Codes

variable {x y u w : Tree} {a b : Nat} {i j : Int}

def response (v z : Triple) := test (shape (bil z v))

theorem bilPlus (t u v) : bil (plus t u) v = plus (bil t v) (bil u v) := by
 rcases t with ⟨_,_,_⟩
 rcases u with ⟨_,_,_⟩
 rcases v with ⟨_,_,_⟩
 simp only [bil,plus,Int.add_mul,Int.mul_add,Prod.mk.injEq]
 repeat' first | constructor | omega

theorem linear (v z t) : response v (plus z t) = response v z + response v t := by
 unfold response shape
 rw [bilPlus,bilPlus,bilPlus]
 simp only [test,plus]; omega

theorem earlier (p : Agree b x y) (h : a<b) :
 Agree a x y ∧ gap a x y=(0,0,0) := by
 refine ⟨fun f g e => p f g (fun t ht => e t (by omega)),?_⟩
 have z (f : Obs) : layer (diff (deck x) (deck y)) a f=0 := by
   have r := p (low a f) (fun _ => 0) (fun t ht => if_neg (by omega))
   exact r.trans (Finite.minus (finite _) (finite _)).zero
 simp only [gap,coeff,mom,z]

theorem fixedGap (a) (x) : Agree a x x ∧ gap a x x=(0,0,0) := by
 exact ⟨by intro f g _; simp [diff],by simp [gap,coeffDiff,minus]⟩

theorem chosen (p : Good a x y i) (s) : atZero (pick x y s)=mul i unitV := by
 cases s; exact p.right; exact p.left

theorem signed (x y : Tree) (a : Nat) (s t : Bool) (v k) :
 response v (bil (gap a (pick x y s) (pick x y t)) k) =
 ((s.toNat:Int)-t.toNat)*response v (bil (gap a x y) k) := by
 have z (l) : response v (bil (gap a l l) k)=0 := by
   rw [(fixedGap _ _).2]; simp [response,bil,shape,test]
 have eq : plus (gap a y x) (gap a x y)=(0,0,0) := by
   simp only [gap,coeffDiff,plus,minus,Prod.mk.injEq]
   repeat' first | constructor | omega
 have r : response v (bil (gap a y x) k) + response v (bil (gap a x y) k)=0 := by
   rw [←linear,←bilPlus,eq]; simp [response,bil,shape,test]
 cases s <;> cases t <;> simp [pick,z] <;> omega

def active (x y u : V) :=
 let s := B (B (B (B x y) (B u y)) (1,1,1)) (1,0,0)
 (s.1+4*s.2.1+4*s.2.2)%5 ≠ 0
instance (x y u) : Decidable (active x y u) := by unfold active; infer_instance

theorem survive (x y u) (p : ok x) (r : sign y) (s : sign u) : active x y u := by
 rcases p with rfl|rfl|rfl|rfl|rfl <;> rcases r with rfl|rfl <;> rcases s with rfl|rfl <;> decide +kernel

theorem symmetric (v z) : bil v z=bil z v := by
 simp only [bil,Int.mul_comm,Prod.mk.injEq]
 repeat' first | constructor | omega

theorem visible (p : Good a x y i) (h : red j=1 ∨ red j=4) :
 response (bil (mul i unitV) (mul j unitV)) (bil (gap a x y) (mul j unitV)) ≠ 0 := by
 have k := survive _ _ _ p.live (signOf j h) (signOf i p.scalar)
 intro eq
 unfold active at k
 apply k
 let f (v : V) := (v.1+4*v.2.1+4*v.2.2)%5
 have a1 (z : Triple) : f (reduce z) = red (test z) := by simp only [f,reduce,test,red]; omega
 have z := congrArg red eq
 unfold response at z
 rw [←a1] at z
 simp only [shape,reduceBil,show reduce (16,16,16)=(1,1,1) by rfl,
   show reduce (1,0,0)=(1,0,0) by rfl] at z
 exact z

end Deletion.Sums
