import WalkSeries
namespace Distance.GF
open Series Tree
noncomputable section

variable {a b c d : Seq} {i j : Nat} {u v : Int}

theorem prodU (p : UnitAt a) (q : UnitAt b) : UnitAt (a ⊠ b) := by
 unfold UnitAt at *;rw [conv,p,q];rfl

def den (a : Seq) := one ⊟ z ⊠ a
def loss (a : Seq) := E a ⊠ inv a

theorem denU (a) : UnitAt (den a) := by rw [UnitAt,den,atSub,zz];rfl

theorem clear (p : UnitAt a) (b) : a ⊠ (inv a ⊠ b)=b := by rw [←ma,mulInv a p,mo]

theorem prodInv (p : UnitAt a) (q : UnitAt b) : inv (a ⊠ b)=inv a ⊠ inv b := by
 apply cancel _ _ _ (prodU p q)
 rw [mulInv _ (prodU p q),ma,ml b, mulInv b q,om,mulInv a p]

theorem prodLoss (p : UnitAt a) (q : UnitAt b) : loss (a ⊠ b)=loss a ⊞ loss b := by
 unfold loss
 rw [em,prodInv p q,mp,ma,ml b,mulInv b q,om,mc a (E b),ma,clear p]

theorem sumInv (p : UnitAt a) (q : UnitAt b) : inv a ⊞ inv b=(a ⊞ b) ⊠ inv (a ⊠ b) := by
 rw [prodInv p q,mp,clear p,ml b,mulInv b q,om]
 funext k; simp only [atPlus,Int.add_comm]

theorem subInv (p : UnitAt a) (q : UnitAt b) :
 inv a ⊟ inv b=(b ⊟ a) ⊠ inv (a ⊠ b) := by
 rw [prodInv p q,ms,ml b,mulInv b q,om,clear p]

abbrev Hit (a : Seq) (i : Nat) (u : Int) := First a i u

theorem addH (p : Hit a i u) (q : Hit b i v) : Hit (a ⊞ b) i (u+v) :=
 ⟨fun k h => by rw [atPlus,p.1 k h,q.1 k h];rfl,by rw [atPlus,p.2,q.2]⟩
theorem subH (p : Hit a i u) (q : Hit b i v) : Hit (a ⊟ b) i (u-v) :=
 ⟨fun k h => by rw [atSub,p.1 k h,q.1 k h];rfl,by rw [atSub,p.2,q.2]⟩
theorem flipH (p : Hit (a ⊟ b) i u) : Hit (b ⊟ a) i (-u) := by
 have h (k) : (b ⊟ a) k= -(a ⊟ b) k := by rw [atSub,atSub];omega
 exact ⟨fun k l => by rw [h,p.1 k l];rfl,by rw [h,p.2]⟩
theorem unitH (p : Hit a i u) (q : UnitAt b) : Hit (a ⊠ b) i u := by
 have g := lead a b p (show First b 0 1 from ⟨fun _ h => by omega,q⟩)
 simpa using g
theorem prodH (p : Hit a i u) (b : Seq) : Hit (a ⊠ b) i (u*b 0) :=
 lead a b p (show First b 0 (b 0) from ⟨fun _ h => by omega,rfl⟩)
theorem shiftH (p : Hit a i u) : Hit (z ⊠ a) (i+2) u := by
 rw [zz]
 constructor
 · rintro (_|(_|k)) h
   · rfl
   · rfl
   · exact p.1 _ (by omega)
 · exact p.2
theorem lowerH (p : Hit a i u) (q : j<i) : Hit a j 0 :=
 ⟨fun _ l => p.1 _ (by omega),p.1 _ q⟩

theorem invH (p : UnitAt a) (q : UnitAt b) (h : Hit (a ⊟ b) i u) :
 Hit (inv a ⊟ inv b) i (-u) := by
 rw [subInv p q]
 exact unitH (flipH h) (invOne _)

theorem denH (h : Hit (a ⊟ b) i u) : Hit (den a ⊟ den b) (i+2) (-u) := by
 rw [show den a ⊟ den b=z ⊠ (b ⊟ a) by unfold den;gf_ring]
 exact shiftH (flipH h)

theorem lossH (p : UnitAt a) (q : UnitAt b) (h : Hit (a ⊟ b) i u) :
 Hit (loss a ⊟ loss b) i (↑i*u) := by
 have k : Hit (E (a ⊟ b)) i (↑i*u) :=
   ⟨fun n l => by rw [E,h.1 _ l,Int.mul_zero],by rw [E,h.2]⟩
 have g := addH (unitH k (invOne a)) (prodH (invH p q h) (E b))
 rw [show E b 0=0 by simp [E],Int.mul_zero,Int.add_zero] at g
 rw [show loss a ⊟ loss b=E (a ⊟ b) ⊠ inv a ⊞ (inv a ⊟ inv b) ⊠ E b by unfold loss;gf_ring]
 exact g

theorem sumH (p : UnitAt a) (q : UnitAt b) (r : UnitAt c) (s : UnitAt d)
 (h : Hit (a ⊞ b ⊟ (c ⊞ d)) i u) (g : Hit (a ⊠ b ⊟ c ⊠ d) i v) :
 Hit (inv a ⊞ inv b ⊟ (inv c ⊞ inv d)) i (u-(v+v)) := by
 rw [sumInv p q,sumInv r s]
 have j := addH (unitH h (invOne (a ⊠ b)))
   (prodH (invH (prodU p q) (prodU r s) g) (c ⊞ d))
 unfold UnitAt at r s
 rw [atPlus,r,s,Int.mul_add,Int.mul_one,show u+(-v + -v)=u-(v+v) by omega] at j
 generalize inv (a ⊠ b)=x at *
 generalize inv (c ⊠ d)=y at *
 rw [show (a ⊞ b) ⊠ x ⊟ (c ⊞ d) ⊠ y=(a ⊞ b ⊟ (c ⊞ d)) ⊠ x ⊞ (x ⊟ y) ⊠ (c ⊞ d) by gf_ring]
 exact j
end
end Distance.GF
