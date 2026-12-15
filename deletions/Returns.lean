import FirstTerms
namespace Distance.GF
open Series Tree
noncomputable section

structure State where
 r : Seq
 f : Seq

def empty : State := ⟨nil,nil⟩
def join (a b : State) : State := ⟨a.r ⊞ b.r,a.f ⊞ b.f⟩
def roof (a : State) : State := ⟨inv (den a.r),a.f ⊞ one ⊟ loss (den a.r)⟩

def edge (a b : State) := a.f ⊞ b.f ⊟ loss (den (a.r ⊠ b.r))



-- Keep both coefficients. Adding a common parent can move the return
-- difference while keeping the trace difference at its old length.
def factorAt (r : Nat) := (2:Int)^(2^r-1 : Nat)
def EitherSign (x a : Int) := x=a ∨ x= -a
def Power (K : Nat) (u : Int) :=
 0<K ∧ ∀ r, K=span r → EitherSign u (factorAt (r+1))
def Scale (K j : Nat) (v : Int) :=
 ∀ r, K=span r → EitherSign v (↑j*factorAt r*factorAt r)

theorem negSign {x a : Int} (h : EitherSign x a) : EitherSign (-x) a := by
 unfold EitherSign at *;omega

theorem basePower : Power 4 2 := by
 refine ⟨by decide,?_⟩
 intro r e
 cases r with
 | zero => exact .inl rfl
 | succ r =>
   rw [span] at e
   cases r <;> rw [span] at e <;> omega

theorem productLaw {k : Nat} {u v : Int} (p : Power k u) (q : Power k v) (j : Nat) :
 Power (2*k+4) (0-(u*(-v)+u*(-v))) ∧ Scale (2*k+4) j (0-↑j*(u*(-v))) := by
 have posK := p.1
 have h (r : Nat) : factorAt (r+1)=factorAt r*factorAt r+factorAt r*factorAt r := by
   have := Nat.two_pow_pos r
   unfold factorAt
   rw [show 2^(r+1)-1=(2^r-1)+(2^r-1)+1 by rw [Nat.pow_succ];omega,Int.pow_succ,powers]
   omega
 have a (r : Nat) (e : 2*k+4=span r) : EitherSign (u*v) (factorAt r*factorAt r) := by
   cases r with
   | zero =>
     rw [span] at e
     omega
   | succ r =>
     rw [span] at e
     have w : k=span r := by omega
     rcases p.2 r w with rfl|rfl <;> rcases q.2 r w with rfl|rfl <;>
       simp [EitherSign,Int.neg_mul,Int.mul_neg]
 constructor
 · refine ⟨by omega,?_⟩
   intro r e
   have := a r e
   rw [Int.mul_neg,h r]
   unfold EitherSign at *
   omega
 · intro r e
   rw [Int.mul_neg,Int.mul_neg,Int.mul_assoc (↑j) (factorAt r)]
   rcases a r e with h|h <;> rw [h] <;> simp only [Int.mul_neg,EitherSign] <;> omega

def Window (K M j : Nat) := K≤j ∧ j≤K+M ∧ j%2=0
def Limit (K M i j : Nat) := Window K M j ∧ K≤i ∧ i≤K+2*M ∧ i%2=0
def Found (K M : Nat) (a b : Seq) :=
 ∃ j, Window K M j ∧ Scale K j (a j-b j) ∧ (∀ k<j,a k=b k) ∧ a j≠b j

variable {K M B : Nat}

theorem found {x y : Seq} {j : Nat} {v : Int} (e : Window K M j)
 (h : Hit (x ⊟ y) j v) (u : v≠0) (law : Scale K j v) : Found K M x y :=
 ⟨j,e,by rw [show x j-y j=v from h.2];exact law,fun k l => Int.sub_eq_zero.mp (h.1 k l),fun g => u (by rw [←h.2,atSub,g,Int.sub_self])⟩

theorem flipFound {x y : Seq} (h : Found K M x y) : Found K M y x := by
 obtain ⟨j,e,w,p,q⟩ := h
 exact ⟨j,e,by rw [show y j-x j= -(x j-y j) by omega];exact fun _ h => negSign (w _ h),fun k l => (p k l).symm,Ne.symm q⟩

theorem raiseLimit {i j : Nat} (h : Limit K M i j) (g : M+1≤B) : Limit K B (i+2) j := by
 unfold Limit Window at *
 omega

def Seen (K M : Nat) (a b : State) :=
 ∃ (i j : Nat) (u v : Int), u≠0 ∧ v≠0 ∧ j≤i ∧ Hit (a.r ⊟ b.r) i u ∧ Hit (a.f ⊟ b.f) j v ∧ Limit K M i j ∧ Power K u ∧ Scale K j v

def Four (K M : Nat) (a b c d : State) :=
 ∃ (i j : Nat) (u v w : Int), u≠0 ∧ v≠0 ∧ j≤i ∧
   Hit (a.r ⊞ b.r ⊟ (c.r ⊞ d.r)) i u ∧ Hit (a.f ⊞ b.f ⊟ (c.f ⊞ d.f)) j v ∧
   Hit (a.r ⊠ b.r ⊟ c.r ⊠ d.r) i w ∧ Limit K M i j ∧ Power K u ∧ Scale K j v

variable {a b c d : State}

theorem seenPair (g' : M≤B) (p : Four K M a b c d) : Seen K B (join a b) (join c d) := by
 obtain ⟨i,j,u,v,_,h,g,e,m,n,_,bound,A,P⟩ := p
 exact ⟨i,j,u,v,h,g,e,m,n,by unfold Limit Window at *;omega,A,P⟩

theorem edgeGap (p : Four K M a b c d) : Found K M (edge a b) (edge c d) := by
 obtain ⟨i,j,_,v,_,_,g,e,_,n,k,bound,A,P⟩ := p
 have w := lowerH (lossH (denU _) (denU _) (denH k)) (j:=j) (by omega)
 apply found bound.1 _ g P
 rw [show edge a b ⊟ edge c d=a.f ⊞ b.f ⊟ (c.f ⊞ d.f) ⊟
   (loss (den (a.r ⊠ b.r)) ⊟ loss (den (c.r ⊠ d.r))) by funext t;simp only [atSub,edge];omega]
 simpa using subH n w

theorem seenRev (p : Seen K M a b) : Seen K M b a := by
 obtain ⟨i,j,u,v,h,g,e,m,n,bound,A,P⟩ := p
 exact ⟨i,j,-u,-v,by omega,by omega,e,flipH m,flipH n,bound,⟨A.1,fun _ h => negSign (A.2 _ h)⟩,fun _ h => negSign (P _ h)⟩

theorem seenPad (s : State) (p : Seen K M a b) : Seen K M (join s a) (join s b) := by
 obtain ⟨i,j,u,v,h,g,e,m,n,bound,A,P⟩ := p
 refine ⟨i,j,u,v,h,g,e,?_,?_,bound,A,P⟩
 · rw [show (join s a).r ⊟ (join s b).r=a.r ⊟ b.r by funext k;simp only [join,atSub,atPlus];omega]
   exact m
 · rw [show (join s a).f ⊟ (join s b).f=a.f ⊟ b.f by funext k;simp only [join,atSub,atPlus];omega]
   exact n

theorem seenRaise (e' : M+1≤B) (p : Seen K M a b) : Seen K B (roof a) (roof b) := by
 obtain ⟨i,j,u,v,h,g,e,m,n,bound,A,P⟩ := p
 have r := invH (denU _) (denU _) (denH m)
 have k := lowerH (lossH (denU _) (denU _) (denH m)) (j:=j) (by omega)
 refine ⟨i+2,j,_,v,by exact Int.neg_ne_zero.mpr (Int.neg_ne_zero.mpr h),g,by omega,r,?_,raiseLimit bound e',by simpa using A,P⟩
 rw [show (roof a).f ⊟ (roof b).f=a.f ⊟ b.f ⊟ (loss (den a.r) ⊟ loss (den b.r))
     by funext i;simp only [roof,atPlus,atSub];omega]
 simpa using subH n k

theorem fourLeft (p : Four K M a b c d) : Four K M b a c d := by
 unfold Four
 rw [mc b.r a.r,show b.r ⊞ a.r=a.r ⊞ b.r by funext i; exact Int.add_comm _ _,
   show b.f ⊞ a.f=a.f ⊞ b.f by funext i; exact Int.add_comm _ _]
 exact p

theorem fourRight (p : Four K M a b c d) : Four K M a b d c := by
 unfold Four
 rw [mc d.r c.r,show d.r ⊞ c.r=c.r ⊞ d.r by funext i; exact Int.add_comm _ _,
   show d.f ⊞ c.f=c.f ⊞ d.f by funext i; exact Int.add_comm _ _]
 exact p

theorem fourRoof {i j : Nat} {u v w : Int}
 (x : Hit (den a.r ⊞ den b.r ⊟ (den c.r ⊞ den d.r)) i u)
 (y : Hit (den a.r ⊠ den b.r ⊟ den c.r ⊠ den d.r) i v)
 (z : Hit (a.f ⊞ b.f ⊟ (c.f ⊞ d.f) ⊟
      (loss (den a.r ⊠ den b.r) ⊟ loss (den c.r ⊠ den d.r))) j w)
 (ne : u-(v+v)≠0) (nw : w≠0) (e : j≤i) (lim : Limit K M i j) (law : Power K (u-(v+v)) ∧ Scale K j w) :
 Four K M (roof a) (roof b) (roof c) (roof d) := by
 refine ⟨i,j,_,w,-v,ne,nw,e,sumH (denU _) (denU _) (denU _) (denU _) x y,?_,?_,lim,law⟩
 · rw [prodLoss (denU _) (denU _),prodLoss (denU _) (denU _)] at z
   rw [show (roof a).f ⊞ (roof b).f ⊟ ((roof c).f ⊞ (roof d).f)=
       a.f ⊞ b.f ⊟ (c.f ⊞ d.f) ⊟
       (loss (den a.r) ⊞ loss (den b.r) ⊟ (loss (den c.r) ⊞ loss (den d.r)))
       by funext i;simp only [roof,atPlus,atSub];omega]
   exact z
 · simp only [roof,←prodInv (denU _) (denU _)]
   exact invH (prodU (denU _) (denU _)) (prodU (denU _) (denU _)) y
end
end Distance.GF
