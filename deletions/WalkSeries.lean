import ExchangeCost
import NearShapes
namespace Distance.GF
open Series Tree
noncomputable section

def plus (a b : Seq) : Seq := fun i => a i+b i
def sub (a b : Seq) : Seq := fun i => a i-b i
def one : Seq := fun i => if i=0 then 1 else 0
def t : Seq := later one
def z : Seq := conv t t
def nil : Seq := fun _ => 0
def E (a : Seq) : Seq := fun i => (i:Int)*a i

scoped infixl:65 " ⊞ " => Distance.GF.plus
scoped infixl:65 " ⊟ " => Distance.GF.sub
scoped infixl:70 " ⊠ " => Distance.Series.conv

variable (a b c : Seq)
theorem atPlus (n) : (a ⊞ b) n=a n+b n := rfl
theorem atSub (n) : (a ⊟ b) n=a n-b n := rfl
theorem ma : (a ⊠ b) ⊠ c=a ⊠ (b ⊠ c) := funext (assoc a b c)
theorem mc : a ⊠ b=b ⊠ a := funext (comm a b)
theorem ml : a ⊠ (b ⊠ c)=b ⊠ (a ⊠ c) := by rw [←ma,mc a,ma]
theorem mp : (a ⊞ b) ⊠ c=a ⊠ c ⊞ b ⊠ c := by
 funext n; simpa [plus] using lin a b c 1 n
theorem ms : (a ⊟ b) ⊠ c=a ⊠ c ⊟ b ⊠ c := funext (diff a b c)
theorem pm : c ⊠ (a ⊞ b)=c ⊠ a ⊞ c ⊠ b := by rw [mc,mp,mc a,mc b]
theorem sm : c ⊠ (a ⊟ b)=c ⊠ a ⊟ c ⊠ b := by rw [mc,ms,mc a,mc b]
theorem mo : one ⊠ a=a := by
 funext n
 cases n with
 | zero => simp [conv,one]
 | succ n =>
   rw [conv,zeroL _ _ (i:=n+1) (by simp [tail,one]) (by omega)]
   simp [one]
theorem om : a ⊠ one=a := by rw [mc,mo]
theorem mn : nil ⊠ a=nil := by
 funext n; exact zeroL _ _ (i:=n+1) (fun _ _ => rfl) (by omega)
theorem nm : a ⊠ nil=nil := by rw [mc,mn]
theorem tick : t ⊠ a=later a := by rw [t,mc,shift,om]
theorem zz : z ⊠ a=later (later a) := by rw [z,ma,tick,tick]
theorem et : E t=t := by
 funext n; match n with
 | 0 => rfl
 | 1 => rfl
 | n+2 => simp [E,t,later,one]
theorem ep : E (a ⊞ b)=E a ⊞ E b := by funext i;simp [E,plus,Int.mul_add]
theorem es : E (a ⊟ b)=E a ⊟ E b := by funext i;simp [E,sub,Int.mul_sub]
theorem eo : E one=nil := by funext i;cases i <;> simp [E,one,nil]

theorem em : E (a ⊠ b)=E a ⊠ b ⊞ a ⊠ E b := by
 funext n
 induction n generalizing a with
 | zero => simp [E,plus,conv]
 | succ n ih =>
   have u : tail (E a)=(fun i => 1*E (tail a) i+tail a i) := by
     funext i; simp [tail,E,Int.add_mul,Int.add_comm]
   have h := ih (tail a)
   rw [atPlus] at h
   rw [atPlus,conv,conv.eq_2 a (E b),u,lin]
   change (↑(n+1:Nat):Int)*(a ⊠ b) (n+1)=0*a 0*b (n+1)+_+(a 0*(↑(n+1:Nat)*b (n+1))+_)
   rw [conv,Int.mul_add,Int.mul_left_comm _ (a 0),Int.natCast_add,Int.natCast_one,
     Int.add_mul _ _ ((tail a ⊠ b) n)]
   rw [E] at h
   omega

theorem ez : E z=z ⊞ z := by rw [z,em,et]

macro "gf_ring" : tactic => `(tactic| (
  simp only [ep,es,eo,ez,mp,pm,ms,sm,mo,om,mn,nm,ma,mc,ml]
  <;> funext k <;> simp only [atPlus,atSub,nil] <;> omega))

def UnitAt (a : Seq) := a 0=1

def inv (a : Seq) (n : Nat) : Int :=
 match n with
 | 0 => 1
 | k+1 => -conv (tail a) (fun i => if _ : i≤k then inv a i else 0) k
termination_by n
decreasing_by omega

theorem invOne : UnitAt (inv a) := by rw [UnitAt,inv]
theorem mulInv (u : UnitAt a) : a ⊠ inv a=one := by
 funext n
 unfold UnitAt at u
 cases n with
 | zero => rw [conv,u,inv];rfl
 | succ k =>
   rw [conv,u,inv,Int.one_mul]
   have h := sameConv (f:=tail a) (g:=tail a) (h:=fun i => if _ : i≤k then inv a i else 0)
     (k:=inv a) (n:=k) (fun _ _ => rfl) (fun _ v => dif_pos v)
   rw [h];simp [one];omega

theorem cancel (u : UnitAt a) (h : a ⊠ b=a ⊠ c) : b=c := by
 have e := congrArg (conv (inv a)) h
 simp only [←ma,mc (inv a) a,mulInv a u,mo] at e
 exact e
end
end Distance.GF
