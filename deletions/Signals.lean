import SizeBounds
namespace Deletion.Signal
open Tree Threshold

def mul (i : Int) (x : Triple) : Triple := (i*x.1,i*x.2.1,i*x.2.2)
def unitV : Triple := (4,-2,1)
def tip := node leaf leaf
def norm (x : Tree) := node (node x tip) nil
def start (x : Tree) := node (node (norm (node x nil)) nil) nil
def atZero (t) := coeff (deck t) 0
def gap (q x y) := coeff (diff (deck x) (deck y)) q
def test (v : Triple) := v.1 + 4*v.2.1 + 4*v.2.2

theorem mulBil (i j x y) : bil (mul i x) (mul j y) = mul (i*j) (bil x y) := by
 simp only [mul,bil,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
theorem mulMul (i j x) : mul i (mul j x) = mul (i*j) x := by
 simp only [mul,Int.mul_assoc]
theorem zeroNode (t u) : atZero (node t u) = bil (atZero t) (atZero u) :=
 coeffJoin (finite t) (finite u) (base _) (base _)
theorem zeroFull (t) : atZero t = mom (atom (full t)) := by
 unfold atZero coeff
 rw [show layer (deck t) 0 = atom (full t) from funext (emptySet t)]

open Hierarchy
variable {q a b : Nat} {x y u w : Tree}
theorem through (h : Agree q x y) (t) :
 gap q (node x t) (node y t) = bil (gap q x y) (atZero t) :=
 coeffJoin (.minus (finite x) (finite y)) (finite t) h (base _)

def shape (x : Triple) := bil (bil x (16,16,16)) (1,0,0)
theorem throughNorm (h : Agree q x y) :
 gap q (norm x) (norm y) = shape (gap q x y) := by
 rw [norm,norm,through (lhs h _),through h,zeroFull,zeroFull]
 rfl

theorem switchGap (p : Agree a x y) (r : Agree b u w) :
 Agree (a+b) (fork x u y w) (fork x w y u) ∧
 gap (a+b) (fork x u y w) (fork x w y u) =
 minus (bil (bil (gap a x y) (gap b u w)) (bil (atZero y) (atZero w)))
       (bil (bil (gap a x y) (atZero w)) (bil (atZero y) (gap b u w))) := by
 have da := Finite.minus (finite x) (finite y)
 have db := Finite.minus (finite u) (finite w)
 have e := base (deck y)
 have f := base (deck w)
 have z := switch (finite x) (finite y) (finite u) (finite w)
 have l := (p.prod r).prod (e.prod f)
 have g := (p.prod f).prod (e.prod r)
 have j := coeffJoin (da.joined db) ((finite y).joined (finite w)) (p.prod r) (e.prod f)
 have k := coeffJoin (da.joined (finite w)) ((finite y).joined db) (p.prod f) (e.prod r)
 rw [coeffJoin da db p r,coeffJoin (finite y) (finite w) e f] at j
 rw [coeffJoin da (finite w) p f,coeffJoin (finite y) db e r] at k
 simp only [Nat.add_zero,Nat.zero_add] at g j k
 unfold Agree gap fork
 simp only [nodeDeck,z,coeffDiff] at *
 exact ⟨l.minus g,by rw [j,k]; rfl⟩

def ok (x : V) := x=(2,4,1) ∨ x=(0,0,1) ∨ x=(0,0,2) ∨ x=(0,0,3) ∨ x=(0,0,4)
instance (x) : Decidable (ok x) := by unfold ok; infer_instance
def sign (v : V) := v=(4,3,1) ∨ v=(1,2,4)
set_option maxHeartbeats 4000000
theorem closure (x y u w : V) (hx : ok x) (hy : ok y) (hu : sign u) (hw : sign w) :
 ok (B (B (sub (B (B x y) (B u w)) (B (B x w) (B u y))) (1,1,1)) (1,0,0)) := by
 rcases hu with rfl|rfl <;> rcases hw with rfl|rfl <;>
   rcases hx with rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem detected (x : Triple) (h : ok (reduce x)) : test x ≠ 0 := by
 have e : ∀ v : V, ok v → (v.1+4*v.2.1+4*v.2.2)%5 ≠ 0 := by
   intro v hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> decide
 intro eq
 have z := e (reduce x) h
 unfold test at eq
 simp only [reduce,red] at z
 omega


theorem signOf (i : Int) (h : red i=1 ∨ red i=4) : sign (reduce (mul i unitV)) := by
 simp only [mul,unitV,reduce,rm]
 rcases h with a|a <;> rw [a] <;> first | exact Or.inl (by decide) | exact Or.inr (by decide)

def mass (i j : Int) := (i*j)*(i*j)*36864
theorem normZero {i j : Int}
 (x1 : atZero x=mul i unitV) (y1 : atZero y=mul i unitV)
 (u1 : atZero u=mul j unitV) (w1 : atZero w=mul j unitV) :
 atZero (norm (fork x u y w)) = mul (mass i j) unitV := by
 have t : atZero tip = mul 1 (16,16,16) := by rw [zeroFull]; rfl
 have n : atZero nil = mul 1 (1,0,0) := by rw [zeroFull]; rfl
 simp only [norm,fork,zeroNode,x1,y1,u1,w1,t,n,mulBil,Int.mul_one]
 change mul _ (mul 36864 unitV) = _
 rw [mulMul]; rfl

theorem massSign {i j : Int} (h : red i=1 ∨ red i=4) (g : red j=1 ∨ red j=4) :
 red (mass i j)=4 := by
 simp only [mass,rm]
 rcases h with p|p <;> rcases g with r|r <;> rw [p,r] <;> decide

structure Good (q : Nat) (x y : Tree) (i : Int) : Prop where
 small : Agree q x y
 live : ok (reduce (gap q x y))
 left : atZero x=mul i unitV
 right : atZero y=mul i unitV
 scalar : red i=1 ∨ red i=4

theorem initialGood : Good 1 (start X) (start Y) 256 := by
 constructor
 · exact lhs (lhs (lhs (lhs (lhs first _) _) _) _) _
 · have h : Agree 1 X Y := first
   have k : Agree 1 (norm (node X nil)) (norm (node Y nil)) := lhs (lhs (lhs h _) _) _
   unfold start
   rw [through (lhs k _),through k,
      throughNorm (lhs h _),through h,zeroFull]
   unfold gap; rw [firstCoeff]; decide +kernel
 · rw [zeroFull]; decide +kernel
 · rw [zeroFull]; decide +kernel
 · exact Or.inl rfl

theorem nextGood {i j} (p : Good a x y i) (r : Good b u w j) :
 Good (a+b) (norm (fork x u y w)) (norm (fork x w y u)) (mass i j) := by
 obtain ⟨e,f⟩ := switchGap p.small r.small
 refine ⟨lhs (lhs e _) _,?_,normZero p.left p.right r.left r.right,
   normZero p.left p.right r.right r.left,Or.inr (massSign p.scalar r.scalar)⟩
 rw [throughNorm e,f,p.right,r.right]
 simp only [shape,reduceBil,reduceMinus]
 exact closure _ _ _ _ p.live r.live (signOf i p.scalar) (signOf j r.scalar)
end Deletion.Signal
