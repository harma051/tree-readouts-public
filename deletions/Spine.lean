import Signals
namespace Deletion.Signal
open Tree Hierarchy

def readout (x : Triple) := x.1 - 4*x.2.1 + 4*x.2.2
def bulb := node (path 2) (path 2)
def endCap (x : Tree) := node x bulb
def lineV : Triple := (4,2,1)
def pick (x y : Tree) (i : Bool) := if i then x else y
def line (x y : Tree) : List Bool → Tree
 | [] => leaf
 | i::s => node (line x y s) (pick x y i)

def digits : List Bool → Nat
 | [] => 0
 | i::s => digits s + 16^s.length * i.toNat

theorem bound (s) : digits s < 16^s.length := by
 induction s with
 | nil => decide
 | cons i s ih =>
   rw [digits,List.length_cons,Nat.pow_succ]
   cases i <;> simp <;> omega

theorem unique {s t} (e : List.length s=List.length t) (h : digits s=digits t) : s=t := by
 induction s generalizing t with
 | nil => cases t <;> simp_all
 | cons i s ih =>
   cases t with
   | nil => simp at e
   | cons j t =>
     have l : s.length=t.length := by simpa using e
     have p := bound s
     have r := bound t
     rw [digits,digits,l] at h
     rw [l] at p
     cases i <;> cases j <;> simp at h ⊢ <;> first | exact ih l (by omega) | omega

variable {q : Nat} {x y a b : Tree} {i : Int}

theorem readLeft (v : Triple) (j : Int) :
 readout (bil v (mul j unitV)) = j * readout v := by
 rcases v with ⟨_,_,_⟩
 simp only [readout,mul,unitV,bil,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_add,
   Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
 simp only [← Int.mul_assoc]
 omega

theorem readRight (v : Triple) (j : Int) :
 readout (bil v (mul j lineV)) = j * test v := by
 rcases v with ⟨_,_,_⟩
 simp only [readout,test,mul,lineV,bil,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_add,
   Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
 simp only [← Int.mul_assoc]
 omega

theorem capRead (p : Agree q x y) :
 (gap q (endCap x) (endCap y)).1 = 9 * readout (gap q x y) := by
 have e : atZero bulb=(36,54,81) := by rw [zeroFull]; rfl
 rw [endCap,endCap,through p,e]
 generalize gap q x y = v
 rcases v with ⟨_,_,_⟩
 simp only [bil,readout,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
 simp only [← Int.mul_assoc]
 omega

theorem lineZero (g : Good q x y i) (s : List Bool) :
 atZero (line x y s) = mul ((16*i)^s.length) lineV := by
 induction s with
 | nil => rw [line,zeroFull]; rfl
 | cons j s ih =>
   have h : atZero (pick x y j)=mul i unitV := by cases j; exact g.right; exact g.left
   rw [line,zeroNode,ih,h,mulBil,show bil lineV unitV=mul 16 lineV by rfl,mulMul,
      List.length_cons,Int.pow_succ,Int.mul_assoc,Int.mul_comm i 16]

theorem nextAgree (g : Good q x y i) (j k : Bool) :
 Agree q (pick x y j) (pick x y k) ∧
 test (gap q (pick x y j) (pick x y k))=
 ((j.toNat : Int)-k.toNat)*test (gap q x y) := by
 have self (t) : Agree q t t := by intro f h _; simp [diff]
 have h : Agree q y x := by
   intro f l p; have w := g.small f l p; unfold diff at *; omega
 cases j <;> cases k
 all_goals refine ⟨by first | exact self _ | exact h | exact g.small,?_⟩
 all_goals simp [gap,coeffDiff,minus,test,pick] <;> omega

theorem twoChanges (p : Agree q x y) (r : Agree q a b) :
 gap q (node x a) (node y b) =
 plus (bil (gap q x y) (atZero a)) (bil (gap q a b) (atZero y)) := by
 rw [←through p,←through r]
 simp only [gap,coeffDiff,nodeDeck,commute (finite a) (finite y),commute (finite b) (finite y),
   plus,minus,Prod.mk.injEq]
 repeat' first | constructor | omega


theorem readSum (v w) : readout (plus v w) = readout v + readout w := by
 unfold readout plus; simp only; omega

theorem mulPower (a b : Int) (n : Nat) : (a*b)^n=a^n*b^n := by
 induction n with
 | zero => rfl
 | succ n ih => rw [Int.pow_succ,ih,Int.pow_succ,Int.pow_succ]; ac_rfl

theorem transmit (g : Good q x y i) {s t : List Bool} (len : s.length=t.length) :
 Agree q (line x y s) (line x y t) ∧
 i * readout (gap q (line x y s) (line x y t)) =
 i^s.length * ((digits s : Int)-digits t) * test (gap q x y) := by
 induction s generalizing t with
 | nil =>
   cases t with
   | nil => exact ⟨by intro f h _; simp [diff],by simp [readout,gap,coeffDiff,minus,digits]⟩
   | cons => simp at len
 | cons j s ih =>
   cases t with
   | nil => simp at len
   | cons k t =>
     have e : s.length=t.length := by simpa using len
     obtain ⟨p,v⟩ := ih e
     obtain ⟨r,w⟩ := nextAgree g j k
     have h : atZero (pick x y j)=mul i unitV := by cases j; exact g.right; exact g.left
     rw [line,line]
     refine ⟨chain (lhs p _) (rhs r _),?_⟩
     rw [twoChanges p r,readSum,h,lineZero g,readLeft,readRight,Int.mul_add,v,w,digits,digits,
       List.length_cons,e,Int.pow_succ,mulPower]
     simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,show ((16:Nat):Int)=16 by rfl,
       Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
     omega

theorem separate (p : Agree q x y) (h : (gap q x y).1 ≠ 0) : FirstAt q x y := by
 have g : Finite (diff (deck x) (deck y)) := .minus (finite _) (finite _)
 constructor
 · intro j hj
   apply (sameDeck _ _ _).mpr
   funext f
   have e := p (fun r => if r.size=j then f r.d else 0) (fun _ => 0)
      (fun r hr => if_neg (by omega))
   rw [g.zero] at e
   exact Int.sub_eq_zero.mp e
 · intro eq
   have e := p (low q (fun r => r.d 2*r.d 2))
       (fun r => if r.size=q then r.d 2*r.d 2 else 0)
       (by intro r hr; simp only [low]; split <;> split <;> first | rfl | omega)
   have k := congrFun ((sameDeck _ _ _).mp eq) (fun f => f 2*f 2)
   exact h (e.trans (Int.sub_eq_zero.mpr k))

theorem distinguish (g : Good q x y i) {s t : List Bool} (len : s.length=t.length) (ne : s≠t) :
 FirstAt q (endCap (line x y s)) (endCap (line x y t)) := by
 obtain ⟨p,v⟩ := transmit g len
 refine separate (x:=endCap _) (y:=endCap _) (lhs p _) ?_
 rw [capRead p]
 have hi : i≠0 := by
   intro eq; have z := g.scalar; rw [eq] at z; revert z; decide
 have hd : (digits s : Int)-digits t≠0 := by
   intro e; exact ne (unique len (by omega))
 have hp (n : Nat) : i^n≠0 := by
   induction n with
   | zero => rw [Int.pow_zero]; decide
   | succ n ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih hi
 refine Int.mul_ne_zero (by decide) ?_
 intro eq
 rw [eq,Int.mul_zero] at v
 exact Int.mul_ne_zero (Int.mul_ne_zero (hp _) hd) (detected _ g.live) v.symm

end Deletion.Signal
