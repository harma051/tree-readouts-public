import Simultaneous
import Profiles
namespace Deletion.AnySize
open Tree Signal Hierarchy

def stem : Nat → Tree
 | 0 => tip
 | k+1 => node (stem k) nil

def cap (k : Nat) (t : Tree) := node (node t (stem k)) nil

theorem stemSize (k : Nat) : vertices (stem k)=3+k := by
 induction k with
 | zero => rfl
 | succ k ih => rw [stem,vertices,ih,vertices]; omega

theorem capSize (k t) : vertices (cap k t)=vertices t+5+k := by
 simp only [cap,vertices,stemSize]; omega

theorem invariant (k) : atZero (stem k)=(16,16,16) := by
 induction k with
 | zero => rw [stem,zeroFull]; rfl
 | succ k ih => rw [stem,zeroNode,ih,zeroFull]; rfl

def score (n : Nat) (t : Tree) := (coeff (deck t) n).1

variable {x y : Tree} {n : Nat} {i : Int}

theorem transfer (p : Agree n x y) (k) :
 score n (cap k x) - score n (cap k y) = 16*readout (gap n x y) := by
 have a : score n (cap k x) - score n (cap k y) = (gap n (cap k x) (cap k y)).1 := by
   rw [gap,coeffDiff]; rfl
 rw [a,cap,cap,through (lhs p _),through p,invariant,zeroFull nil]
 change (bil (bil (gap n x y) (16,16,16)) (1,0,0)).1 = _
 generalize gap n x y = v
 rcases v with ⟨_,_,_⟩
 simp only [bil,readout]; omega

theorem exactLevel (p : Agree n x y) (k) (h : score n (cap k x) ≠ score n (cap k y)) :
 FirstAt n (cap k x) (cap k y) := by
 apply separate (lhs (lhs p _) _)
 rw [gap,coeffDiff]
 exact fun e => h (Int.sub_eq_zero.mp e)

theorem power (hi : i≠0) (n : Nat) : i^n ≠ 0 := by
 induction n with
 | zero => rw [Int.pow_zero]; decide
 | succ n ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih hi

/-- Removing a fixed nonzero scale yields an integer slope even at
    length zero, where both digit strings are empty. -/
theorem cancel {v d c : Int} {l : Nat} (hi : i≠0)
 (z : l=0 → d=0) (e : i*v=i^l*d*c) :
 16*v=(16*i^(l-1)*c)*d := by
 apply Int.eq_of_mul_eq_mul_left hi
 cases l with
 | zero =>
   rw [z rfl,Int.mul_zero,Int.zero_mul] at e
   rw [z rfl,Int.mul_zero,Int.mul_zero,Int.mul_left_comm,e,Int.mul_zero]
 | succ l =>
   rw [Int.mul_left_comm i,e,Int.pow_succ,Nat.succ_sub_one]
   ac_rfl

def certified (n : Nat) (x y : Tree) :=
 FirstAt n x y ∧ Protected n x y

theorem binary (q : Nat) (hq : 1≤q) :
 ∃ (W : Nat) (T : Nat → List Bool → Tree) (slope : Nat → Int),
 12*(3*W+5)=65*(vertices (family q false)+1) ∧
 (∀ k s, vertices (T k s)=6+s.length*W+k) ∧
 (∀ d, slope d ≠ 0) ∧
 ∀ (k : Nat) (s t : List Bool), s.length=t.length →
 score q (T k s)-score q (T k t) = slope s.length*((digits s:Int)-digits t) ∧
 (∀ n, 2^n ≤ q → Play.Online n (T k s) (T k t)) ∧
 (∀ n, 2^(n+1) ≤ q → Play.SameColors n (T k s) (T k t)) ∧
 (s≠t → certified q (T k s) (T k t)) := by
 obtain ⟨x,y,i,g,m,o,e,z⟩ := buildOnline q hq
 let c (d : Nat) := 16*i^(d-1)*test (gap q x y)
 have hi : i≠0 := by intro u; have l := g.scalar; rw [u] at l; revert l; decide
 have nz (d) : c d ≠ 0 :=
   Int.mul_ne_zero (Int.mul_ne_zero (by decide) (power hi _)) (detected _ g.live)
 refine ⟨vertices x+1,fun k s => cap k (line x y s),c,by omega,?_,nz,?_⟩
 · intro k s
   change vertices (cap k (line x y s))=_
   rw [capSize,lineSize e]; omega
 intro k s t len
 obtain ⟨p,v⟩ := transmit g len
 have zero (l : s.length=0) : (digits s:Int)-digits t=0 := by
   have h : s=[] := List.eq_nil_of_length_eq_zero l
   have h' : t=[] := List.eq_nil_of_length_eq_zero (len.symm.trans l)
   rw [h,h',Int.sub_self]
 have a := (transfer p k).trans (cancel hi zero v)
 have adaptive (n) (h : 2^n ≤ q) : Play.Online n (cap k (line x y s)) (cap k (line x y t)) :=
   (((o n h).words len).extend _).extend _
 refine ⟨a,adaptive,fun n h => Play.colors (adaptive _ h),fun ne => ⟨exactLevel p k ?_,(((m.words len).extend _).extend _).protect⟩⟩
 intro eq
 have hd : (digits s:Int)-digits t≠0 := fun u => ne (unique len (by omega))
 rw [eq,Int.sub_self] at a
 exact Int.mul_ne_zero (nz _) hd a.symm

#print axioms transfer
#print axioms binary
end Deletion.AnySize
