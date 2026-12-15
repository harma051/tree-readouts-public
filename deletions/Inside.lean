import Masks
namespace Distance.Catalog
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
set_option Elab.async false

/-- Equality of inventories forces equality of this sum. The implication
    used in the certificate goes only in that direction. -/
def weight (r : Row) := r.2^7 % 1000000000000000003
def score (bi : Bool) (x : Code) := ((tags bi x).map weight).sum
def copy (x y : Code) := x.d == y.d && (@List.isPerm Row instBEqOfDecidableEq x.rows y.rows)

def twins (bi : Bool) (a b : Code × Code) : Bool :=
 score bi a.1 + score bi b.1 != score bi a.2 + score bi b.2 || copy a.1 b.2

def triple (bi : Bool) (a b c : Code × Code) : Bool :=
 score bi a.1 + score bi b.1 + score bi c.1 != score bi a.2 + score bi b.2 + score bi c.2 ||
 copy a.1 b.2 || copy a.1 c.2 || copy b.1 a.2 || copy b.1 c.2 || copy c.1 a.2 || copy c.1 b.2

def pairTest (n m : Nat) := (changes n).all fun a =>
 (changes m).all fun b => twins false a b && twins true a b

def threeTest (n m k : Nat) := (changes n).all fun a =>
 (changes m).all fun b => (changes k).all fun c => triple false a b c && triple true a b c

def smallTest (n : Nat) := (List.range (n+1)).all fun m => pairTest (m+5) (n+5)

theorem tiny : ∀ i<5, changes i=[] := by
 intro i h
 match i with
 | 0 | 1 | 2 | 3 | 4 => rfl
 | _+5 => omega

theorem groups :
 threeTest 5 5 5 && threeTest 5 5 6 && threeTest 5 5 7 && threeTest 5 6 6 := by decide +kernel

theorem group5 : smallTest 0=true := by decide +kernel
theorem group6 : smallTest 1=true := by decide +kernel
theorem group7 : smallTest 2=true := by decide +kernel
private def against8 (s : List (Code × Code)) :=
 s.all fun a => (changes 8).all fun b => twins false a b && twins true a b

private theorem first : against8 ((changes 8).take 64)=true := by decide +kernel
private theorem middle : against8 (((changes 8).drop 64).take 64)=true := by decide +kernel
private theorem last : against8 (((changes 8).drop 64).drop 64)=true := by decide +kernel

private theorem eight : pairTest 8 8=true := by
 change against8 (changes 8)=true
 have add (s : List (Code × Code)) (h : against8 (s.take 64)=true)
     (k : against8 (s.drop 64)=true) : against8 s=true := by
   unfold against8 at *
   rw [←List.take_append_drop 64 s,List.all_append,h,k]; rfl
 exact add _ first (add _ middle last)

private theorem smaller : pairTest 5 8 && pairTest 6 8 && pairTest 7 8 := by decide +kernel

theorem group8 : smallTest 3=true := by
 have h := smaller
 simp only [Bool.and_eq_true] at h
 apply List.all_eq_true.mpr
 intro i e
 have := List.mem_range.mp e
 match i with
 | 0 => exact h.1.1
 | 1 => exact h.1.2
 | 2 => exact h.2
 | 3 => exact eight
 | _+4 => omega

theorem marks5 : detects 5 9 && detects 5 10 && detects 5 11 && detects 5 12 := by decide +kernel
theorem marks6 : detects 6 9 && detects 6 10 && detects 6 11 := by decide +kernel
theorem marks7 : detects 7 9 && detects 7 10 := by decide +kernel
theorem marks8 : detects 8 9=true := by decide +kernel

end Distance.Catalog
