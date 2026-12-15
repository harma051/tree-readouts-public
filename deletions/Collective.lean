import Expansion
namespace Deletion.Collective
open Expansion Shape
open Threshold hiding B

inductive Group where
 | A | B | C
 deriving DecidableEq, Repr
open Group

def four (x y z w : Shape) := branch (branch x y) (branch z w)
def p0 := four zero zero zero zero
def p1 := four zero zero zero ink
def p2 := four zero zero ink ink
def p3 := four zero ink zero ink
def p4 := four zero ink ink ink
def p5 := four ink ink ink ink

def layout : Group → Bool → Shape
 | A,false => four p0 p3 p4 p4
 | A,true  => four p1 p1 p3 p5
 | B,false => four p0 p4 p2 p4
 | B,true  => four p1 p2 p1 p5
 | C,false => four p0 p4 p3 p4
 | C,true  => four p1 p3 p1 p5

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem pairs (i : Group) :
 (onlyLow 3 (layout i false)).Perm (onlyLow 3 (layout i true)) := by
 apply List.isPerm_iff.mp
 cases i <;> decide +kernel

theorem singles (i : Group) (b : Bool) :
 (onlyLow 2 (layout i b)).Perm (onlyLow 2 (layout A false)) := by
 apply List.isPerm_iff.mp
 cases i <;> cases b <;> decide +kernel

def tests : List V := [h,k,l,sub (0,0,0) k,sub (0,0,0) l,
 sub k (sub (0,0,0) k),sub l (sub (0,0,0) l),
 sub (sub (0,0,0) k) k,sub (sub (0,0,0) l) l]

def independent (f : Nat → Group → Bool → Nat) : Bool :=
 f 2 A false != f 2 B false && f 2 B false != f 2 C false && f 2 A false != f 2 C false &&
 f 2 A false == f 2 A true && f 2 B false == f 2 B true && f 2 C false == f 2 C true &&
 f 3 A false != f 3 A true && f 3 B false != f 3 B true && f 3 C false != f 3 C true

def goodScores (z : V) := independent fun n i b => score v z n (layout i b)

theorem checks : tests.all goodScores = true := by decide +kernel

theorem leadTest (q : Nat) : lead q ∈ tests := by
 by_cases e : q<2
 · have u : lead q=h := by rw [lead,dif_pos e]
   rw [u]; exact List.mem_cons_self
 have a := classify q (by omega)
 unfold dir at a
 split at a <;> rcases a with a|a|a|a <;> rw [a] <;> decide +kernel

theorem groupScore (f : Nat → Group → Bool → Nat) (ok : independent f = true)
 (i j : Group) (b c : Bool) (ne : i≠j) : f 2 i b ≠ f 2 j c := by
 simp only [independent,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨ab,bc⟩,ac⟩,u⟩,w⟩,r⟩,_⟩,_⟩,_⟩ := ok
 have eq (g : Group) (d : Bool) : f 2 g d = f 2 g false := by
   cases d
   · rfl
   · cases g <;> exact Eq.symm (by assumption)
 rw [eq i b,eq j c]
 cases i <;> cases j <;> first | contradiction | assumption | exact Ne.symm (by assumption)

theorem bitScore (f : Nat → Group → Bool → Nat) (ok : independent f = true)
 (i : Group) : f 3 i false ≠ f 3 i true := by
 simp only [independent,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
 cases i
 · exact ok.1.1.2
 · exact ok.1.2
 · exact ok.2

def tree (q : Nat) (i : Group) (b : Bool) :=
 fill (family q false) (family q true) (layout i b)

theorem groups (q : Nat) (hq : 0<q) {i j : Group} (e : i≠j) (b c) :
 Hierarchy.FirstAt (2*q) (tree q i b) (tree q j c) :=
 familyLift q hq ((singles i b).trans (singles j c).symm)
   (groupScore (fun n g d => score v (lead q) n (layout g d)) (List.all_eq_true.mp checks _ (leadTest q)) i j b c e)

theorem bits (q : Nat) (hq : 0<q) (i : Group) :
 Hierarchy.FirstAt (3*q) (tree q i false) (tree q i true) :=
 familyLift q hq (pairs i)
   (bitScore (fun n g d => score v (lead q) n (layout g d)) (List.all_eq_true.mp checks _ (leadTest q)) i)

theorem order (q : Nat) (hq : 0<q) (i : Group) (b : Bool) :
 vertices (tree q i b)+1 = 16*(vertices (family q false)+1) := by
 have e := equalOrder q hq
 cases i <;> cases b <;>
   simp only [tree,layout,four,p0,p1,p2,p3,p4,p5,fill,vertices] <;> omega

/-- A four-block count invariant rules out a permutation of the
    four existing quarters, even allowing any changes of order within them. -/
def quarters : Shape → List Nat
 | .branch (.branch a b) (.branch c d) => [degree a,degree b,degree c,degree d]
 | _ => []

theorem differentQuarters (i : Group) :
 ¬ (quarters (layout i false)).Perm (quarters (layout i true)) := by
 intro p
 have e := List.isPerm_iff.mpr p
 cases i <;> revert e <;> decide +kernel

#print axioms groups
#print axioms bits
#print axioms order
#print axioms differentQuarters
end Deletion.Collective
