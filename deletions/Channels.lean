import Layers
namespace Deletion.Messages
open Collective Collective.Group Signal Hierarchy Expansion

def cell (a b : Bool) := layout (if a then B else A) b
def component (x y : Tree) (a b : Bool) := fill x y (cell a b)

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem thirdOrder :
 (exactTerms 3 (cell false true) ++ exactTerms 3 (cell true false)).Perm
 (exactTerms 3 (cell true true) ++ exactTerms 3 (cell false false)) := by
 apply List.isPerm_iff.mp
 decide +kernel

def testBoth (w z : Threshold.V) :=
 residue w z (exactTerms 2 (cell true false)) ≠ residue w z (exactTerms 2 (cell false false)) ∧
 residue w z (exactTerms 3 (cell false true)) ≠ residue w z (exactTerms 3 (cell false false))

instance (w z) : Decidable (testBoth w z) := by unfold testBoth; infer_instance

theorem both (w z) (hw : sign w) (hz : ok z) : testBoth w z := by
 rcases hw with rfl|rfl <;> rcases hz with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

variable {q : Nat} {x y : Tree} {i : Int}
def big (x y : Tree) (q : Nat) :=
 test (gap (2*q) (component x y true false) (component x y false false))
def fine (x y : Tree) (q : Nat) :=
 test (gap (3*q) (component x y false true) (component x y false false))

theorem coarseEq (a b c d) :
 (onlyLow 2 (cell a b)).Perm (onlyLow 2 (cell c d)) :=
 (singles _ _).trans (singles _ _).symm

theorem fineEq (a : Bool) :
 (onlyLow 3 (cell a true)).Perm (onlyLow 3 (cell a false)) :=
 (pairs _).symm

theorem nonzero (g : Good q x y i) (h : 0<q) :
 big x y q ≠ 0 ∧ fine x y q ≠ 0 := by
 have w : sign (reduce (atZero y)) := by rw [g.right]; exact signOf _ g.scalar
 have e := both _ _ w g.live
 exact ⟨different g.small h (coarseEq _ _ _ _) e.1,different g.small h (fineEq _) e.2⟩

theorem invariant (p : Agree q x y) (h : 0<q) (a) :
 test (gap (3*q) (component x y a true) (component x y a false)) = fine x y q := by
 cases a
 · rfl
 unfold fine component
 rw [value p h (fineEq true),value p h (fineEq false)]
 have e := congrArg (point (3*q)) (rearrange (x:=x) (y:=y) thirdOrder)
 rw [totalAppend,totalAppend,pointPlus,pointPlus] at e
 omega

def sq (i : Int) := i*i
def power (i : Int) := sq (sq (sq (sq i))) * (18432*18432*18432*18432)

theorem powerNZ (g : Good q x y i) : power i≠0 := by
 have h : i≠0 := by intro e; have u := g.scalar; rw [e] at u; revert u; decide
 unfold power sq
 repeat' first | assumption | apply Int.mul_ne_zero | decide

theorem scaleCell (g : Good q x y i) (a b) :
 atZero (component x y a b)=mul (power i) unitV := by
 have e (u : Triple) (j : Int) : bil (mul j u) (mul j u) = mul (sq j) (bil u u) :=
   mulBil _ _ _ _
 have c :
   let r := bil unitV unitV
   let s := bil r r
   let t := bil s s
   bil t t = mul (18432*18432*18432*18432) unitV := by decide +kernel
 cases a <;> cases b <;>
   simp only [component,cell,if_true,Bool.false_eq_true,if_false,layout,four,p0,p1,p2,p3,p4,p5,
     fill,zeroNode,g.left,g.right,e] <;> rw [c,mulMul] <;> rfl

theorem cellSize (h : vertices x=vertices y) (a b) :
 vertices (component x y a b)+1=16*(vertices x+1) := by
 cases a <;> cases b <;>
   simp only [component,cell,if_true,Bool.false_eq_true,if_false,layout,four,p0,p1,p2,p3,p4,p5,
     fill,vertices] <;> omega

#print axioms invariant
#print axioms nonzero
end Deletion.Messages
