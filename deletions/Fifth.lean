import Mixed
namespace Deletion.Mixed
open Expansion Messages Signal Hierarchy Threshold Tree

/-- Correlation is the difference between parallel and crossed matching. -/
theorem parallel {a b c d} (ha : Finite a) (hb : Finite b) (_hc : Finite c) (_hd : Finite d) :
 diff (join a d) (join b c) =
 diff (join a (mixed a b c d)) (join (diff b a) (diff c a)) := by
 have plusR {u} (hu : Finite u) (v w) : join u (add v w) = add (join u v) (join u w) := by
   funext f; exact hu.sum _ _
 have dl (x y z : Func) : join (diff x y) z=diff (join x z) (join y z) := rfl
 rw [mixed,distribute ha,plusR ha,plusR ha,dl,distribute hb,distribute ha,commute hb ha]
 funext f; simp only [diff,add]; omega

def arrangement (x y : Tree) (b : Bool) :=
 node (component x y false b) (component x y true (!b))
def pulse (w z : V) (n : Nat) (b c : Bool) :=
 sub (atDegree w z n (cell b c)) (atDegree w z n (cell false false))
def fifth (w z : V) :=
 sub (B v (joint w z)) (B (pulse w z 3 false true) (pulse w z 2 true false))

variable {q : Nat} {x y : Tree} {i : Int}

set_option maxRecDepth 16000
theorem collect {a b c d : Func} (ha : Finite a) (hb : Finite b) (hc : Finite c) (hd : Finite d)
 (u : Starts (diff b a) (3*q)) (t : Starts (diff c a) (2*q))
 (lo : Starts (mixed a b c d) (5*q)) {w z : V}
 (s : reduce (coeff a 0)=v)
 (m : reduce (coeff (mixed a b c d) (5*q)) = joint w z)
 (e1 : reduce (coeff (diff b a) (3*q)) = pulse w z 3 false true)
 (e2 : reduce (coeff (diff c a) (2*q)) = pulse w z 2 true false) :
 Starts (diff (join a d) (join b c)) (5*q) ∧ reduce (coeff (diff (join a d) (join b c)) (5*q)) =
 fifth w z := by
 have hu : Finite (mixed a b c d) := .minus (.plus ha hd) (.plus hb hc)
 rw [parallel ha hb hc hd]
 have first := (base a).prod lo
 have second := u.prod t
 have l := coeffJoin ha hu (base _) lo
 have r := coeffJoin (hb.minus ha) (hc.minus ha) u t
 rw [Nat.zero_add] at first l
 rw [show 3*q+2*q=5*q by omega] at second r
 refine ⟨first.minus second,?_⟩
 unfold fifth
 rw [coeffDiff,l,r,reduceMinus,reduceBil,reduceBil,s,m,e1,e2]

theorem collectTree {a b c d : Tree} {w z : V}
 (u : Agree (3*q) b a) (t : Agree (2*q) c a)
 (lo : Starts (mixed (deck a) (deck b) (deck c) (deck d)) (5*q))
 (s : reduce (atZero a)=v)
 (m : reduce (coeff (mixed (deck a) (deck b) (deck c) (deck d)) (5*q)) = joint w z)
 (e1 : reduce (gap (3*q) b a) = pulse w z 3 false true)
 (e2 : reduce (gap (2*q) c a) = pulse w z 2 true false) :
 Gap (5*q) (node a d) (node b c) (fifth w z) :=
 collect (finite a) (finite b) (finite c) (finite d) u t lo s m e1 e2

theorem jointFormula (p : Agree q x y) (h : 0<q)
 (s : reduce (atZero (component x y false false))=v) :
 Gap (5*q) (arrangement x y false) (arrangement x y true)
   (fifth (reduce (atZero y)) (reduce (gap q x y))) := by
 exact collectTree (a:=component x y false false) (b:=component x y false true)
   (c:=component x y true false) (d:=component x y true true)
   (q:=q) (w:=reduce (atZero y)) (z:=reduce (gap q x y))
   (lowEqual p (fineEq false)) (lowEqual p (coarseEq true false false false))
   (mixedGap p h).1 s (mixedGap p h).2
   (vectorGap p h (fineEq false)) (vectorGap p h (coarseEq true false false false))

theorem plainBase (q) (_h : 0<q) :
 reduce (atZero (component (family q false) (family q true) false false)) = v := by
 have a : reduce (atZero (family q false))=v := fixed q false
 have b : reduce (atZero (family q true))=v := fixed q true
 simp only [component,cell,Bool.false_eq_true,if_false,Collective.layout,Collective.four,
   Collective.p0,Collective.p3,Collective.p4,fill,zeroNode,reduceBil,a,b,initial.1]

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem testPlain : Collective.tests.all (fun z => decide ((fifth v z).1 ≠ 0)) = true := by
 decide +kernel

theorem five (q) (h : 0<q) :
 FirstAt (5*q) (arrangement (family q false) (family q true) false)
   (arrangement (family q false) (family q true) true) := by
 obtain ⟨p,r⟩ := inductiveBound h
 apply (jointFormula p h (plainBase q h)).separates
 have z := of_decide_eq_true (List.all_eq_true.mp testPlain _ (Collective.leadTest q))
 rw [←r] at z
 rw [show reduce (atZero (family q true))=v from fixed q true]; exact z
#print axioms five
end Deletion.Mixed
