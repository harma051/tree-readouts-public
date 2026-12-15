import WalkAction
namespace Deletion.Play
open Tree

def mapVal (f : Int → Int) : (x : Tree) → Val x → Val x
 | nil,_ => ()
 | node a b,u => (f u.1,mapVal f a u.2.1,mapVal f b u.2.2)

def zipVal (f : Int → Int → Int) : (x : Tree) → Val x → Val x → Val x
 | nil,_,_ => ()
 | node a b,u,v => (f u.1 v.1,zipVal f a u.2.1 v.2.1,zipVal f b u.2.2 v.2.2)

def pickFour (p q r s : Int) : Int := if p=0 ∧ q=0 ∧ r=0 ∧ s=4 then 1 else 0
def startMarks : (x : Tree) → Val x → Val x → Val x → Val x → Val x
 | nil,_,_,_,_ => ()
 | node a b,u,v,w,z =>
   (pickFour u.1 v.1 w.1 z.1,
    startMarks a u.2.1 v.2.1 w.2.1 z.2.1,
    startMarks b u.2.2 v.2.2 w.2.2 z.2.2)

def leaves (x) (parent : Int) :=
 mapVal (fun z => if z=1 then 1 else 0) x (tick x (flat 1 x) parent)
def first (x) (parent : Int) :=
 let v := leaves x parent
 startMarks x v (act x v 1) (act x v 2) (act x v 3)

def pickTwo (p q : Int) : Int := if p=0 ∧ q=2 then 1 else 0
def grow (x) (u : Val x) := zipVal pickTwo x u (act x u 2)

/-- Index zero means the first refinement, directly from leaf data. -/
def marks (x) (parent : Int) : Nat → Val x
 | 0 => first x parent
 | n+1 => grow x (marks x parent n)

theorem valueMap (f x v p) : value x (mapVal f x v) p = f (value x v p) := by
 induction x with
 | nil => exact nomatch p
 | node a b l r => rcases p with _|(_|_) <;> simp only [mapVal,value,l,r]

theorem valueZip (f x u v p) :
 value x (zipVal f x u v) p = f (value x u p) (value x v p) := by
 induction x with
 | nil => exact nomatch p
 | node a b l r => rcases p with _|(_|_) <;> simp only [zipVal,value,l,r]

theorem valueStart (x u v w z p) :
 value x (startMarks x u v w z) p =
 pickFour (value x u p) (value x v p) (value x w p) (value x z p) := by
 induction x with
 | nil => exact nomatch p
 | node a b l r => rcases p with _|(_|_) <;> simp only [startMarks,value,l,r]

variable {x y : Tree} {n : Nat} {p : Pos x} {q : Pos y}

theorem Color.aggregates (h : Color x y (n+1) p q) {u : Val x} {v : Val y}
 (s : ∀ i j, Color x y n i j → value x u i=value y v j) (k) :
 value x (act x u k) p=value y (act y v k) q := by
 obtain ⟨_,f,g,a,b,_,e⟩ := h
 rw [action,action]
 apply reindex f g a b
 intro i
 rw [(e i).1,s i _ (e i).2]

theorem colored (h : Color x y (n+1) p q) :
 value x (marks x 0 n) p=value y (marks y 0 n) q := by
 induction n generalizing p q with
 | zero =>
   have l (i j) (e : Color x y 0 i j) : value x (leaves x 0) i=value y (leaves y 0) j := by
     have u : walk x i i=walk y j j := e
     rw [leaves,leaves,valueMap,valueMap,←degree,←degree,u]
   rw [marks,marks,first,first,valueStart,valueStart,l _ _ h.1,
     h.aggregates l 1,h.aggregates l 2,h.aggregates l 3]
 | succ n ih =>
   rw [marks,marks,grow,grow,valueZip,valueZip,ih h.1,h.aggregates (fun _ _ e => ih e) 2]

def tally (x) (v : Val x) := dot x v (flat 1 x)

theorem equalTotals (h : SameColors (n+1) x y) :
 tally x (marks x 0 n)=tally y (marks y 0 n) := by
 obtain ⟨f,g,a,b,c⟩ := h
 rw [tally,tally,totals,totals]
 apply reindex f g a b
 intro p; rw [flatValue,flatValue,colored (c p)]

#print axioms equalTotals
end Deletion.Play
