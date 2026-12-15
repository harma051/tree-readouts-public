import Narrow
namespace Distance.Piece
open Tree
variable {P Q : Piece}

theorem basicLinked (p : P.Sound) (q : Q.Sound) : (P.linked Q).Basic :=
 p.planted.basicMix q.planted (k:=1) (by decide) (fun _ => tight P) (fun _ => tight Q)

/-- The same two trees witness the upper bound under both starts. -/
theorem cappedWitness (wide : Bool) (r : Nat) (hr : 1≤r) :
 ∃ (V W : Type) (T : Tree V) (U : Tree W),
 T.nodes.length=quota wide r ∧ U.nodes.length=quota wide r ∧
 (∀ x, T.deg x≤slots wide+1) ∧ (∀ y, U.deg y≤slots wide+1) ∧
 T.Alike U r ∧ T.Same U r ∧ ¬T.Isomorphic U := by
 cases r with
 | zero => omega
 | succ n =>
   obtain ⟨P,Q,a⟩ := narrowExists wide n
   have l := sideSound wide a.left a.left
   have r := sideSound wide a.right a.right
   have s := sideSound wide a.left a.right
   have t := sideSound wide a.right a.left
   have h := fitsIff l r s t (sideTall wide a.high a.high) (sideTall wide a.deep a.deep)
     (sideTall wide a.high a.deep) (sideTall wide a.deep a.high)
   have e := (h (n+1)).mpr (a.agree.plant.rectangle (armFits wide a.agree) 1)
   refine ⟨_,_,tree l r,tree s t,(a.sizes 1).1,(a.sizes 1).2,
     capped l r (sideCap a.capL a.capL) (sideCap a.capR a.capR),
     capped s t (sideCap a.capL a.capR) (sideCap a.capR a.capL),e,?_,?_⟩
   · obtain ⟨m,z⟩ := e
     exact ⟨m,fun x => (z x).weaken⟩
   · intro iso
     apply rectangleDistinct (distinctPlant a.diff) (armDiff wide a.diff) (by decide : 1≤1)
     exact topMatch (basicLinked l r) (basicLinked s t) ((h _).mp (preserved iso _))

#print axioms cappedWitness
end Distance.Piece
