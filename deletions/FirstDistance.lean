import AtDistance
import Eighteen
namespace Distance.Examples
open Piece Tree

/-- At uniform round one the cost per extra edge can fail. -/
def offset := tree tailOK (edgeOK.forest tailOK)

theorem offsetWitness :
 ∃ x y, offset.d x y=3 ∧ offset.Color offset 1 x y ∧ ¬offset.Color offset 2 x y ∧
   ¬offset.Orbit x y ∧ ¬offset.EC offset 1 x y := by
 let x : (tail.linked (stick.mix tail 2)).V := .inl (some none)
 let y : (tail.linked (stick.mix tail 2)).V := .inr (some (.inl none))
 have h : offset.rowCode x=offset.rowCode y := by decide +kernel
 have z : offset.detail x≠offset.detail y := by decide +kernel
 obtain ⟨f,g,a,b⟩ := assign x y (sortedPerm h) offset.once offset.once
 have p : offset.Color offset 1 x y :=
   ⟨trivial,⟨f,g,fun v => (a _ (offset.all v)).2.1,fun v => (b _ (offset.all v)).2.1⟩,
     fun v => ⟨(a _ (offset.all v)).2.2,trivial⟩⟩
 have no : ¬offset.Color offset 2 x y := fun e => z e.details
 have ne : ¬offset.Orbit x y := fun e => no (e.equal 2)
 refine ⟨x,y,rfl,p,no,ne,?_⟩
 intro e
 have := spaceEC e ne
 exact absurd this (by decide +kernel)

theorem shortException :
 ∃ (V : Type) (T : Tree V) (x y : V), T.nodes.length=10 ∧ T.d x y=3 ∧
   T.Color T 1 x y ∧ ¬T.Color T 2 x y ∧ ¬T.Orbit x y ∧ ¬T.EC T 1 x y := by
 obtain ⟨x,y,h⟩ := offsetWitness
 exact ⟨_,offset,x,y,rfl,h⟩

#print axioms shortException
end Distance.Examples
