import TenTrace
import NarrowOrbit
namespace Distance.Examples
open Tree Piece

def centralTen := tree (smallStart false).left (smallStart false).right

theorem centralWitness :
 ∃ x y, centralTen.d x y=1 ∧ centralTen.EC centralTen 1 x y ∧ ¬centralTen.Orbit x y := by
 have a := smallStart false
 have p := a.agree.up.1.keep a.agree.sym.plant 1
 have h := Piece.convert a.left a.right a.left a.right a.high a.deep a.high a.deep
 refine ⟨.inl none,.inr none,rfl,
   (h _ _ _).mpr (p.trans (swap startR.plant startL.plant 1 _ (.inl none))),?_⟩
 have z : centralTen.detail (.inl none)≠centralTen.detail (.inr none) := by decide +kernel
 exact fun e => z (e.equal 2).details

theorem twoTen : centralTen.nodes.length=10 ∧ offset.nodes.length=10 ∧
 centralTen.diameter 5 ∧ offset.diameter 7 ∧ ¬centralTen.Isomorphic offset ∧
 (∃ x y, centralTen.d x y=1 ∧ centralTen.EC centralTen 1 x y ∧ ¬centralTen.Orbit x y) ∧
 (∃ x y, offset.d x y=3 ∧ offset.Color offset 1 x y ∧ ¬offset.Orbit x y) := by
 have a : centralTen.diameter 5 := by apply diameterOf <;> decide +kernel
 have b : offset.diameter 7 := by apply diameterOf <;> decide +kernel
 obtain ⟨x,y,d,p,_,q,_⟩ := offsetWitness
 exact ⟨rfl,rfl,a,b,a.different b (by decide),centralWitness,x,y,d,p,q⟩

#print axioms twoTen
end Distance.Examples

namespace Distance.Tree
open Examples
variable {V : Type} {T : Tree V} {x y : V}

theorem exactlyTen (e : T.Color T 1 x y) (no : ¬T.Orbit x y) (h : T.nodes.length=10) :
 (T.d x y=1 ∧ T.Isomorphic centralTen) ∨ (T.d x y=3 ∧ T.Isomorphic offset) := by
 have bound := firstSpace e no
 have pos : T.d x y≠0 := by
   intro p
   obtain rfl := (T.zero x y).mp p
   exact no ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,rfl,fun _ _ => Iff.rfl⟩
 have d : T.d x y=1 ∨ T.d x y=3 := by split at bound <;> omega
 rcases d with d|d
 · obtain ⟨i,j,g,f,n⟩ := centralWitness
   exact .inl ⟨d,tenIso e no h f.weaken n rfl (d.trans g.symm)⟩
 · obtain ⟨i,j,g,f,_,n,_⟩ := offsetWitness
   exact .inr ⟨d,tenIso e no h f n rfl (d.trans g.symm)⟩

theorem tenEC (e : T.EC T 1 x y) (no : ¬T.Orbit x y) (h : T.nodes.length=10) :
 T.d x y=1 ∧ T.Isomorphic centralTen := by
 have bound := spaceEC e no
 change 2*4+1+T.d x y≤T.nodes.length at bound
 exact (exactlyTen e.weaken no h).resolve_right (fun ⟨d,_⟩ => by omega)

#print axioms exactlyTen
#print axioms tenEC
end Distance.Tree
