import Subdeals
namespace Distance
open Classical Piece
noncomputable section

/-- The two possible unordered lists of root shapes at each depth.
    They can coincide at very shallow truncations. -/
def patternAt : Nat → (i : Nat) → List (Shape i) × List (Shape i)
 | 0,i => ([Crown.A i,Crown.B i],[Crown.C i,Crown.C i])
 | _+1,0 => ([(),()],[(),()])
 | n+1,i+1 =>
   let (P,Q) := patternAt n i
   ([bag (P++P),bag (Q++Q)],[bag (P++Q),bag (P++Q)])

theorem arrangeSquare {D : Type} {P Q a b c d : List D}
 (h : Pairing P Q a d) (g : Pairing P Q b c) :
 Pairing [bag (P++P),bag (Q++Q)] [bag (P++Q),bag (P++Q)]
   [bag (a++b),bag (c++d)] [bag (a++c),bag (b++d)] := by
 have rev : bag (Q++P)=bag (P++Q) := bagEq.mpr List.perm_append_comm
 rcases h with ⟨u,v⟩|⟨u,v⟩ <;> rcases g with ⟨p,q⟩|⟨p,q⟩ <;>
   rw [bagEq.mpr (u.append p),bagEq.mpr (q.append v),bagEq.mpr (u.append q),bagEq.mpr (p.append v)] <;>
   try rw [rev]
 · exact .inl ⟨.refl _,.refl _⟩
 · exact .inr ⟨.refl _,.refl _⟩
 · exact .inr ⟨.refl _,.swap _ _ _⟩
 · exact .inl ⟨.swap _ _ _,.refl _⟩

namespace Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W}

theorem Deal.normal (H : Deal T U n k l r) (i : Nat) :
 Pairing (patternAt n i).1 (patternAt n i).2 (l.map (T.twig i)) (r.map (U.twig i)) := by
 induction n generalizing V W T U k l r i with
 | zero => exact H.first i
 | succ n ih =>
   obtain ⟨x,y,rfl⟩ := pairList H.pair.1
   obtain ⟨z,w,rfl⟩ := pairList H.pair.2.1
   cases i with
   | zero => exact .inl ⟨.refl _,.refl _⟩
   | succ i =>
     obtain ⟨G,e,f⟩ := H.grid
     obtain ⟨a,b⟩ := G.descend H e f
     obtain ⟨p,q⟩ := G.transfer a b i
     rw [List.map_append] at p q
     have j := G.row.map (T.twig i)
     have l := G.row'.map (T.twig i)
     rw [List.map_append] at j l
     simp only [List.map_cons,List.map_nil,twig,bagEq.mpr j,bagEq.mpr l,bagEq.mpr p.symm,bagEq.mpr q.symm]
     exact arrangeSquare (ih a i) (ih b i)

#print axioms Deal.normal
end Tree
end
end Distance
