import Diagonals
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}

open Piece

def ShiftsAt (n : Nat) :=
 ∀ {V W : Type} {T : Tree V} {U : Tree W} {l r k}, Shift T U n k l r →
 (T.woods true n l).length<price (n+1)+2^(n+1) →
 ∀ d, (T.woods true n l).length≤d → Swap d (span (n+1)) ((T.woods true n l).length-price (n+1)) (l.map (T.twig d)) (r.map (U.twig d))

-- One layer of a tie. The inputs retain the actual branch inventories.
inductive Block (n : Nat) : (d E : Nat) → Shape d → Shape d → Shape d → Shape d → Prop
 | cross {V : Type} {T : Tree V} {d M k} {a b c e : List V} :
     Shift T T n k a b → Shift T T n k c e →
     (T.woods true n a).length ≤ d → (T.woods true n c).length ≤ d →
     2*((T.woods true n a).length-price (n+1)+((T.woods true n c).length-price (n+1))) ≤ M →
     Block n (d+1) M (bag (a.map (T.twig d)++c.map (T.twig d)))
       (bag (b.map (T.twig d)++e.map (T.twig d)))
       (bag (a.map (T.twig d)++e.map (T.twig d))) (bag (b.map (T.twig d)++c.map (T.twig d)))
 | wrap {d E M a b c e} (s : List (Shape d)) : Block n d E a b c e → E+2≤M →
     Block n (d+1) M (bag (a::s)) (bag (b::s)) (bag (c::s)) (bag (e::s))
 | left {d E a b c e} : Block n d E a b c e → Block n d E b a c e
 | right {d E a b c e} : Block n d E a b c e → Block n d E a b e c

inductive LayerForm (n : Nat) : (d E : Nat) → List (Shape d) → List (Shape d) → Prop
 | pair {d E M a b c e} {l r : List (Shape d)} (s : List (Shape d)) : Block n d E a b c e →
     E≤M → l.Perm (s++[a,b]) → r.Perm (s++[c,e]) → LayerForm n d M l r
 | under {d E M p q} {l r : List (Shape (d+1))} (s : List (Shape (d+1))) : LayerForm n d E p q →
     E+1≤M → l.Perm (bag p :: s) → r.Perm (bag q :: s) → LayerForm n (d+1) M l r

theorem Block.narrow {d M a b c e} (ih : ShiftsAt n) (h : Block n d M a b c e) (w : M<2^(n+2)) :
 Square d (span (n+2)) M a b c e := by
 induction h with
 | cross a b u v t =>
   rw [Nat.pow_succ] at w
   rw [span]
   exact Square.cross (ih a (by omega) _ u) (ih b (by omega) _ v) t
 | wrap s _ g p => exact .wrap s (p (by omega)) (by omega)
 | left _ p => exact (p w).left
 | right _ p => exact (p w).right

theorem LayerForm.narrow {d M a b} (ih : ShiftsAt n) (h : LayerForm n d M a b) (w : M<2^(n+2)) :
 Swap d (span (n+2)) M a b := by
 induction h with
 | pair s g u a b => exact .pair s (g.narrow ih (by omega)) u a b
 | under s _ g a b p => exact .under s (p (by omega)) g a b

namespace Clash
variable (H : Clash T U n x y z w)
include H

theorem cross
 (bal : ((T.kids x++T.kids y).map (T.pouch (n+1))).Perm
   ((U.kids z++U.kids w).map (U.pouch (n+1))))
 (d : Nat) (depth : 2*T.size x≤d+1) :
 Block n (d+1) (2*T.size x-price (n+2))
   (T.twig (d+1) x) (T.twig (d+1) y) (U.twig (d+1) z) (U.twig (d+1) w) := by
 rw [List.map_append (l₁:=U.kids z)] at bal
 obtain ⟨l,r,b,f,p,q,e,g⟩ := divideMapped bal.symm
 let G : Grid T U (T.pouch (n+1)) (U.pouch (n+1)) x y z w := ⟨l,r,b,f,p,q,e,g⟩
 have a := H.diagonal G
 have u : Shift T T n (T.ecc x+1) G.b G.c := H.mirror.diagonal G.flip
 have sum : (T.woods true n G.a).length+(T.woods true n G.b).length+1=T.size x := by
   have v := (G.row.flatMap_right (T.bundle true n)).length_eq
   rw [List.flatMap_append,List.length_append] at v
   exact (congrArg (·+1) v.symm).trans (T.trimToneLen (full:=true) _ _)
 have bound := H.high
 rw [price] at bound
 have ac := a.pay
 have bc := u.pay
 have trans (v : V) (m : v∈T.kids x++T.kids y) (j : W) (o : j∈U.kids z++U.kids w)
     (h : T.pouch (n+1) v=U.pouch (n+1) j) : T.twig d v=U.twig d j := by
   have ht : T.band (T.kids x++T.kids y) (T.ecc x+1) := by
     intro _ i
     rcases List.mem_append.mp i with i|i
     · exact T.kidsBand rfl _ i
     · exact T.kidsBand (toneE H.xy).symm _ i
   have hu : U.band (U.kids z++U.kids w) (T.ecc x+1) := by
     intro _ i
     rcases List.mem_append.mp i with i|i
     · exact U.kidsBand (toneE H.xz).symm _ i
     · exact U.kidsBand (toneE H.xw).symm _ i
   apply pouchTwig h ((ht _ m).trans (hu _ o).symm)
   have := widePrice n
   have t : T.size v<T.size x := by
     rcases List.mem_append.mp m with m|m
     · exact T.smaller m
     · rw [toneSize H.xy];exact T.smaller m
   rw [price]
   omega
 have left := mapped G.col (T.twig d) (U.twig d) (fun _ i _ o h => trans _ (by
   rcases List.mem_append.mp i with i|i
   · exact List.mem_append_left _ (G.row.mem_iff.mpr (List.mem_append_left _ i))
   · exact List.mem_append_right _ (G.row'.mem_iff.mpr (List.mem_append_left _ i)))
   _ (List.mem_append_left _ o) h)
 have right := mapped G.col' (T.twig d) (U.twig d) (fun _ i _ o h => trans _ (by
   rcases List.mem_append.mp i with i|i
   · exact List.mem_append_left _ (G.row.mem_iff.mpr (List.mem_append_right _ i))
   · exact List.mem_append_right _ (G.row'.mem_iff.mpr (List.mem_append_right _ i)))
   _ (List.mem_append_right _ o) h)
 have j := G.row.map (T.twig d)
 have t := (G.row'.trans List.perm_append_comm).map (T.twig d)
 rw [List.map_append] at j t left right
 rw [twig,twig,twig,twig,bagEq.mpr j,bagEq.mpr t,bagEq.mpr left.symm,
   bagEq.mpr (right.symm.trans List.perm_append_comm)]
 rw [price]
 exact Block.cross a u (by omega) (by omega) (by omega)
end Clash
end
end Distance.Tree
