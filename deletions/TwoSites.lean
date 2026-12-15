import Interior
namespace Distance
namespace Tree
variable {V W : Type}

/-- Match complete return vectors up to length j-1. At j, two equal
    entries in U are displaced by +c and -c in T. -/
def TwoSites (T : Tree V) (U : Tree W) (j : Nat) (c : Int) :=
 ∃ (m : Match V W) (x y : V), x≠y ∧
   (∀ v i, i<j → T.walks v v i=U.walks (m.f v) (m.f v) i) ∧
   U.walks (m.f x) (m.f x) j=U.walks (m.f y) (m.f y) j ∧
   T.walks x x j-U.walks (m.f x) (m.f x) j=c ∧
   T.walks y y j-U.walks (m.f y) (m.f y) j= -c ∧
   ∀ v, v≠x → v≠y → ∀ i<j+2, T.walks v v i=U.walks (m.f v) (m.f v) i
end Tree

namespace Piece
open Tree
variable {P Q : Piece}

theorem Lead.doubleUp {i c} (e : P.Lead Q i c) :
 (P.mix P 2).Lead (Q.mix Q 2) i (c+c) := by
 intro s
 obtain ⟨d,a,b,h,g,p,q⟩ := e s
 refine ⟨d,a+a,b+b,h,?_,p.sum p,q.sum q⟩
 rw [show a+a-(b+b)=(a-b)+(a-b) by omega]
 exact g.twice

theorem Lead.sites {i c} (e : P.Lead Q i c)
 (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (b : (P.mix Q 2).Sound) :
 (tree l r).TwoSites (tree b b) (i+2) c := by
 let j := i+2
 let T := tree l r
 let U := tree b b
 let L := @Sum.inl (P.box P).V (Q.box Q).V none
 let R := @Sum.inr (P.box P).V (Q.box Q).V none
 let X := @Sum.inl (P.box Q).V (P.box Q).V none
 let Y := @Sum.inr (P.box Q).V (P.box Q).V none
 have s (k) : U.walks X X k=U.walks Y Y k :=
   (swapCopies (P.mix Q 2).plant 1).preserves b b X k
 have h := e.compare l r b
 have t := e.doubleUp.diag l r
 have a : ∀ k<j, T.walks L L k=U.walks X X k :=
   fun k u => Int.sub_eq_zero.mp (h.1 k u)
 have w : ∀ k<j, T.walks R R k=U.walks X X k :=
   fun k u => (Int.sub_eq_zero.mp (t.1 k u)).symm.trans (a k u)
 have ay : ∀ k<j, T.walks L L k=U.walks Y Y k := fun k u => (a k u).trans (s k)
 have wy : ∀ k<j, T.walks R R k=U.walks Y Y k := fun k u => (w k u).trans (s k)
 let f : (P.parallel Q 1).V → (P.crossed Q 1).V
   | .inl none => .inl none
   | .inr none => .inr none
   | .inl (some (.inl x)) => .inl (some (.inl x))
   | .inl (some (.inr x)) => .inr (some (.inl x))
   | .inr (some (.inl y)) => .inl (some (.inr y))
   | .inr (some (.inr y)) => .inr (some (.inr y))
 let g : (P.crossed Q 1).V → (P.parallel Q 1).V
   | .inl none => .inl none
   | .inr none => .inr none
   | .inl (some (.inl x)) => .inl (some (.inl x))
   | .inr (some (.inl x)) => .inl (some (.inr x))
   | .inl (some (.inr y)) => .inr (some (.inl y))
   | .inr (some (.inr y)) => .inr (some (.inr y))
 let m : Match (P.parallel Q 1).V (P.crossed Q 1).V :=
   ⟨f,g,by rintro ((_ | (_|_))|(_ | (_|_))) <;> rfl,
     by rintro ((_ | (_|_))|(_ | (_|_))) <;> rfl⟩
 have interior : ∀ v, v≠L → v≠R → ∀ k<j+2, T.walks v v k=U.walks (m.f v) (m.f v) k := by
   rintro ((_ | (x|x))|(_ | (y|y))) u v k z
   · exact False.elim (u rfl)
   · exact (onLeft l r).fst.delay (onLeft b b).fst a k z x
   · exact (onLeft l r).snd.delay (onRight b b).fst ay k z x
   · exact False.elim (v rfl)
   · exact (onRight l r).fst.delay (onLeft b b).snd w k z y
   · exact (onRight l r).snd.delay (onRight b b).snd wy k z y
 unfold Tree.TwoSites
 refine ⟨m,L,R,?_,?_,?_,?_,?_,interior⟩
 · intro E; unfold L R at E; cases E
 · intro v k z
   by_cases d : v=L
   · subst v; exact a k z
   by_cases u : v=R
   · subst v; exact wy k z
   exact interior v d u k (by unfold j; omega)
 · exact s j
 · exact h.2
 · change T.walks R R j-U.walks Y Y j= -c
   have d : T.walks L L j-U.walks X X j=c := h.2
   have u : T.walks L L j-T.walks R R j=c+c := t.2
   rw [←s]; omega

#print axioms Lead.sites
end Piece
end Distance
