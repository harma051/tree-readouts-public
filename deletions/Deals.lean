import Shuffle
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}

/-- At the cost of an entire exchange a single branch is still
    determined by its label. One entry is used by its root. -/
theorem shortTwig (e : T.tone true (n+1) x=U.tone true (n+1) z)
 (small : T.size x≤price (n+1)) (i) : T.twig i x=U.twig i z := by
 induction i generalizing x z with
 | zero => rfl
 | succ i ih =>
   have p : (T.bundle true (n+1) x).Perm (U.bundle true (n+1) z) := by
     apply Classical.byContradiction
     intro bad
     have gap := toneSeparate (toneCharge T U n) e bad
     have h := gap.change (T.trimTone (full:=true) _ _) (U.trimTone (full:=true) _ _)
     rw [e] at h
     obtain ⟨f,g⟩ := h.strip
     have := hitBound f (T.woods true (n+1) (T.kids x))
     have := T.trimToneLen (full:=true) (n+1) x
     omega
   have q := (T.trimTone (full:=true) _ _).symm.trans (p.trans (U.trimTone (full:=true) _ _))
   rw [e,List.perm_cons] at q
   have m := toneImmediate (T.kidsBand rfl) (U.kidsBand (toneE e).symm) q
   rw [twig,twig]
   exact bagEq.mpr (mapped m _ _ (fun v a _ _ g => ih g (Nat.le_trans (Nat.le_of_lt (T.smaller a)) small)))

/-- Both sides have minimum cost, with no pair of branch inventories
    canceling. Only the bottom step needs the common exterior. -/
structure Deal (T : Tree V) (U : Tree W) (n k : Nat) (l : List V) (r : List W) : Prop where
 left : T.band l k
 right : U.band r k
 same : (T.woods true n l).Perm (U.woods true n r)
 many : 2≤l.length
 no : ∀ x∈l, ∀ z∈r, ¬(T.bundle true n x).Perm (U.bundle true n z)
 size : (T.woods true n l).length=price (n+1)
 base : n=0 → ∃ c, T.field false k c l ∧ U.field false k c r ∧ T.Exterior U true l r

namespace Deal

theorem first (H : Deal T U 0 k l r) (i) :
 Pairing [Crown.A i,Crown.B i] [Crown.C i,Crown.C i] (l.map (T.twig i)) (r.map (U.twig i)) := by
 obtain ⟨c,a,b,ext⟩ := H.base rfl
 have p := H.same.map Prod.fst
 change ((l.flatMap (T.seeds true)).map Prod.fst).Perm ((r.flatMap (U.seeds true)).map Prod.fst) at p
 rw [T.forgetSeeds,U.forgetSeeds] at p
 have h : (T.blockRows l).length=18 := by
   rw [←T.forgetSeeds (full:=true),List.length_map]
   exact H.size
 apply seedForm a b p H.many _ h i
 intro x j y t q
 obtain ⟨s,w⟩ := extract j
 have u := (w.flatMap_right T.stripRows).length_eq
 rw [List.flatMap_cons,List.length_append,stripRows,List.length_map] at u
 unfold blockRows at h
 have small : T.size x<19 := by unfold Tree.size; omega
 exact H.no x j y t (liftStrip small ((a _ j).1.trans (b _ t).1.symm) (ext x j y t q) q)

theorem pair (H : Deal T U (n+1) k l r) :
 l.length=2 ∧ r.length=2 ∧
 ∀ a∈l, ∀ b∈r, T.tone true (n+1) a=U.tone true (n+1) b ∧
   T.size a=2*price (n+1)+1 := by
 have m := toneImmediate H.left H.right H.same
 have len := m.length_eq
 simp only [List.length_map] at len
 have many := H.many
 obtain ⟨v,p⟩ := List.exists_mem_of_ne_nil l (by intro h; simp [h] at many)
 have cost (u) (i : u∈l) := (tightExchange H.left H.right H.same H.no u i).2 (Nat.le_of_eq H.size)
 have a := (cost _ p).1
 refine ⟨a,by omega,?_⟩
 intro u i b j
 obtain ⟨z,t,h⟩ := List.mem_map.mp (m.mem_iff.mpr (List.mem_map.mpr ⟨_,j,rfl⟩))
 have w := cost u i
 have g := w.2.1
 rw [price] at g
 exact ⟨(w.2.2 z t).symm.trans h,by omega⟩

theorem grid (H : Deal T U (n+1) k [x,y] [z,w]) :
 ∃ G : Grid T U (T.tone true (n+1)) (U.tone true (n+1)) x y z w,
   G.Linked ∧ G.flip.Linked := by
 have s := H.pair.2.2
 have a := s x (by simp) z (by simp)
 obtain ⟨P,_,_,left,right⟩ := makePool (toneFrame T U true n)
   (a:=x) (b:=z) (d:=price (n+1)) (by simp) (by simp) H.left H.right H.same
   (fun a i b j => (s a i b j).1)
   (fun a i b j => toneSeparate (toneCharge T U n) (s a i b j).1 (H.no _ i _ j))
 have roots := P.roots
 rw [left,right] at roots
 simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,frontRow,←List.map_append] at roots
 obtain ⟨l,r,b,d,p,q,e,f⟩ := divideMapped (s:=T.kids x) (t:=T.kids y) (f:=T.tone true (n+1))
   (l:=(U.kids z).map (U.tone true (n+1)))
   (r:=(U.kids w).map (U.tone true (n+1))) (by rw [←List.map_append]; exact roots.symm)
 let G : Grid T U (T.tone true (n+1)) (U.tone true (n+1)) x y z w := ⟨l,r,b,d,p,q,e,f⟩
 have pos : 0<price (n+1) := by rw [price]; omega
 have size : U.size z-1=2*price (n+1) := by rw [←toneSize a.1,a.2]; omega
 have no (t) (u : t∈T.frontRow (T.tone true (n+1)) x)
     (v : t∈T.frontRow (T.tone true (n+1)) y)
     (i : t∈U.frontRow (U.tone true (n+1)) z)
     (j : t∈U.frontRow (U.tone true (n+1)) w) : False := by
   apply P.noShared x (by simp) rfl rfl size t
   · rw [left]; simp [u,v]
   · rw [right]; simp [i,j]
 have h := P.twoMeet pos (a:=x) (by simp) (.refl [z,w])
 have j := P.twoMeet pos (a:=x) (by simp) (.swap w z [])
 rw [left,right] at h j
 exact ⟨G,⟨h,no⟩,⟨j,fun t a b e f => no t a b f e⟩⟩
end Deal
end
end Distance.Tree
