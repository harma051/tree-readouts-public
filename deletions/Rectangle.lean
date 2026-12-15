import Shapes
namespace Distance.Piece
variable {P Q R S : Piece} {n k : Nat}

def rectangle (P Q R S : Piece) (k) := (P.box R).mix (Q.box S) k

/-- Move just the second summand of each box. The two pairs can have
    different sizes, heights and numbers of roots. -/
theorem Fits.rectangle (h : P.Fits Q n) (e : R.Fits S n) (k) :
 (P.rectangle Q R S k).Fits (P.rectangle Q S R k) (n+1) := by
 have a := (P.fitsSelf n).mix e 2
 have b := (Q.fitsSelf n).mix e.sym 2
 let f : (P.rectangle Q R S k).V → (P.rectangle Q S R k).V
   | .inl none => .inl none
   | .inr none => .inr none
   | .inl (some (.inl x)) => .inl (some (.inl x))
   | .inl (some (.inr x)) => .inr (some (.inr x))
   | .inr (some (.inl y)) => .inr (some (.inl y))
   | .inr (some (.inr y)) => .inl (some (.inr y))
 let g : (P.rectangle Q S R k).V → (P.rectangle Q R S k).V
   | .inl none => .inl none
   | .inr none => .inr none
   | .inl (some (.inl x)) => .inl (some (.inl x))
   | .inl (some (.inr x)) => .inr (some (.inr x))
   | .inr (some (.inl y)) => .inr (some (.inl y))
   | .inr (some (.inr y)) => .inl (some (.inr y))
 refine ⟨⟨f,g,by rintro ((_ | (_|_))|(_ | (_|_))) <;> rfl,
     by rintro ((_ | (_|_))|(_ | (_|_))) <;> rfl⟩,?_⟩
 rintro ((_ | (x|x))|(_ | (y|y)))
 · exact a.up.1.keep b.plant k
 · exact (a.up.2 _ _ ((P.self _ x).keep e 2)).keep b.plant k
 · have v := h.mix (R.fitsSelf n) 2
   exact ((v.up.2 _ _ ((R.self _ x).other h 2)).keep (h.sym.mix (S.fitsSelf n) 2).plant k).trans
     (swap (Q.box R) (P.box S) k _ (.inl (some (.inr x))))
 · exact b.up.1.other a.plant k
 · exact (b.up.2 _ _ ((Q.self _ y).keep e.sym 2)).other a.plant k
 · have v := h.sym.mix (S.fitsSelf n) 2
   exact ((v.up.2 _ _ ((S.self _ y).other h.sym 2)).other (h.mix (R.fitsSelf n) 2).plant k).trans
     (swap (Q.box R) (P.box S) k _ (.inr (some (.inr y))))

theorem boxed (P Q : Piece) (n) : (P.box Q).tops (n+1)=[bag (P.tops n ++ Q.tops n)] := by
 rw [box,plantTops,mixTops _ _ (by decide : 1≤2)]

theorem rectangleDistinct (a : ¬(P.tops n).Perm (Q.tops n)) (b : ¬(R.tops n).Perm (S.tops n))
 (pos : 1≤k) :
 ¬((P.rectangle Q R S k).tops (n+1)).Perm ((P.rectangle Q S R k).tops (n+1)) := by
 rw [rectangle,rectangle,mixTops _ _ pos,mixTops _ _ pos,boxed,boxed,boxed,boxed]
 intro g
 have z := g.mem_iff.mp (by simp : bag (P.tops n ++ R.tops n) ∈ _)
 simp only [List.mem_append,List.mem_singleton] at z
 exact z.elim (fun i => b (peel (bagEq.mp i) (.refl _))) (fun i => a (cancel (bagEq.mp i) (.refl _)))

theorem distinctPlant (a : ¬(P.tops n).Perm (Q.tops n)) :
 ¬(P.plant.tops (n+1)).Perm (Q.plant.tops (n+1)) := by
 rw [plantTops,plantTops]
 intro h
 exact a (bagEq.mp (List.mem_singleton.mp (h.mem_iff.mp List.mem_cons_self)))

theorem shapeOld {P Q : Piece} {x y} (e : P.shape (n+1) x=Q.shape (n+1) y) :
 P.shape n x=Q.shape n y := by
 induction n generalizing x y with
 | zero => rfl
 | succ n ih =>
   rw [shape,shape] at e ⊢
   exact bagEq.mpr (mapped (bagEq.mp e) _ _ (fun _ _ _ _ h => ih h))

theorem distinctNext (a : ¬(P.tops n).Perm (Q.tops n)) :
 ¬(P.tops (n+1)).Perm (Q.tops (n+1)) :=
 fun h => a (mapped h _ _ (fun _ _ _ _ e => shapeOld e))

#print axioms Fits.rectangle
#print axioms rectangleDistinct
end Distance.Piece
