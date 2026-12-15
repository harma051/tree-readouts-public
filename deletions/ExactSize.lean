import PaddingColors
namespace Distance.Tree
def SingleCenter {V : Type} (T : Tree V) := ∃ a, T.top a ∧ ∀ b, T.top b → b=a
end Distance.Tree

namespace Distance.Piece
open Tree
variable {P Q R S H : Piece} {n k : Nat}

/-- A marked child of the unique center is visible by round n+1.
    Children have positive depth, so the center needs no degree correction. -/
theorem rootConflict (p : P.Sound) (q : Q.Sound) (r : R.Sound) (s : S.Sound)
 (a : P.Tall k) (b : Q.Tall k) (c : R.Tall k) (d : S.Tall k)
 (l : (P.mix Q 2).one (n+1)) (f : (R.mix S 2).noneGood (n+1)) :
 ¬(rooted (p.forest q)).Same (rooted (r.forest s)) (n+1) := by
 rintro ⟨m,z⟩
 obtain ⟨x,⟨g,h⟩,_⟩ := l
 have eq := (z (some x)).radius
 rw [rootEcc p q a b,rootEcc r s c d] at eq
 have left : (P.box Q).ht (some x)=1 := congrArg Nat.succ g
 have t := rootRead p q r s a b c d n _ _ (z (some x)) (by omega)
   (((P.mix Q 2).redPlant _ _).mpr h)
 generalize m.f (some x)=y at t eq
 cases y with
 | none => change _=0+_ at eq; omega
 | some y =>
   change _=(R.mix S 2).ht y+1+_ at eq
   exact f y ⟨by omega,((R.mix S 2).redPlant _ _).mp t⟩

theorem paddedMark (l : (P.mix Q 2).one n) (h : H.noneGood n) :
 (P.mix (Q.mix H 2) 2).one n := by
 obtain ⟨x,g,a⟩ := l
 refine ⟨(regroup P Q H).f (.inl x),?_,?_⟩
 · have u := regroupC P Q H n (.inl x)
   exact ⟨u.depth.symm.trans g.1,u.redImp ((redLeft _ _ (by decide) _ _).mpr g.2)⟩
 · rintro (y|y|y) b
   · have e := a (.inl y) ((goodL _ _ (by decide) _ _).mpr ((goodL _ _ (by decide) _ _).mp b))
     subst x; rfl
   · have e := a (.inr y) ((goodR _ _ (by decide) _ _).mpr
       ((goodL _ _ (by decide) _ _).mp ((goodR _ _ (by decide) _ _).mp b)))
     subst x; rfl
   · exact False.elim (h _ ((goodR _ _ (by decide) _ _).mp ((goodR _ _ (by decide) _ _).mp b)))

theorem paddedNone (l : (P.mix Q 2).noneGood n) (h : H.noneGood n) :
 (P.mix (Q.mix H 2) 2).noneGood n := by
 have a : P.noneGood n := fun x g => l (.inl x) ((goodL _ _ (by decide) _ _).mpr g)
 have b : Q.noneGood n := fun x g => l (.inr x) ((goodR _ _ (by decide) _ _).mpr g)
 exact a.mix (b.mix h (by decide)) (by decide)

theorem addCenter (p : P.Sound) (q : Q.Sound) (r : R.Sound) (s : S.Sound)
 (a : P.Tall k) (b : Q.Tall k) (c : R.Tall k) (d : S.Tall k)
 (e : (P.mix Q 2).Fits (R.mix S 2) n)
 (l : (P.mix Q 2).one (n+1)) (z : (R.mix S 2).noneGood (n+1))
 (h : H.Sound) (flat : ∀ x, H.ht x=0) (noneH : H.noneGood (n+1)) :
 let T := rooted (p.forest (q.forest h))
 let U := rooted (r.forest (s.forest h))
 T.Alike U n ∧ ¬T.Same U (n+1) ∧ T.Retains U (n+1) (H.nodes.length+1) := by
 have i := rootConvert p (q.forest h) r (s.forest h) a (b.addDust flat) c (d.addDust flat)
 obtain ⟨m,w⟩ := (paddedFits H e).plant
 refine ⟨⟨m,fun x => (i _ _ _).mpr (w x)⟩,
   rootConflict p (q.forest h) r (s.forest h) a (b.addDust flat) c (d.addDust flat) (paddedMark l noneH)
     (paddedNone z noneH),Option H.V,H.plant.nodes,point P Q H,point R S H,?_,
     pointsOnce _ _ h,pointsOnce _ _ h,fun j _ => ((i _ _ _).mpr (keepPoint e j)).weaken⟩
 · simp [plant]

theorem paddedCenter (p : P.Sound) (q : Q.Sound) (a : P.Tall k) (b : Q.Tall k) :
 (rooted (p.forest q)).SingleCenter := by
 refine ⟨none,fun z => ?_,?_⟩
 · rw [rootEcc p q a b,rootEcc p q a b]
   change 0+(k+1)≤_
   omega
 · rintro (_|z) h
   · rfl
   have e := h none
   rw [rootEcc p q a b,rootEcc p q a b] at e
   change (P.mix Q 2).ht z+1+(k+1)≤0+(k+1) at e
   omega

theorem padded (n m : Nat) :
 ∃ (V W : Type) (T : Tree V) (U : Tree W),
   T.nodes.length=price (n+1)+(m+1) ∧ U.nodes.length=price (n+1)+(m+1) ∧
   T.SingleCenter ∧ U.SingleCenter ∧ T.Alike U (n+1) ∧ ¬T.Same U (n+2) ∧ T.Retains U (n+2) (m+1) := by
 obtain ⟨P,Q,a⟩ := pairs n
 obtain ⟨H,h,u,f,z⟩ := dust m (n+1)
 have p := (a.left.forest a.left).planted
 have q := (a.right.forest a.right).planted
 have r := (a.left.forest a.right).planted
 have w := (a.high.mixed a.deep 2).planted
 have t := addCenter p q r r (a.high.mixed a.high 2).planted (a.deep.mixed a.deep 2).planted
   w w (a.agree.arrange 2) a.more.oneL a.more.noneR h f z
 rw [u] at t
 refine ⟨_,_,_,_,?_,?_,paddedCenter p (q.forest h) (a.high.mixed a.high 2).planted
    ((a.deep.mixed a.deep 2).planted.addDust f),paddedCenter r (r.forest h) w (w.addDust f),t⟩
 · change ((P.box P).box ((Q.box Q).mix H 2)).nodes.length=_
   simp only [box,mix,plant,List.length_cons,List.length_append,List.length_map,a.sizeL,a.sizeR,u,price]
   omega
 · change ((P.box Q).box ((P.box Q).mix H 2)).nodes.length=_
   simp only [box,mix,plant,List.length_cons,List.length_append,List.length_map,a.sizeL,a.sizeR,u,price]
   omega

#print axioms padded
end Distance.Piece
