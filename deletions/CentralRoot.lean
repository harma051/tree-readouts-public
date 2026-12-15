import LongArms
namespace Distance.Piece
variable {P Q : Piece} {k n j : Nat}

/-- Close a forest by supplying its missing parent. -/
def rooted (p : P.Sound) : Tree P.plant.V :=
 let s := p.planted
 ⟨_,s.once,s.all,_,s.zero,s.sym,s.tri,internal p,s.split⟩

theorem rootReach (s : P.Sound) (t : Q.Sound) (p : P.Tall k) (q : Q.Tall k)
 (x : (P.box Q).V) :
 ∃ y, (P.box Q).d x y=(P.box Q).ht x+(k+1) ∧
 ∀ z, (P.box Q).d x z≤(P.box Q).ht x+(k+1) := by
 obtain ⟨a,u,h⟩ := p
 obtain ⟨b,v,g⟩ := q
 rcases x with _|(x|x)
 · refine ⟨some (.inl u),by simp [box,plant,mix,h],?_⟩
   rintro (_|z|z) <;> simp only [box,plant,mix,Sum.elim_inl,Sum.elim_inr]
   · omega
   · have := a z; omega
   · have := b z; omega
 · refine ⟨some (.inr v),?_,?_⟩
   · simp [box,plant,mix,g]; omega
   rintro (_|z|z) <;> simp only [box,plant,mix,Sum.elim_inl,Sum.elim_inr]
   · omega
   · have := a z; have := s.bound x z; omega
   · have := b z; omega
 · refine ⟨some (.inl u),?_,?_⟩
   · simp [box,plant,mix,h]; omega
   rintro (_|z|z) <;> simp only [box,plant,mix,Sum.elim_inl,Sum.elim_inr]
   · omega
   · have := a z; omega
   · have := b z; have := t.bound x z; omega

theorem rootEcc (p : P.Sound) (q : Q.Sound) (a : P.Tall k) (b : Q.Tall k) (x) :
 (rooted (p.forest q)).ecc x=(P.box Q).ht x+(k+1) := by
 obtain ⟨y,h,u⟩ := rootReach p q a b x
 obtain ⟨z,g,v⟩ := (rooted (p.forest q)).far x
 exact Nat.le_antisymm (g ▸ u z) (h ▸ v y)

variable {R S : Piece}
theorem rootConvert (p : P.Sound) (q : Q.Sound) (r : R.Sound) (s : S.Sound)
 (a : P.Tall k) (b : Q.Tall k) (c : R.Tall k) (d : S.Tall k) (n x y) :
 (rooted (p.forest q)).EC (rooted (r.forest s)) n x y ↔ (P.box Q).C (R.box S) n x y := by
 induction n generalizing x y with
 | zero => rw [Tree.EC,C,rootEcc p q a b,rootEcc r s c d,Nat.add_right_cancel_iff]
 | succ n ih =>
   rw [Tree.EC,C,ih]
   constructor
   · rintro ⟨h,m,z⟩
     exact ⟨h,m,fun w => ⟨(z w).1,(ih _ _).mp (z w).2⟩⟩
   · rintro ⟨h,m,z⟩
     exact ⟨h,m,fun w => ⟨(z w).1,(ih _ _).mpr (z w).2⟩⟩

/-- Away from the unique center, the first red mark is degree at least three. -/
theorem rootRead (p : P.Sound) (q : Q.Sound) (r : R.Sound) (s : S.Sound)
 (a : P.Tall k) (b : Q.Tall k) (c : R.Tall k) (d : S.Tall k) (n x y)
 (e : (rooted (p.forest q)).Color (rooted (r.forest s)) (n+1) x y)
 (pos : 0<(P.box Q).ht x) (h : (P.box Q).red (n+1) x) : (R.box S).red (n+1) y := by
 have eq {j i u} (g : (rooted (p.forest q)).Color (rooted (r.forest s)) (j+1) i u) :
     (P.box Q).ht i=(R.box S).ht u := by
   have t := g.radius
   rw [rootEcc p q a b,rootEcc r s c d] at t; omega
 induction n generalizing x y with
 | zero =>
   rcases (p.forest q).planted.up x with f|⟨w,l,t⟩
   · exact False.elim ((Nat.ne_of_gt pos) f)
   change (P.box Q).ht w+1=(P.box Q).ht x at t
   obtain ⟨_,m,z⟩ := e
   obtain ⟨i,j,ne,⟨u,f,_⟩,v,g,_⟩ := h
   have inject {i j} (h : i≠j) : m.f i≠m.f j := by
     intro k
     have := congrArg m.g k
     rw [m.left,m.left] at this; contradiction
   have three {i j u : (R.box S).V} (e : i≠j) (f : i≠u) (g : j≠u)
       (aa : (R.box S).d y i=1) (bb : (R.box S).d y j=1) (v : (R.box S).d y u=1) :
       (R.box S).red 1 y := by
     let T := rooted (r.forest s)
     have high (i j) (p : T.d y i=1) (q : T.d y j=1) (ne : i≠j)
         (l : (R.box S).ht i≠(R.box S).ht y+1) :
         (R.box S).ht j=(R.box S).ht y+1 := by
       have m := T.lip y i
       have n := T.lip y j
       have t := rootEcc r s c d
       change ∀ w, T.ecc w=_ at t
       have := t i
       have := t y
       have := t j
       by_cases h : T.ecc j≤T.ecc y
       · exact False.elim (ne (T.downhill _ _ _ p q (by omega) h))
       omega
     by_cases w : (R.box S).ht i=(R.box S).ht y+1
     · by_cases h : (R.box S).ht j=(R.box S).ht y+1
       · exact ⟨i,j,e,⟨aa,w,trivial⟩,bb,h,trivial⟩
       · exact ⟨i,u,f,⟨aa,w,trivial⟩,v,high _ _ bb v g h,trivial⟩
     · exact ⟨j,u,g,⟨bb,high _ _ aa bb e w,trivial⟩,v,high _ _ aa v f w,trivial⟩
   exact three (inject ne)
     (inject (show i≠w by intro a; subst i; omega))
     (inject (show j≠w by intro a; subst j; omega))
     ((z i).1.symm.trans u) ((z j).1.symm.trans v) ((z w).1.symm.trans l)
 | succ n ih =>
   have w := eq e
   obtain ⟨_,m,z⟩ := e
   obtain ⟨i,j,ne,⟨u,f,l⟩,v,g,t⟩ := h
   refine ⟨m.f i,m.f j,?_,⟨(z i).1.symm.trans u,
     (eq (z i).2).symm.trans (by rw [f,w]),ih _ _ (z i).2 (by omega) l⟩,
     (z j).1.symm.trans v,(eq (z j).2).symm.trans (by rw [g,w]),ih _ _ (z j).2 (by omega) t⟩
   intro h
   have := congrArg m.g h
   rw [m.left,m.left] at this; contradiction

end Distance.Piece
