import ReadFrame
namespace Distance.Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {n : Nat}

theorem limitedRate (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1) (n : Nat)
 (global : (T.nodes.map (T.shade n)).Perm (U.nodes.map (U.shade n))) :
 Rate T U n (quota wide n) := by
 induction n with
 | zero => exact usualRate (inductionBound T U 0)
 | succ n ih =>
   have rate : Rate T U n (quota wide n) := ih (previous global)
   intro k l r hl hr lo len many common no j
   rw [T.cost l j (n+1),quota]
   refine boundedCost (shadeFrame T U n) wide (quotaMin wide n) cap global hl hr lo len many common ?_
   intro x i y h
   have e := common x i y h
   have a : T.band [x] (T.ecc x) := by simp [band]
   have b : U.band [y] (T.ecc x) := by simp [band,equalE e]
   have bad : ¬(T.forest (n+1) [x]).Perm (U.forest (n+1) [y]) := by
     rw [T.oneForest,U.oneForest]
     exact no x i y h
   have g := boost rate a b (by simp [e]) (by simp [e]) bad
   rw [T.oneForest,U.oneForest] at g
   exact g

theorem quotaCapacity (wide : Bool) (n : Nat) : quota wide n≤2^(2*n+3) := by
 rw [Nat.pow_add,Nat.pow_mul]
 change quota wide n≤4^n*8
 have := quotaFormula wide n
 cases wide <;> simp at this <;> omega

/-- The degree hypothesis is only needed on the first tree. -/
theorem cappedEC (wide : Bool) (small : T.nodes.length<quota wide n)
 (cap : ∀ v, T.deg v≤slots wide+1) (c : T.Alike U n) : T.Isomorphic U := by
 obtain ⟨m,z⟩ := c
 have all := (m.maps T.once U.once (by simp [T.all,U.all])).map (U.shade n)
 rw [List.map_map,show U.shade n ∘ m.f=T.shade n from funext fun x => (record (z x)).symm] at all
 exact fromRate (limitedRate wide cap n all) small (quotaCapacity wide n) m (fun x => record (z x))

theorem cappedThreshold (wide : Bool) (n N : Nat) (pos : 1≤n) :
 (∃ (V W : Type) (T : Tree V) (U : Tree W),
 T.nodes.length≤N ∧ U.nodes.length≤N ∧
 (∀ v, T.deg v≤slots wide+1) ∧ (∀ w, U.deg w≤slots wide+1) ∧
 T.Alike U n ∧ ¬T.Isomorphic U) ↔ quota wide n≤N := by
 constructor
 · rintro ⟨V,W,T,U,h,_,cap,_,c,ne⟩
   exact Nat.le_trans (Nat.le_of_not_gt (fun lt => ne (cappedEC wide lt cap c))) h
 · intro h
   obtain ⟨V,W,T,U,a,b,t,u,c,_,ne⟩ := Piece.cappedWitness wide n pos
   exact ⟨V,W,T,U,a ▸ h,b ▸ h,t,u,c,ne⟩

#print axioms cappedEC
#print axioms cappedThreshold
end Distance.Tree
