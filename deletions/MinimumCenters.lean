import TotalVariation
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n : Nat} {x y : V}

theorem centerSub (t : T.top x) (one : ∀ v, T.top v → v=x) : T.sub x=T.nodes := by
 apply List.filter_eq_self.mpr
 intro v _
 obtain ⟨a,p,q⟩ := T.climb x rfl v (t v)
 have z := one a (fun w => by rw [p]; exact t w)
 subst a
 exact (List.mem_filter.mp (T.subMem.mpr q)).2

theorem uniqueCenterMatch (t : T.top x) (one : ∀ v, T.top v → v=x)
 (c : T.Same U (n+1)) : ∃ y, T.Color U (n+2) x y := by
 have p := fullHistogram c
 obtain ⟨m,h⟩ := c
 have e (v) := (h v).radius
 have w := (respectsTop m e x).mp t
 have un : ∀ v, U.top v → v=m.f x := by
   intro v a
   have b := one (m.g v) ((respectsTop m e _).mpr (by rwa [m.right]))
   rw [←b,m.right]
 refine ⟨_,fullColor (topContext p t w (e x) ?_)⟩
 rw [bundle,bundle,centerSub t one,centerSub w un]
 exact p

theorem minimumCentralEdge (c : T.Same U (n+1)) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price (n+1)) (t : T.top x) :
 ∃ y, T.top y ∧ x≠y ∧ T.d x y=1 := by
 apply Classical.byContradiction
 intro no
 have one : ∀ v, T.top v → v=x := by
   intro v a
   apply Classical.byContradiction
   intro b
   exact no ⟨v,a,Ne.symm b,T.centers t a (Ne.symm b)⟩
 obtain ⟨y,k⟩ := uniqueCenterMatch t one c
 exact disjointAtMinimum c ne h x y k

theorem centerClass (t : T.top x)
 (one : ∀ v, T.top v → T.tone true (n+1) v=T.tone true (n+1) x → v=x)
 (w : V) : T.below x w ↔
 clipTone (T.ecc x) n (T.tone true (n+1) w)=T.tone true (n+1) x := by
 constructor
 · exact fun b => T.toneClip b n
 · intro e
   obtain ⟨a,r,s⟩ := T.climb x rfl w (t w)
   rw [←r,T.toneClip s] at e
   have h := one a (fun z => by rw [r]; exact t z) e
   rwa [←h]

/-- A uniquely colored center at round two or later would keep a match. -/
theorem centerMatch (t : T.top x)
 (one : ∀ v, T.top v → T.tone true (n+1) v=T.tone true (n+1) x → v=x)
 (c : T.Same U (n+2)) : ∃ y, T.Color U (n+3) x y := by
 have p := fullHistogram c
 obtain ⟨m,h⟩ := c
 have e (v) := (h v).radius
 have z (v) := toneRecover (full:=true) (h v)
 have w := (respectsTop m e x).mp t
 have un : ∀ v, U.top v → U.tone true (n+1) v=U.tone true (n+1) (m.f x) → v=m.f x := by
   intro v a b
   have k := one (m.g v) ((respectsTop m e _).mpr (by rwa [m.right]))
     (by rw [z,z x,m.right,b])
   rw [←k,m.right]
 have q := m.maps (show (T.sub x).Nodup from T.distinct _ _)
     (show (U.sub (m.f x)).Nodup from U.distinct _ _) (by
       intro v
       rw [T.subMem,U.subMem,centerClass t one,centerClass w un,e,z,z x])
 have u := q.map (U.tone true (n+1))
 rw [List.map_map,show U.tone true (n+1) ∘ m.f=T.tone true (n+1) from
   funext fun v => (z v).symm] at u
 exact ⟨_,fullColor (topContext p t w (e x) u)⟩

theorem twoTops (t : T.top x) (w : T.top y) (ne : x≠y) {z} (u : T.top z) :
 z=x ∨ z=y := by
 by_cases a : z=x
 · exact .inl a
 exact .inr (T.downhill x z y (T.centers t u (Ne.symm a)) (T.centers t w ne) (u _) (w _))

theorem equalSides (t : T.top x) (u : T.top y) (ne : x≠y) :
 T.size x+T.size y=T.nodes.length := by
 have p : (T.sub x ++ T.sub y).Perm T.nodes := by
   apply byMem _ T.once
   · intro z
     obtain ⟨v,h,g⟩ := T.hasTop z
     rw [List.mem_append,T.subMem,T.subMem]
     rcases twoTops t u ne h with rfl|rfl <;> simp [g,T.all]
   · apply List.pairwise_append.mpr
     refine ⟨T.distinct _ _,T.distinct _ _,?_⟩
     intro v i w j e
     subst w
     exact ne (T.uniqueAbove (T.subMem.mp i) (T.subMem.mp j) (Nat.le_antisymm (t _) (u _)))
 rw [←p.length_eq,List.length_append]; rfl

/-- Every minimum witness at r≥2 bisects into two equally colored,
    equally large halves, irrespective of how the witness was constructed. -/
theorem balancedCenters (c : T.Same U (n+2)) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price (n+2)) (t : T.top x) :
 ∃ y, T.top y ∧ T.d x y=1 ∧ T.Color T (n+2) x y ∧ T.size x=T.size y ∧
   2*T.size x=T.nodes.length := by
 obtain ⟨y,u,v,i⟩ := minimumCentralEdge c ne h t
 have s : T.tone true (n+1) x=T.tone true (n+1) y := by
   apply Classical.byContradiction
   intro diff
   have k : ∀ w, T.top w → T.tone true (n+1) w=T.tone true (n+1) x → w=x := by
     intro w a b
     exact (twoTops t u v a).resolve_right (fun g => diff (b.symm.trans (congrArg _ g)))
   obtain ⟨z,b⟩ := centerMatch t k c
   exact disjointAtMinimum c ne h _ _ b
 have := equalSides t u v
 have sz := toneSize s
 exact ⟨_,u,i,fullColor s,sz,by omega⟩

theorem exactSingleCenter (r N : Nat) (hr : 1≤r) :
 (∃ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length=N ∧ U.nodes.length=N ∧
   T.SingleCenter ∧ U.SingleCenter ∧ T.Same U r ∧ ¬T.Isomorphic U) ↔ price r<N := by
 cases r with
 | zero => omega
 | succ n =>
   constructor
   · rintro ⟨V,W,T,U,a,_,⟨x,t,o⟩,_,c,z⟩
     have h := (uniqueCenterMatch t o c)
     obtain ⟨y,e⟩ := h
     have low : ¬T.nodes.length<price (n+1) := fun f => z (uniformBound f c)
     have strict : T.nodes.length≠price (n+1) := fun f => disjointAtMinimum c z f x y e
     omega
   · intro s
     obtain ⟨m,rfl⟩ : ∃ m, N=price (n+1)+(m+1) := ⟨N-price (n+1)-1,by omega⟩
     obtain ⟨V,W,T,U,a,b,t,u,⟨j,e⟩,f,_⟩ := Piece.padded n m
     exact ⟨V,W,T,U,a,b,t,u,⟨j,fun v => (e v).weaken⟩,fun g => f (forget (invariant g _))⟩

#print axioms exactSingleCenter
#print axioms minimumCentralEdge
#print axioms balancedCenters
end
end Distance.Tree
