import NoMix
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n : Nat}
 {x a v : V} {y b : W}

def corner (T : Tree V) (U : Tree W) (m : Match V W) (x : V) (y : W) :=
 (T.kids x).filter fun v => decide (U.below y (m.f v))

theorem inCorner {m : Match V W} :
 v∈T.corner U m x y ↔ T.child x v ∧ U.below y (m.f v) := by
 simp [corner,T.kid]

theorem cornerSplit (T : Tree V) (m : Match V W) (x) (u : U.top y) (s : U.top b) (d : y≠b) :
 (T.corner U m x y ++ T.corner U m x b).Perm (T.kids x) := by
 unfold corner
 have eq : (fun w => decide (U.below b (m.f w))) =
     (fun w => !decide (U.below y (m.f w))) := by
   funext w; simp [otherSide u s d]
 rw [eq]
 exact List.filter_append_perm _ _

theorem childOnSide (h : T.child x v) : v∈T.flank x :=
 flankMem.mpr ⟨by unfold below; rw [h.1,h.2],by have := h.2; omega⟩

theorem cornerLive (m : Match V W) (e : ∀ v, T.Color U (n+2) v (m.f v))
 (ne : ¬T.Isomorphic U) (h : T.nodes.length=price (n+2)) (t : T.top x) (u : U.top y)
 (k : T.ecc x=U.ecc y) : T.corner U m x y≠[] := by
 have len := exactQuarters m e ne h t u
 rw [price] at len
 obtain ⟨v,i⟩ : ∃ v, v∈T.crossing U m x y := by
   cases l : T.crossing U m x y with
   | nil => simp [l] at len
   | cons => exact ⟨_,List.mem_cons_self⟩
 obtain ⟨j,f⟩ := List.mem_filter.mp i
 obtain ⟨w,r⟩ := flankMem.mp j
 obtain ⟨p,g,z⟩ := T.decompose w (by intro l; subst v; omega)
 obtain ⟨q,c,l⟩ := U.decompose (of_decide_eq_true f : U.below y (m.f v)) (by
   intro a; rw [k,a,(e v).radius] at r; omega)
 have height : T.ecc p=U.ecc q := by rw [←g.2,←c.2,k]
 have same : T.tone true (n+1) p=T.tone true (n+1) (m.g q) := by
   rw [←T.toneClip z n,toneRecover (full:=true) (e v),height,U.toneClip l,
     toneRecover (full:=true) (e (m.g q)),m.right]
 have ok : U.below y (m.f (m.g q)) := by rw [m.right]; exact (flankMem.mp (childOnSide c)).1
 by_cases a : m.g q∈T.flank x
 · have j := (flankMem.mp a).1
   have := toneE same
   have := g.2
   unfold below at j
   exact List.ne_nil_of_mem (inCorner.mpr ⟨⟨by omega,by omega⟩,ok⟩)
 · exact List.ne_nil_of_mem (inCorner.mpr ⟨g,(sideRigid m e ne h t u (childOnSide g) a same).mpr ok⟩)

/-- Pull the children of one center back along the old-color matching. -/
theorem cornerColumn (m : Match V W) (e : ∀ v, T.Color U (n+2) v (m.f v))
 (t : T.top x) (r : T.top a) (d : x≠a) (k : T.ecc x=U.ecc b) :
 ((T.corner U m x b ++ T.corner U m a b).map m.f).Perm (U.kids b) := by
 have j := Nat.le_antisymm (t a) (r x)
 have side (p : V) (l : T.ecc p=T.ecc x) (v : V) :
     v∈T.corner U m p b ↔ T.below p v ∧ U.child b (m.f v) := by
   rw [inCorner]
   unfold below child
   have := (e v).radius
   omega
 refine m.maps ?_ (U.distinct b (fun i => i=1)) ?_
 · apply List.pairwise_append.mpr
   refine ⟨List.Nodup.sublist List.filter_sublist (T.distinct x (fun i => i=1)),
     List.Nodup.sublist List.filter_sublist (T.distinct a (fun i => i=1)),?_⟩
   intro v i w o eq
   subst w
   exact d (T.uniqueAbove ((side x rfl v).mp i).1 ((side a j.symm v).mp o).1 j)
 · intro v
   rw [List.mem_append,side x rfl,side a j.symm,otherSide t r d,U.kid]
   by_cases f : T.below x v <;> simp [f]

/-- The previous inventories on opposite corners agree, by canceling
    the common corner of one row and one column. -/
theorem diagonal (m : Match V W) (e : ∀ v, T.Color U (n+2) v (m.f v))
 (t : T.top x) (r : T.top a) (d : x≠a) (u : U.top y) (s : U.top b) (f : y≠b)
 (same : T.tone true (n+1) x=U.tone true (n+1) b) :
 (T.woods true n (T.corner U m x y)).Perm (T.woods true n (T.corner U m a b)) := by
 have h := cornerColumn m e t r d (toneE same)
 have v := h.map (U.tone true (n+1))
 rw [List.map_map,show U.tone true (n+1) ∘ m.f=T.tone true (n+1) from
   funext fun z => (toneRecover (e z)).symm] at v
 have col := transport v (T.bundle true n) (U.bundle true n) (fun _ _ _ _ g => toneLocal g)
 rw [List.flatMap_append] at col
 have row := List.Perm.flatMap_right (T.bundle true n) (cornerSplit T m x s u (Ne.symm f))
 rw [List.flatMap_append] at row
 have p := toneKids (l:=[x]) (r:=[b]) (full:=true) (n:=n) (T:=T) (U:=U) (by simp [same])
 simp only [children,List.flatMap_singleton] at p
 exact peel ((row.trans p).trans col.symm) (.refl _)

end
end Distance.Tree
