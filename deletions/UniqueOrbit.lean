import UniqueMinimum
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {x y : V} {z w : W} {n : Nat}

/-- At the minimum, the two centers have no common child color. -/
theorem orbitDeal (e : T.Color T (n+2) x y) (no : ¬T.Orbit x y)
 (h : T.nodes.length=2*(price (n+1)+1)) :
 Deal T T n (T.ecc x+1) (T.kids x) (T.kids y) := by
 obtain ⟨t,u,v⟩ := onlyCenters e no h
 have ne : x≠y := by intro a; have := (T.zero x y).mpr a; omega
 have top := toneRecover (full:=true) e
 have sizes := equalSides t u ne
 have eq := toneSize top
 have same := toneKids (l:=[x]) (r:=[y]) (full:=true) (n:=n) (T:=T) (U:=T) (by simp [top])
 simp only [children,List.flatMap_singleton] at same
 have left := T.kidsBand (x:=x) rfl
 have right := T.kidsBand e.radius.symm
 have size (i) : (T.woods true i (T.kids x)).length=price (n+1) := by
   have := T.trimToneLen (full:=true) i x; omega
 have bad : ¬(T.bundle true (n+1) x).Perm (T.bundle true (n+1) y) := by
   intro p
   have next := fullColor (topContext (.refl _) t u e.radius p)
   exact no (sharpOrbit (by rw [price]; omega) next)
 have diff := (toneSeparate (toneCharge T T n) top bad).change
   (T.trimTone (full:=true) _ _) (T.trimTone (full:=true) _ _)
 rw [top] at diff
 have gap := diff.strip
 have apart : ∀ a∈T.kids x, ∀ b∈T.kids y, ¬(T.bundle true n a).Perm (T.bundle true n b) := by
   intro a i b j p
   have q := toneChild (T.kid.mp i) (T.kid.mp j) top p
   have mem {r s} (j : s∈T.kids r) : T.tone true (n+1) s∈T.woods true (n+1) (T.kids r) :=
     List.mem_flatMap.mpr ⟨s,j,List.mem_map.mpr ⟨s,T.subMem.mpr (T.own s),rfl⟩⟩
   obtain ⟨l,f⟩ := extract (mem i)
   obtain ⟨r,g⟩ := extract (mem j)
   rw [q] at f
   have hit := gap.budget (a:=[T.tone true (n+1) b]) (b:=[T.tone true (n+1) b])
     (s:=l) (t:=r) f g (.refl _)
   rw [List.length_singleton,size] at hit; omega
 have len := (toneImmediate left right same).length_eq
 simp only [List.length_map] at len
 have live : T.kids x≠[] := by
   intro g
   have j := size n
   rw [g,woods,List.flatMap_nil,List.length_nil,price] at j; omega
 exact ⟨left,right,same,twoLeft live len same apart,apart,size n,fun _ =>
   groupField top rfl (fun _ i => T.kid.mp i) (fun _ i => T.kid.mp i)⟩

theorem bothCenters (t : T.top x) (u : T.top y) (h : T.d x y=1) :
 (T.row (T.ecc x)).Perm [x,y] := by
 have ne : x≠y := by intro a; have := (T.zero x y).mpr a; omega
 apply byMem (List.Nodup.sublist List.filter_sublist T.once) (by simp [ne])
 intro v
 change v∈T.row (T.ecc x) ↔ _
 rw [T.inRow,List.mem_cons,List.mem_singleton]
 constructor
 · intro e
   exact twoTops t u ne (fun w => by rw [e]; exact t w)
 · rintro (rfl|rfl)
   · rfl
   · exact Nat.le_antisymm (u _) (t _)

theorem orbitForm (e : T.Color T (n+2) x y) (no : ¬T.Orbit x y)
 (h : T.nodes.length=2*(price (n+1)+1)) (i) :
 ((T.row (T.ecc x)).map (T.twig (i+1))).Perm
   [bag (patternAt n i).1,bag (patternAt n i).2] := by
 obtain ⟨t,u,v⟩ := onlyCenters e no h
 apply ((bothCenters t u v).map _).trans
 simp only [List.map_cons,List.map_nil,twig]
 rcases (orbitDeal e no h).normal i with ⟨a,b⟩|⟨a,b⟩ <;> rw [bagEq.mpr a,bagEq.mpr b]
 exact .swap _ _ _

/-- The tree itself is unique up to isomorphism. Its unresolved pair
    is the central edge by onlyCenters. -/
theorem uniqueOrbitTree (e : T.Color T (n+2) x y) (no : ¬T.Orbit x y)
 (h : T.nodes.length=2*(price (n+1)+1))
 (f : U.Color U (n+2) z w) (ne : ¬U.Orbit z w)
 (g : U.nodes.length=2*(price (n+1)+1)) : T.Isomorphic U :=
 twigIso (onlyCenters e no h).1 (onlyCenters f ne g).1 rfl rfl (Nat.le_succ _)
   ((orbitForm e no h T.nodes.length).trans (orbitForm f ne g T.nodes.length).symm)

#print axioms uniqueOrbitTree
end
end Distance.Tree
