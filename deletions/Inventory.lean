import Bands
namespace Distance.Tree
open Classical
noncomputable section

variable {V W : Type} {T : Tree V} {U : Tree W} {n k d : Nat}
 {l : List V} {r : List W}

/-- Keep the current label and its own subtree inventory only. -/
def stamp (T : Tree V) (n x) := (T.shade n x,bag (T.cluster n x))

theorem stampEq {x y} : T.stamp n x=U.stamp n y ↔
 T.shade n x=U.shade n y ∧ (T.cluster n x).Perm (U.cluster n y) := by
 rw [stamp,stamp,Prod.mk.injEq,bagEq]

/-- Below the exchange price, matching old counts already forces a
    matching of entire inventories at the roots. -/
theorem balance (rate : Rate T U n d) (hl : T.band l k) (hr : U.band r k)
 (lo : (T.forest n l).Perm (U.forest n r))
 (h : (T.forest n l).length<d) :
 (l.map (T.stamp n)).Perm (r.map (U.stamp n)) := by
 apply Classical.byContradiction
 intro bad
 obtain ⟨z,ne⟩ := choosePart Prod.fst bad
 let p : Label n → Bool := fun x => decide (x=z)
 let a := l.filter (p ∘ T.shade n)
 let b := r.filter (p ∘ U.shade n)
 have diff : ¬(a.map (T.stamp n)).Perm (b.map (U.stamp n)) := by
   rw [List.filter_map,List.filter_map] at ne; exact ne
 have prev : (T.forest n a).Perm (U.forest n b) := by
   unfold a b
   rw [T.forestFilter hl,U.forestFilter hr]; exact lo.filter _
 have common : ∀ x∈a, ∀ y∈b, T.shade n x=U.shade n y := by
   intro x g y t
   exact (of_decide_eq_true (List.mem_filter.mp g).2 : T.shade n x=z).trans
     (of_decide_eq_true (List.mem_filter.mp t).2).symm
 obtain ⟨s,i,t,j,w,_,_,_,bound⟩ := residual rate
   (hl.filter _) (hr.filter _) prev diff common (fun _ _ e => (stampEq.mp e).2)
     (fun _ g _ u e => stampEq.mpr ⟨common _ g _ u,e⟩)
 have lt : (T.forest n a).length<d := by
   unfold a; rw [T.forestFilter hl]
   exact Nat.lt_of_le_of_lt List.filter_sublist.length_le h
 have eq := (w.flatMap_right (T.cluster n)).length_eq
 rw [List.flatMap_append,List.length_append] at eq
 have v := bound n
 change (T.forest n a).length=(T.forest n s).length+(T.forest n i).length at eq
 omega

theorem closedStamp (rate : Rate T U n d) {x y} (h : T.nodes.length<d) (e : T.stamp n x=U.stamp n y) :
 ((T.kids x).map (T.stamp n)).Perm ((U.kids y).map (U.stamp n)) := by
 obtain ⟨f,g⟩ := stampEq.mp e
 have v := ((T.trim n x).symm.trans g).trans (U.trim n y)
 rw [f,List.perm_cons] at v
 have a : T.band (T.kids x) (T.ecc x+1) := fun _ i => (T.kid.mp i).2.symm
 have b : U.band (U.kids y) (T.ecc x+1) := by
   rw [equalE f]; exact fun _ i => (U.kid.mp i).2.symm
 have := T.sizeBound x
 have := T.trimLen n x
 exact balance rate a b v (by omega)

theorem whole (rate : Rate T U n d) (m : Match V W) (c : ∀ x, T.shade n x=U.shade n (m.f x))
 (h : T.nodes.length<d) :
 (T.nodes.map (T.stamp n)).Perm (U.nodes.map (U.stamp n)) := by
 apply Classical.byContradiction
 intro ne
 obtain ⟨j,bad⟩ := choosePart (fun z => height n z.1) ne
 rw [List.filter_map,List.filter_map] at bad
 simp only [Function.comp_def,stamp,T.heightShade,U.heightShade] at bad
 have e (x) := equalE (c x)
 have live : ∃ x, T.ecc x=j := by
   apply Classical.byContradiction
   intro no
   have a : T.row j=[] := List.filter_eq_nil_iff.mpr fun x _ v => no ⟨x,of_decide_eq_true v⟩
   have b : U.row j=[] := List.filter_eq_nil_iff.mpr fun y _ v =>
     no ⟨m.g y,(e _).trans (by rw [m.right]; exact of_decide_eq_true v)⟩
   apply bad
   change ((T.row j).map _).Perm ((U.row j).map _)
   rw [a,b]; exact .refl _
 obtain ⟨x,g⟩ := live
 apply bad
 apply balance rate (T.rowBand j) (U.rowBand j)
 · have z := m.maps
     (List.Nodup.sublist (List.filter_sublist (p:=fun x => decide (j≤T.ecc x))) T.once)
     (List.Nodup.sublist (List.filter_sublist (p:=fun y => decide (j≤U.ecc y))) U.once)
     (by intro v; simp [T.all,U.all,e v])
   have f := z.map (U.shade n)
   rw [List.map_map,show U.shade n ∘ m.f=T.shade n from funext fun v => (c v).symm] at f
   exact ((T.rowForest n j x g).trans f).trans (U.rowForest n j _ ((e x).symm.trans g)).symm
 · rw [(T.rowForest n j x g).length_eq,List.length_map]
   exact Nat.lt_of_le_of_lt List.filter_sublist.length_le h

end
end Distance.Tree
