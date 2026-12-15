import Amplify
namespace Distance.Tree
open Classical
noncomputable section

variable {V W : Type} (T : Tree V) (U : Tree W)

def row (k : Nat) := T.nodes.filter (fun x => decide (T.ecc x=k))

theorem inRow {x k} : x∈T.row k ↔ T.ecc x=k := by simp [row,T.all]

theorem rowBand (k) : T.band (T.row k) k := fun _ h => T.inRow.mp h

theorem uniqueAbove {x y z : V} (u : T.below x z) (v : T.below y z)
 (e : T.ecc x=T.ecc y) : x=y := by
 have q : T.sub x=T.sub y := by
   rw [←T.ownChart,←T.ownChart,←T.belowChart u (Nat.le_refl _),
     ←T.belowChart v (Nat.le_refl _),e]
 have r := T.subMem.mp (show y∈T.sub x from q.symm ▸ T.subMem.mpr (T.own y))
 exact (T.zero _ _).mp (by unfold below at r; omega)

theorem climb {k} (p : V) (e : T.ecc p=k) (z : V) (h : k≤T.ecc z) :
 ∃ x, T.ecc x=k ∧ T.below x z := by
 induction eq : T.ecc z using Nat.strongRecOn generalizing z with
 | ind m ih =>
   by_cases a : T.ecc z=k
   · exact ⟨z,a,T.own z⟩
   obtain ⟨u,r,s⟩ := T.findParent z (fun t => by have := t p; omega)
   obtain ⟨x,f,g⟩ := ih (T.ecc u) (by omega) u (by omega) rfl
   have := T.tri x u z
   have := T.lip x z
   rw [T.sym z u] at r
   exact ⟨x,f,by unfold below at *; omega⟩

theorem rowPartition (k) (p : V) (e : T.ecc p=k) :
 ((T.row k).flatMap T.sub).Perm (T.nodes.filter (fun z => decide (k≤T.ecc z))) := by
 have d : (T.row k).Nodup := List.Nodup.sublist List.filter_sublist T.once
 have b : ((T.row k).flatMap T.sub).Nodup := by
   apply List.pairwise_flatMap.mpr
   refine ⟨fun _ _ => T.distinct _ _,?_⟩
   apply List.Pairwise.imp_of_mem _ d
   intro x y u v ne z g w h eq
   subst w
   exact ne (T.uniqueAbove (T.subMem.mp g) (T.subMem.mp h)
     ((T.inRow.mp u).trans (T.inRow.mp v).symm))
 have perm : ((T.row k).flatMap T.sub).Perm (T.nodes.filter (fun z => decide (k≤T.ecc z))) := by
   apply byMem b (List.Nodup.sublist List.filter_sublist T.once)
   intro z
   simp only [List.mem_flatMap,T.inRow,T.subMem,List.mem_filter,T.all,true_and,decide_eq_true_eq]
   constructor
   · rintro ⟨x,u,v⟩; unfold below at v; omega
   · exact T.climb p e z
 exact perm

theorem rowForest (n k) (p : V) (e : T.ecc p=k) :
 (T.forest n (T.row k)).Perm
   ((T.nodes.filter (fun z => decide (k≤T.ecc z))).map (T.shade n)) := by
 have u := (T.rowPartition k p e).map (T.shade n)
 rw [List.map_flatMap] at u
 exact u

end
end Distance.Tree
