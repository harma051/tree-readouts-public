import Record
namespace Distance.Tree
open Catalog
noncomputable section
variable {V : Type} (T : Tree V)

def rowsOf (x) := (T.sub x).map (T.recordAt x)

theorem growRows (x) :
 (T.rowsOf x).Perm ((1,T.down x)::
    (((T.kids x).flatMap T.rowsOf).map (liftRow (T.down x)))) := by
 apply ((T.allBelow x).map _).trans
 rw [List.map_cons,T.recordRoot,List.perm_cons,List.map_flatMap,List.map_flatMap]
 apply transport (f:=id) (g:=id) (l:=T.kids x) (r:=T.kids x) (List.Perm.refl _)
 intro y h z _ e
 change y=z at e; subst z
 unfold rowsOf
 rw [List.map_map]
 have v := T.kid.mp h
 exact (List.map_congr_left (fun _ t => T.recordStep v (T.subMem.mp t))) ▸ List.Perm.refl _

theorem sizeChildren (x) : T.size x=((T.kids x).map T.size).sum+1 := by
 have g := (T.allBelow x).length_eq
 rw [List.length_cons,flatLength] at g
 exact g

theorem available {x fuel} (u : T.size x≤fuel+1) :
 ∃ a∈gen fuel (T.size x-1) 0, (plant a).d=T.down x ∧ (plant a).rows.Perm (T.rowsOf x) := by
 induction v : T.size x using Nat.strongRecOn generalizing x fuel with
 | ind n ih =>
   have pos (y) : 0<T.size y := by rw [T.sizeChildren]; omega
   have assemble (s : List V) (k lo)
     (child : ∀ y∈s, y∈T.kids x)
     (asc : s.Pairwise (fun a b => T.size a≤T.size b))
     (low : ∀ y∈s, lo<T.size y)
     (room : (s.map T.size).sum≤k) :
     ∃ a∈gen k (s.map T.size).sum lo,
       a.d=(s.map T.down).sum ∧ a.rows.Perm (s.flatMap T.rowsOf) := by
     induction s generalizing k lo with
     | nil =>
       refine ⟨empty,?_,rfl,.refl _⟩
       cases k <;> simp [gen]
     | cons y s step =>
       have t := low y List.mem_cons_self
       have i := child y List.mem_cons_self
       have j := T.smaller i
       have a := List.pairwise_cons.mp asc
       simp only [List.map_cons,List.sum_cons] at room ⊢
       cases k with
       | zero => omega
       | succ k =>
         obtain ⟨b,o,b1,b2⟩ := ih (T.size y) (by omega) (x:=y) (fuel:=k) (by omega) rfl
         obtain ⟨c,m,c1,c2⟩ := step k (T.size y-1) (fun z e => child z (by simp [e])) a.2
           (fun z e => by have := a.1 z e; omega) (by omega)
         refine ⟨cat (plant b) c,?_,by simp [cat,b1,c1],?_⟩
         · rw [gen,if_neg (by omega)]
           refine List.mem_flatMap.mpr ⟨T.size y-1,List.mem_range.mpr (by omega),?_⟩
           simp only [if_neg (by omega : ¬T.size y-1<lo)]
           apply List.mem_flatMap.mpr
           refine ⟨b,o,List.mem_map.mpr ⟨c,?_,rfl⟩⟩
           rwa [show T.size y+(s.map T.size).sum-(T.size y-1+1)=(s.map T.size).sum by omega]
         · rw [List.flatMap_cons]; exact b2.append c2
   obtain ⟨s,p,h⟩ := Catalog.sort (T.kids x) T.size
   have q := (sumPerm p T.size).trans (show ((T.kids x).map T.size).sum=n-1 by
     have := T.sizeChildren x; omega)
   obtain ⟨a,b,c,d⟩ := assemble s fuel 0 (fun _ e => p.mem_iff.mp e) h
     (fun _ _ => pos _) (by omega)
   refine ⟨a,by rwa [←q],?_,?_⟩
   · change 1+32*a.d=_
     rw [c,sumPerm p,T.downStep]
   · have g := d.trans (p.flatMap_right T.rowsOf)
     apply List.Perm.trans _ (T.growRows x).symm
     unfold plant
     dsimp only
     rw [c,sumPerm p,←T.downStep]
     exact (g.map _).cons _

theorem cover (x) : ∃ z∈trees (T.size x), z.d=T.down x ∧ z.rows.Perm (T.rowsOf x) := by
 obtain ⟨a,b,c,d⟩ := T.available (x:=x) (fuel:=T.size x) (by omega)
 exact ⟨_,List.mem_map.mpr ⟨a,b,rfl⟩,c,d⟩

def entry (x) := Classical.choose (T.cover x)
theorem catalogued (x) : T.entry x∈trees (T.size x) ∧
 (T.entry x).d=T.down x ∧ (T.entry x).rows.Perm (T.rowsOf x) :=
 Classical.choose_spec (T.cover x)

#print axioms cover
end
end Distance.Tree
