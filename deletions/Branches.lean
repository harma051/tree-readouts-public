import Geometry
namespace Distance.Tree
open Classical
noncomputable section
variable {V : Type} (T : Tree V)

def part (x : V) (p : Nat → Prop) : List V :=
 T.nodes.filter (fun y => decide (T.below x y ∧ p (T.d x y)))

def layer (x k) := T.part x (fun j => j=k)
def kids (x) := T.layer x 1
def sub (x) := T.part x (fun _ => True)
def size (x) := (T.sub x).length

theorem partMem {x y p} : y∈T.part x p ↔ T.below x y ∧ p (T.d x y) := by
 simp [part,T.all]

theorem layerMem {x y k} : y∈T.layer x k ↔ T.below x y ∧ T.d x y=k := T.partMem

theorem subMem {x y} : y∈T.sub x ↔ T.below x y := by simp [sub,T.partMem]

theorem kid {x y} : y∈T.kids x ↔ T.child x y := by
 rw [kids,T.layerMem]; unfold child below; omega

theorem distinct (x p) : (T.part x p).Nodup :=
 List.Nodup.sublist List.filter_sublist T.once

theorem sizeBound (x) : T.size x≤T.nodes.length :=
 List.Sublist.length_le List.filter_sublist

theorem own (x) : T.below x x := by unfold below; rw [(T.zero x x).mpr rfl,Nat.add_zero]

theorem start (x) : (T.layer x 0).Perm [x] := by
 refine byMem ?_ (by simp) ?_
 · exact T.distinct _ _
 intro y; rw [T.layerMem,T.zero,List.mem_singleton]
 exact ⟨fun h => h.2.symm,by rintro rfl; exact ⟨T.own _,rfl⟩⟩

theorem noRepeat (x p) :
 ((T.kids x).flatMap (fun y => T.part y p)).Nodup := by
 apply List.pairwise_flatMap.mpr
 refine ⟨fun _ _ => T.distinct _ _,?_⟩
 have d : (T.kids x).Nodup := T.distinct x (fun n => n=1)
 apply List.Pairwise.imp_of_mem _ d
 intro y z u w n v h t k e
 subst t
 exact T.disjoint (T.kid.mp u) (T.kid.mp w) n (T.partMem.mp h).1 (T.partMem.mp k).1

theorem decomposition {x v p} :
 v ∈ (T.kids x).flatMap (fun y => T.part y p) ↔
 T.below x v ∧ x≠v ∧ p (T.d x v-1) := by
 rw [List.mem_flatMap]
 constructor
 · rintro ⟨z,k,e⟩
   obtain ⟨u,w⟩ := T.partMem.mp e
   obtain ⟨h,l⟩ := T.descendant (T.kid.mp k) u
   exact ⟨h,fun t => by have := (T.zero x v).mpr t; omega,by rw [←l,Nat.add_sub_cancel]; assumption⟩
 · rintro ⟨u,e,h⟩
   obtain ⟨z,k,p⟩ := T.decompose u e
   have l := (T.descendant k p).2
   rw [←l,Nat.add_sub_cancel] at h
   exact ⟨z,T.kid.mpr k,T.partMem.mpr ⟨p,h⟩⟩

theorem next (x k) :
 (T.layer x (k+1)).Perm ((T.kids x).flatMap (fun y => T.layer y k)) := by
 refine byMem ?_ ?_ ?_
 · exact T.distinct _ _
 · exact T.noRepeat _ _
 intro v
 rw [T.layerMem]; unfold layer; rw [T.decomposition (p:=fun n => n=k)]
 constructor
 · rintro ⟨u,z⟩
   exact ⟨u,fun e => by have := (T.zero x v).mpr e; omega,by omega⟩
 · rintro ⟨u,z,w⟩
   have e := mt (T.zero x v).mp z
   exact ⟨u,by omega⟩

theorem allBelow (x) : (T.sub x).Perm (x::(T.kids x).flatMap T.sub) := by
 have h (v) : v∈(T.kids x).flatMap T.sub ↔ T.below x v ∧ x≠v := by
   simpa using (T.decomposition (x:=x) (v:=v) (p:=fun _ => True))
 refine byMem ?_ ?_ ?_
 · exact T.distinct _ _
 · exact List.nodup_cons.mpr ⟨fun e => (h x |>.mp e).2 rfl,T.noRepeat _ _⟩
 intro v
 rw [T.subMem,List.mem_cons,h]
 by_cases e : v=x
 · subst v; simp [T.own]
 · simp [e,Ne.symm e]

theorem smaller {x y} (h : y∈T.kids x) : T.size y<T.size x := by
 obtain ⟨s,e⟩ := extract h
 have k := (T.allBelow x).length_eq
 rw [List.length_cons,(e.flatMap_right T.sub).length_eq,List.flatMap_cons,List.length_append] at k
 unfold size; omega

theorem share {x y z} (h : y∈T.kids x) (g : z∈T.kids x) (n : y≠z) :
 T.size y+T.size z<T.size x := by
 obtain ⟨s,e⟩ := extract h
 have m : z∈s := (List.mem_cons.mp (e.mem_iff.mp g)).resolve_left (Ne.symm n)
 obtain ⟨t,w⟩ := extract m
 have k := (T.allBelow x).length_eq
 have u := e.trans (w.cons y)
 rw [List.length_cons,(u.flatMap_right T.sub).length_eq,List.flatMap_cons,List.flatMap_cons,
     List.length_append,List.length_append] at k
 unfold size; omega

end
end Distance.Tree
