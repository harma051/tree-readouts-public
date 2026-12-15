import Orbit
namespace Distance.Tree
open Classical
noncomputable section

variable {V : Type} {T : Tree V} {n : Nat} {x y : V}

theorem room (e : T.ecc x=T.ecc y) (ne : x≠y) :
 T.size x+T.size y≤T.nodes.length := by
 let l := T.sub x ++ T.sub y
 have d : l.Nodup := by
   apply List.pairwise_append.mpr
   refine ⟨T.distinct _ _,T.distinct _ _,?_⟩
   intro a u b v t
   subst b
   exact ne (T.uniqueAbove (T.subMem.mp u) (T.subMem.mp v) e)
 have p : l.Perm (T.nodes.filter (fun i => decide (i∈l))) :=
   byMem d (List.Nodup.sublist List.filter_sublist T.once) (by simp [T.all])
 have z := p.length_eq
 unfold l at z; rw [List.length_append] at z
 unfold size; rw [z]; exact List.filter_sublist.length_le

theorem twins (h : T.nodes.length<2*(price n+1)) (e : T.shade (n+1) x=T.shade (n+1) y) :
 T.stamp (n+1) x=T.stamp (n+1) y := by
 by_cases ne : x=y
 · rw [ne]
 have le := room (equalE e) ne
 have len := sizeEq e
 refine stampEq.mpr ⟨e,?_⟩
 apply Classical.byContradiction
 intro k
 obtain ⟨q,z⟩ := separation T T n x y e k
 have p := (T.trim (n+1) x)
 have r := (T.trim (n+1) y)
 rw [hitEq p,hitEq r,e] at z
 have a := T.trimLen (n+1) x
 have v := hitBound q (T.forest (n+1) (T.kids x))
 unfold hits at z v
 rw [List.filter_cons,List.filter_cons] at z
 split at z
 · simp only [List.length_cons] at z; omega
 · omega

theorem orbitBound (h : T.nodes.length<2*(price n+1)) (e : T.EC T (n+1) x y) :
 T.Orbit x y := by
 have le : T.nodes.length<price (n+1) := by rw [price]; omega
 obtain ⟨R⟩ := T.build T _ (Nat.le_trans (Nat.le_of_lt le) (capacity (n+1)))
 exact pathOrbit R e.ecc (fun _ _ p q k => fullView le _ (twins h (along (record e) p q k)))

theorem uniformOrbit (h : T.nodes.length<2*(price n+1)) (e : T.Color T (n+2) x y) :
 T.Orbit x y := orbitBound h e.init

theorem walkOrbit (h : T.nodes.length<2*(price n+1)) (e : T.WC T (n+2) x y) :
 T.Orbit x y := uniformOrbit h (distanceOf e)

#print axioms orbitBound
#print axioms uniformOrbit
#print axioms walkOrbit
end
end Distance.Tree
