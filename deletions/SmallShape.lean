import ThinMass
import TwigIso
namespace Distance
open Classical Catalog
noncomputable section

namespace Catalog
abbrev Token := Nat × (Row → Nat)
def token (a : Code) : Token := (a.d,bag a.rows)
theorem copyToken {a b : Code} : copy a b=true ↔ token a=token b := by
 simp only [copy,Bool.and_eq_true,beq_iff_eq,List.isPerm_iff,token,Prod.mk.injEq,bagEq]
end Catalog

namespace Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {x : V} {y : W} {l : List V} {r : List W}

def raw (T : Tree V) (v : V) : Token := (T.down v,bag (T.rowsOf v))

theorem tokenEntry (T : Tree V) (x : V) : token (T.entry x)=T.raw x := by
 simp only [token,raw,(T.catalogued x).2.1,bagEq.mpr (T.catalogued x).2.2]

theorem childData (e : T.raw x=U.raw y) :
 ((T.kids x).map T.down).Perm ((U.kids y).map U.down) ∧
 ((T.kids x).flatMap T.rowsOf).Perm ((U.kids y).flatMap U.rowsOf) := by
 simp only [raw,Prod.mk.injEq,bagEq] at e
 constructor
 · apply (T.readChildren x).symm.trans
   apply List.Perm.trans _ (U.readChildren y)
   rw [e.1]
   exact (e.2.filter _).map _
 · have p := ((T.growRows x).symm.trans e.2).trans (U.growRows y)
   rw [e.1,List.perm_cons] at p
   let undo := fun v : Row => (v.1/32,v.2-v.1*U.down y)
   have inv : undo ∘ liftRow (U.down y)=id := by
     funext v
     simp [Function.comp_def,undo,liftRow,Nat.mul_div_cancel_left]
   simpa only [List.map_map,inv,List.map_id_fun] using p.map undo

theorem rawPair (a : Good T.entry T.size l) (b : Good U.entry U.size r)
 (small : (l.map T.size).sum<18)
 (d : (l.map T.down).Perm (r.map U.down))
 (p : (l.flatMap T.rowsOf).Perm (r.flatMap U.rowsOf)) :
 (l.map T.raw).Perm (r.map U.raw) := by
 obtain ⟨s,i,t,j,u,v,g,w⟩ := unmatched l r T.raw U.raw
 have z := ((u.flatMap_right T.rowsOf).symm.trans p).trans (v.flatMap_right U.rowsOf)
 rw [List.flatMap_append,List.flatMap_append] at z
 have q := peel z (transport g _ _ (fun _ _ _ _ e => bagEq.mp (congrArg Prod.snd e)))
 have c := ((u.map T.down).symm.trans d).trans (v.map U.down)
 rw [List.map_append,List.map_append] at c
 have h := peel c (mapped g _ _ (fun _ _ _ _ e => congrArg Prod.fst e))
 have len := h.length_eq
 simp only [List.length_map] at len
 have few : i.length<2 := by
   apply Nat.lt_of_not_ge
   intro many
   have a' : Good T.entry T.size i := fun _ m => a _ (u.mem_iff.mpr (List.mem_append_right _ m))
   have b' : Good U.entry U.size j := fun _ m => b _ (v.mem_iff.mpr (List.mem_append_right _ m))
   have cv {D : Type} (R : Tree D) (m : List D) :
     (m.flatMap (fun z => tags false (R.entry z))).Perm (m.flatMap R.rowsOf) := by
     apply transport (List.Perm.refl (m.map id))
     intro x _ y _ e
     change x=y at e
     subst y
     change ((R.entry x).rows.map id).Perm _
     rw [List.map_id_fun]
     exact (R.catalogued x).2.2
   have bad := costBound false a' b' many (fun x m y n => Bool.eq_false_iff.mpr (fun f => by
     have eq := copyToken.mp f
     rw [tokenEntry,tokenEntry] at eq
     exact w x m y n eq)) (mapped h _ _ (fun x _ y _ f => by
       rw [(T.catalogued x).2.1,(U.catalogued y).2.1,f])) (((cv T i).trans q).trans (cv U j).symm)
   rw [sumPerm u,List.map_append,sumCat] at small
   split at bad <;> omega
 apply (u.map _).trans
 apply List.Perm.trans _ (v.map _).symm
 rw [List.map_append,List.map_append]
 apply g.append
 match i,j with
 | [],[] => exact .refl _
 | [x],[y] =>
   simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at q
   have z : T.down x=U.down y := by simpa using h
   simp [raw,z,bagEq.mpr q]
 | [],_::_ | _::_,[] | _::_::_,_::_ | _::_,_::_::_ =>
   simp only [List.length_cons,List.length_nil] at few len
   omega

theorem goodKids (h : T.size x≤18) : Good T.entry T.size (T.kids x) := by
 apply smallCodes
 have e := T.sizeChildren x
 unfold blockRows
 rw [flatLength]
 simp only [stripRows,List.length_map]
 unfold size at e h
 omega

/-- Before there is room for an 18-vertex exchange among the children,
    a root profile and its inventory of rows recover every truncation. -/
theorem rawTwig (e : T.raw x=U.raw y) (small : T.size x≤18) (i : Nat) :
 T.twig i x=U.twig i y := by
 induction i generalizing x y with
 | zero => rfl
 | succ i ih =>
   obtain ⟨d,p⟩ := childData e
   have len := (bagEq.mp (congrArg Prod.snd e)).length_eq
   simp only [rowsOf,List.length_map] at len
   have f : T.size x=U.size y := len
   have g := rawPair (goodKids small) (goodKids (f ▸ small))
     (by have := T.sizeChildren x; omega) d p
   rw [twig,twig,bagEq]
   exact mapped g _ _ (fun _ u _ _ a => ih a (Nat.le_trans (Nat.le_of_lt (T.smaller u)) small))

#print axioms rawTwig
end Tree
end
end Distance
