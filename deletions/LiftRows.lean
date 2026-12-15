import ShellTransport
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {x : V} {y : W}
 {l : List V} {r : List W} {bi : Bool} {k c : Nat}

def rowBag (T : Tree V) (x : V) := bag (T.stripRows x)

theorem stripPair (a : T.field bi k c l) (b : U.field bi k c r)
 (p : (T.blockRows l).Perm (U.blockRows r)) (h : (T.blockRows l).length<18) :
 (l.map T.rowBag).Perm (r.map U.rowBag) := by
 obtain ⟨s,i,t,j,u,v,g,w⟩ := unmatched l r T.rowBag U.rowBag
 have z := ((u.flatMap_right T.stripRows).symm.trans p).trans (v.flatMap_right U.stripRows)
 rw [List.flatMap_append,List.flatMap_append] at z
 have q := peel z (transport g T.stripRows U.stripRows (fun _ _ _ _ e => bagEq.mp e))
 have a' : T.field bi k c i := fun _ m => a _ (u.mem_iff.mpr (List.mem_append_right _ m))
 have b' : U.field bi k c j := fun _ m => b _ (v.mem_iff.mpr (List.mem_append_right _ m))
 have f := q.filter (fun z => decide (z.1=k))
 change ((T.blockRows i).filter _).Perm ((U.blockRows j).filter _) at f
 rw [levelRows a',levelRows b'] at f
 have len := f.length_eq
 simp only [List.length_map] at len
 have few : i.length<2 := by
   apply Nat.lt_of_not_ge
   intro many
   have := bill a' b' q many (fun x m y n e => w x m y n (bagEq.mpr e))
   have o := (u.flatMap_right T.stripRows).length_eq
   rw [List.flatMap_append,List.length_append] at o
   unfold blockRows at h this
   omega
 apply (u.map _).trans
 apply List.Perm.trans _ (v.map _).symm
 rw [List.map_append,List.map_append]
 apply g.append
 match i,j with
 | [],[] => exact .refl _
 | [x],[y] =>
   have same : T.rowBag x=U.rowBag y := by
     simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at q
     exact bagEq.mpr q
   simp [same]
 | [],_::_ | _::_,[] | _::_::_,_::_ | _::_,_::_::_ =>
   simp only [List.length_cons,List.length_nil] at few len
   omega

def seed (T : Tree V) (full : Bool) (v) :=
 (T.hue v,if full then bag (T.shell v) else fun _ => 0)

theorem seedEq {full} (e : T.hue x=U.hue y)
 (p : full=true → (T.shell x).Perm (U.shell y)) : T.seed full x=U.seed full y := by
 cases full with
 | false => simp [seed,e]
 | true => simp [seed,e,bagEq.mpr (p rfl)]

theorem seedShell {full} (e : T.seed full x=U.seed full y) (p : full=true) :
 (T.shell x).Perm (U.shell y) := by
 subst full
 apply bagEq.mp
 exact congrArg Prod.snd e

/-- A matching small inventory lifts to full distance rows whenever
    the roots have equal rows. Descend by matching inventories of children. -/
theorem liftStrip {full : Bool} (h : T.size x<19) (eq : T.ecc x=U.ecc y)
 (s : full=true → (T.shell x).Perm (U.shell y))
 (p : (T.stripRows x).Perm (U.stripRows y)) :
 ((T.sub x).map (T.seed full)).Perm ((U.sub y).map (U.seed full)) := by
 induction m : T.size x using Nat.strongRecOn generalizing x y with
 | ind n ih =>
   have v := ((T.allBelow x).map T.hue).symm.trans (p.trans ((U.allBelow y).map U.hue))
   rw [List.map_cons,List.map_cons,List.map_flatMap,List.map_flatMap] at v
   have root : T.hue x=U.hue y := by
     have i : T.hue x∈T.stripRows x := List.mem_map.mpr ⟨_,T.subMem.mpr (T.own x),rfl⟩
     obtain ⟨z,u,w⟩ := List.mem_map.mp (p.mem_iff.mp i)
     have g := U.subMem.mp u
     have b : U.ecc z=T.ecc x := congrArg Prod.fst w
     unfold below at g
     obtain rfl := (U.zero y z).mp (by omega)
     exact w.symm
   rw [root,List.perm_cons] at v
   have left : T.field false (T.ecc x+1) (32*T.radial x) (T.kids x) :=
     fun _ i => ⟨(T.kid.mp i).2.symm,T.radialStep (T.kid.mp i)⟩
   have right : U.field false (T.ecc x+1) (32*T.radial x) (U.kids y) := by
     have z : T.radial x=U.radial y := congrArg Prod.snd root
     rw [eq,z]
     exact fun _ i => ⟨(U.kid.mp i).2.symm,U.radialStep (U.kid.mp i)⟩
   have bound : (T.blockRows (T.kids x)).length<18 := by
     have a := ((T.allBelow x).map T.hue).length_eq
     rw [List.length_map,List.map_cons,List.map_flatMap,List.length_cons] at a
     change T.size x=(T.blockRows (T.kids x)).length+1 at a
     omega
   have e := stripPair left right v bound
   apply ((T.allBelow x).map _).trans
   apply List.Perm.trans _ ((U.allBelow y).map _).symm
   rw [List.map_cons,List.map_cons,List.map_flatMap,List.map_flatMap,seedEq root s,List.perm_cons]
   apply transport e
   intro a i b j q
   have := T.smaller i
   have k := bagEq.mp q
   exact ih _ (show T.size a<n by omega) (by omega)
     ((left _ i).1.trans (right _ j).1.symm)
     (fun z => childShell (T.kid.mp i) (U.kid.mp j) eq (s z) k) k rfl

#print axioms liftStrip
end
end Distance.Tree
