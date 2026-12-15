import Branches
namespace Distance
noncomputable section

/-- A downward view records the size first. Each subsequent step collects
    the preceding views of descendants, separately at each distance. -/
def View : Nat → Type
 | 0 => Nat
 | n+1 => View n × (Nat → View n → Nat)

namespace Tree
variable {V W : Type} (T : Tree V) (U : Tree W)

def view : (n : Nat) → V → View n
 | 0,x => T.size x
 | n+1,x => (view n x,fun k => bag ((T.layer x k).map (view n)))

variable {T U} {n : Nat} {x : V} {y : W}

theorem viewEq : T.view (n+1) x=U.view (n+1) y ↔
 T.view n x=U.view n y ∧
 ∀ k, ((T.layer x k).map (T.view n)).Perm ((U.layer y k).map (U.view n)) := by
 change (_,_) = ((_,_) : View n × (Nat → View n → Nat)) ↔ _
 rw [Prod.mk.injEq,funext_iff]
 simp only [bagEq]

theorem sizes (e : T.view n x=U.view n y) : T.size x=U.size y := by
 induction n with
 | zero => exact e
 | succ n ih => exact ih (viewEq.mp e).1

theorem childViews (e : T.view (n+1) x=U.view (n+1) y) :
 ((T.kids x).map (T.view n)).Perm ((U.kids y).map (U.view n)) := (viewEq.mp e).2 1

theorem childSum (e : T.view (n+1) x=U.view (n+1) y) (k) :
 ((T.kids x).flatMap (fun v => (T.layer v k).map (T.view n))).Perm
 ((U.kids y).flatMap (fun w => (U.layer w k).map (U.view n))) := by
 have p := (((T.next x k).map (T.view n)).symm.trans ((viewEq.mp e).2 (k+1))).trans
   ((U.next y k).map (U.view n))
 rw [List.map_flatMap,List.map_flatMap] at p
 exact p

theorem smallLeaf (h : T.size x≤1) : T.kids x=[] := by
 cases m : T.kids x with
 | nil => rfl
 | cons u l =>
   have a := T.smaller (x:=x) (y:=u) (by rw [m]; exact List.mem_cons_self)
   have b : 0<T.size u := List.length_pos_of_mem (T.subMem.mpr (T.own _))
   omega

theorem base (e : T.view 0 x=U.view 0 y) (h : T.size x≤1) : T.view 1 x=U.view 1 y := by
 refine viewEq.mpr ⟨e,?_⟩
 intro k
 cases k with
 | zero =>
   apply ((T.start x).map _).trans
   apply List.Perm.trans _ ((U.start y).map _).symm
   simp only [List.map_singleton,e]; exact .refl _
 | succ k =>
   apply ((T.next x k).map _).trans
   apply List.Perm.trans _ ((U.next y k).map _).symm
   rw [smallLeaf h,smallLeaf (show U.size y≤1 by rw [←sizes e]; assumption)]
   exact .refl _

/-- If one child is too large for the preceding bound, all its siblings
    are small. Their contributions can be removed from each layer. -/
theorem oneChild (small : ∀ u v, T.view n u=U.view n v → T.size u≤2^n →
    T.view (n+1) u=U.view (n+1) v)
 (e : T.view (n+1) x=U.view (n+1) y) (h : T.size x≤2^(n+1))
 {u v} (a : u∈T.kids x) (b : v∈U.kids y) (z : T.view n u=U.view n v) :
 T.view (n+1) u=U.view (n+1) v := by
 by_cases p : T.size u≤2^n
 · exact small _ _ z p
 obtain ⟨l,f⟩ := extract a
 obtain ⟨r,g⟩ := extract b
 have q := ((f.map (T.view n)).symm.trans (childViews e)).trans (g.map (U.view n))
 rw [List.map_cons,List.map_cons,z,List.perm_cons] at q
 have t (s) (hs : s∈l) : s∈T.kids x ∧ T.size s≤2^n := by
   have m := f.mem_iff.mpr (List.mem_cons_of_mem _ hs)
   have d := f.nodup (T.distinct x (fun i => i=1))
   have ne : u≠s := by intro w; subst s; exact (List.nodup_cons.mp d).1 hs
   have := T.share a m ne
   rw [Nat.pow_succ] at h
   exact ⟨m,by omega⟩
 refine viewEq.mpr ⟨z,?_⟩
 intro k
 let F (w) := (T.layer w k).map (T.view n)
 let G (w) := (U.layer w k).map (U.view n)
 have w := ((f.flatMap_right F).symm.trans (childSum e k)).trans (g.flatMap_right G)
 rw [List.flatMap_cons,List.flatMap_cons] at w
 exact cancel w (transport q F G (fun i hi j _ he => (viewEq.mp (small i j he (t i hi).2)).2 k))

/-- Doubling the size limit costs at most one refinement. -/
theorem promote (n) (x : V) (y : W) (e : T.view n x=U.view n y) (h : T.size x≤2^n) :
 T.view (n+1) x=U.view (n+1) y := by
 induction n generalizing x y with
 | zero => exact base e h
 | succ n small =>
   induction m : T.size x using Nat.strongRecOn generalizing x y with
   | ind m ih =>
     refine viewEq.mpr ⟨e,?_⟩
     intro k
     cases k with
     | zero =>
       apply ((T.start x).map _).trans
       apply List.Perm.trans _ ((U.start y).map _).symm
       simp only [List.map_singleton,e]; exact .refl _
     | succ k =>
       apply ((T.next x k).map _).trans
       apply List.Perm.trans _ ((U.next y k).map _).symm
       rw [List.map_flatMap,List.map_flatMap]
       refine transport (childViews e) _ _ ?_
       intro u a v b z
       have w := oneChild small e h a b z
       have l := T.smaller a
       have f := ih (T.size u) (by omega) u v w (by omega) rfl
       exact (viewEq.mp f).2 k
end Tree
end
end Distance
