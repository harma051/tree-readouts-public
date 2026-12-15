import Corridor
namespace Distance.Tree
open Classical
noncomputable section
variable {V A : Type} {T : Tree V} {a b x y z w : V} {f : V → A} {p : Nat}

/-- A label with ancestor recovery and a minimum discrepancy between
    the descendant histograms of two equally labelled roots. -/
structure Control (T : Tree V) (f : V → A) (p : Nat) where
 level : A → Nat
 altitude : ∀ x, level (f x)=T.ecc x
 size : ∀ {x y}, f x=f y → T.size x=T.size y
 up : ∀ {x y a b}, f x=f y → T.below a x → T.below b y → T.ecc a=T.ecc b → f a=f b
 gap : ∀ {x y}, f x=f y → ¬((T.sub x).map f).Perm ((T.sub y).map f) →
   Gap p ((T.sub x).map f) ((T.sub y).map f)

theorem Control.ecc (g : Control T f p) (e : f a=f b) : T.ecc a=T.ecc b := by
 rw [←g.altitude,←g.altitude b,e]

theorem sizeLoss (u : T.below a z) : T.size z+T.d a z≤T.size a := by
 induction hn : T.d a z using Nat.strongRecOn generalizing a with
 | ind n ih =>
   by_cases e : a=z
   · subst a; rw [(T.zero _ _).mpr rfl] at hn; omega
   obtain ⟨b,h,v⟩ := T.decompose u e
   have := (T.descendant h v).2
   have := ih _ (show T.d b z<n by omega) v rfl
   have := T.smaller (T.kid.mpr h)
   omega

theorem offPath (u : T.below a x) (v : T.below a z) (ne : ¬T.below z x) :
 T.size z+T.d a x+1≤T.size a := by
 obtain ⟨l,d,s,h,_⟩ := chainList u
 have n : (T.sub z ++ l).Nodup := by
   refine List.pairwise_append.mpr ⟨T.distinct _ _,d,?_⟩
   intro w i y j e
   subst y
   exact ne (belowChain (T.subMem.mp i) (h w j).2).1
 have m : ∀ w∈T.sub z ++ l, w∈T.sub a := by
   intro w i
   apply T.subMem.mpr
   rcases List.mem_append.mp i with k|k
   · exact (belowChain v (T.subMem.mp k)).1
   · exact (h w k).1
 obtain ⟨_,e⟩ := keepPart n (show (T.sub a).Nodup from T.distinct _ _) m
 have := e.length_eq
 simp only [List.length_append] at this
 unfold size; omega

/-- Each vertex between an ancestor and the designated endpoint contributes
    a common entry. Only the other entries can pay for a discrepancy. -/
theorem Control.chain (g : Control T f p) (e : f x=f y)
 (u : T.below a x) (v : T.below b y) (eq : T.ecc a=T.ecc b)
 (h : T.size a≤p+T.d a x) : ((T.sub a).map f).Perm ((T.sub b).map f) := by
 apply Classical.byContradiction
 intro ne
 have gap := g.gap (g.up e u v eq) ne
 obtain ⟨l,d,s,i,j⟩ := chainList u
 obtain ⟨r,t,_,m,n⟩ := chainList v
 have w := g.ecc e
 have k : T.d a x=T.d b y := by unfold below at u v; omega
 have matchE : (l.map T.ecc).Perm (r.map T.ecc) := by rw [j,n,w,k]
 have o := mapped matchE f f (fun _ a _ b z => g.up e (i _ a).2 (m _ b).2 z)
 obtain ⟨_,z⟩ := keepPart d (show (T.sub a).Nodup from T.distinct _ _)
   (fun _ j => T.subMem.mpr (i _ j).1)
 obtain ⟨_,z'⟩ := keepPart t (show (T.sub b).Nodup from T.distinct _ _)
   (fun _ j => T.subMem.mpr (m _ j).1)
 have left := z.map f
 have right := z'.map f
 rw [List.map_append] at left right
 have bound := gap.budget left right o
 rw [List.length_map,List.length_map] at bound
 unfold Tree.size at h
 omega

theorem Control.inside (g : Control T f p) (e : f x=f y)
 (u : T.below a x) (v : T.below b y) (eq : T.ecc a=T.ecc b)
 (h : T.size a≤p+T.d a x)
 (i : T.below a z) (j : T.below b w) (k : f z=f w) :
 ((T.sub z).map f).Perm ((T.sub w).map f) := by
 by_cases t : T.size z≤p
 · exact g.chain k (T.own _) (T.own _) (g.ecc k) (by omega)
 have same := g.size (g.up e u v eq)
 have lens := g.size k
 have endEq := g.ecc e
 have a' : T.below z x := by
   apply Classical.byContradiction; intro q
   have := offPath u i q; omega
 have b' : T.below w y := by
   apply Classical.byContradiction; intro q
   have := offPath v j q
   unfold below at u v; omega
 have := sizeLoss i
 have := (belowChain i a').2
 exact g.chain e a' b' (g.ecc k) (by omega)

theorem Control.depthSlice (g : Control T f p) (x : V) (k : Nat) :
 ((T.sub x).map f).filter (fun z => decide (g.level z=T.ecc x+k)) =
 (T.layer x k).map f := by
 rw [List.filter_map]
 congr 1
 unfold sub layer part
 rw [List.filter_filter]
 apply List.filter_congr
 intro v _
 apply Bool.eq_iff_iff.mpr
 simp only [Function.comp_apply,g.altitude,and_true,Bool.and_eq_true,decide_eq_true_eq,below]
 omega

theorem Control.views (g : Control T f p) (e : f x=f y)
 (u : T.below a x) (v : T.below b y) (eq : T.ecc a=T.ecc b)
 (h : T.size a≤p+T.d a x) (n : Nat)
 (i : T.below a z) (j : T.below b w) (k : f z=f w) : T.view n z=T.view n w := by
 induction n generalizing z w with
 | zero => exact g.size k
 | succ n ih =>
   refine viewEq.mpr ⟨ih i j k,fun m => ?_⟩
   have q := (g.inside e u v eq h i j k).filter (fun t => decide (g.level t=T.ecc z+m))
   rw [g.depthSlice,g.ecc k,g.depthSlice] at q
   exact mapped q _ _ (fun _ r _ s t =>
     ih (belowChain i (T.layerMem.mp r).1).1 (belowChain j (T.layerMem.mp s).1).1 t)

theorem Control.orbit (g : Control T f p) (e : f x=f y)
 (h : T.nodes.length<2*p+1+T.d x y) : T.Orbit x y := by
 have pow (n : Nat) : n≤2^n := by
   induction n with
   | zero => decide
   | succ n ih =>
     rw [Nat.pow_succ]
     have : 0<2^n := Nat.pow_pos (by decide)
     omega
 obtain ⟨R⟩ := T.build T _ (pow T.nodes.length)
 apply pathOrbit R (g.ecc e)
 intro a b u v eq
 by_cases same : a=b
 · rw [same]
 have r := roomDist eq same
 have s := g.size (g.up e u v eq)
 have d := g.ecc e
 have t := T.tri x a y
 rw [T.sym x a] at t
 have := T.tri a b y
 have bound : T.size a≤p+T.d a x := by unfold below at u v; omega
 exact g.views e u v eq bound _ (T.own a) (T.own b) (g.up e u v eq)

#print axioms Control.orbit
end
end Distance.Tree
