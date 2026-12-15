import NormalForm
namespace Distance.Tree
open Classical
noncomputable section
variable {V W A : Type} {T : Tree V} {U : Tree W} {x : V} {y : W} {d k : Nat}

theorem twigKids (e : T.twig (d+1) x=U.twig (d+1) y) :
 ((T.kids x).map (T.twig d)).Perm ((U.kids y).map (U.twig d)) := bagEq.mp e

theorem twigBelow (f : V → A) (g : W → A)
 (matchAt : ∀ d x y, T.size x≤d → (T.top x ↔ U.top y) → T.twig d x=U.twig d y → f x=g y)
 (small : T.size x≤d) (roots : T.top x ↔ U.top y) (e : T.twig d x=U.twig d y) :
 ((T.sub x).map f).Perm ((U.sub y).map g) := by
 induction d generalizing x y with
 | zero => have := T.sizeChildren x; omega
 | succ d ih =>
   apply ((T.allBelow x).map f).trans
   apply List.Perm.trans _ ((U.allBelow y).map g).symm
   rw [List.map_cons,List.map_cons,matchAt _ _ _ small roots e,List.perm_cons,
     List.map_flatMap,List.map_flatMap]
   apply transport (twigKids e)
   intro v i w j h
   exact ih (by have := T.smaller i; omega)
     (iff_of_false (childNotTop (T.kid.mp i)) (childNotTop (U.kid.mp j))) h

theorem twigLayer (f : V → A) (g : W → A)
 (matchAt : ∀ d x y, T.size x≤d → T.twig d x=U.twig d y → f x=g y)
 (small : T.size x≤d) (e : T.twig d x=U.twig d y) (k) :
 ((T.layer x k).map f).Perm ((U.layer y k).map g) := by
 induction k generalizing d x y with
 | zero =>
   apply ((T.start x).map f).trans
   apply List.Perm.trans _ ((U.start y).map g).symm
   simp [matchAt _ _ _ small e]
 | succ k ih =>
   cases d with
   | zero => have := T.sizeChildren x; omega
   | succ d =>
     apply ((T.next x k).map f).trans
     apply List.Perm.trans _ ((U.next y k).map g).symm
     rw [List.map_flatMap,List.map_flatMap]
     exact transport (twigKids e) _ _ (fun _ i _ _ h => ih (by have := T.smaller i; omega) h)

theorem twigSize (small : T.size x≤d) (e : T.twig d x=U.twig d y) : T.size x=U.size y := by
 induction d generalizing x y with
 | zero => have := T.sizeChildren x; omega
 | succ d ih =>
   rw [T.sizeChildren,U.sizeChildren]
   have h := mapped (twigKids e) T.size U.size (fun _ i _ _ q => ih (by have := T.smaller i; omega) q)
   have g := Catalog.sumPerm h id
   simpa using g

theorem twigView (n : Nat) (small : T.size x≤d) (e : T.twig d x=U.twig d y) :
 T.view n x=U.view n y := by
 induction n generalizing d x y with
 | zero => exact twigSize small e
 | succ n ih =>
   exact viewEq.mpr ⟨ih small e,twigLayer _ _ (fun _ _ _ a b => ih a b) small e⟩

theorem allRoots (h : T.top x) (e : T.ecc x=k) : ((T.row k).flatMap T.sub).Perm T.nodes := by
 have g := T.rowPartition k x e
 rw [List.filter_eq_self.mpr (fun z _ => decide_eq_true (e ▸ h z : k≤T.ecc z))] at g
 exact g

/-- Matching the downward shapes at the centers suffices even when the
    two trees have different radii a priori. -/
theorem twigIso {j} (t : T.top x) (u : U.top y)
 (a : T.ecc x=k) (b : U.ecc y=j) (small : T.nodes.length≤d)
 (e : ((T.row k).map (T.twig d)).Perm ((U.row j).map (U.twig d))) : T.Isomorphic U := by
 let f := fun v => (T.top v,T.view d v)
 let g := fun v => (U.top v,U.view d v)
 have same : (T.nodes.map f).Perm (U.nodes.map g) := by
   apply ((allRoots t a).symm.map _).trans
   apply List.Perm.trans _ ((allRoots u b).map _)
   rw [List.map_flatMap,List.map_flatMap]
   apply transport e
   intro v i w h eq
   have s : T.top v := fun z => by rw [T.inRow.mp i,←a]; exact t z
   have r : U.top w := fun z => by rw [U.inRow.mp h,←b]; exact u z
   exact twigBelow f g (fun _ _ _ m p q => Prod.ext (propext p) (twigView d m q))
     (Nat.le_trans (T.sizeBound v) small) (iff_of_true s r) eq
 obtain ⟨l,r,p,q⟩ := assign x y same T.once U.once
 let m : Match V W := ⟨l,r,fun v => (p _ (T.all v)).2.1,fun v => (q _ (U.all v)).2.1⟩
 have h (v) := Prod.mk.inj (p _ (T.all v)).2.2
 have room : d≤2^d := by
   have pow (n : Nat) : n<2^n := by
     induction n with
     | zero => decide
     | succ d ih => rw [Nat.pow_succ]; omega
   exact Nat.le_of_lt (pow d)
 obtain ⟨rule⟩ := T.build U d (Nat.le_trans small room)
 exact Plan.isomorphism (T:=T) (U:=U) (n:=d)
   ⟨m,fun v => (h v).2,fun v => iff_of_eq (h v).1,rule⟩

#print axioms twigIso
end
end Distance.Tree
