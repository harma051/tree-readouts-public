import Inventory
import AllWalks
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n d : Nat} {x : V} {y : W}

theorem layers {A : Type} (f : V → A) (g : W → A) (rate : Rate T U n d) (h : T.nodes.length<d)
 (z : ∀ x y, T.stamp n x=U.stamp n y → f x=g y)
 (k) (e : T.stamp n x=U.stamp n y) :
 ((T.layer x k).map f).Perm ((U.layer y k).map g) := by
 induction k generalizing x y with
 | zero =>
   apply ((T.start x).map _).trans
   apply List.Perm.trans _ ((U.start y).map _).symm
   simp [z _ _ e]
 | succ k ih =>
   apply ((T.next x k).map _).trans
   apply List.Perm.trans _ ((U.next y k).map _).symm
   rw [List.map_flatMap,List.map_flatMap]
   exact transport (closedStamp rate h e) _ _ (fun _ _ _ _ eq => ih eq)

theorem fullViewAt (rate : Rate T U n d) (h : T.nodes.length<d) (k) (e : T.stamp n x=U.stamp n y) :
 T.view k x=U.view k y := by
 induction k generalizing x y with
 | zero =>
   have z := (stampEq.mp e).2.length_eq
   rw [T.clusterLen,U.clusterLen] at z; exact z
 | succ k ih =>
   exact viewEq.mpr ⟨ih e,fun j => layers _ _ rate h (fun _ _ eq => ih eq) j e⟩

theorem fullView (h : T.nodes.length<price n) (k) (e : T.stamp n x=U.stamp n y) :
 T.view k x=U.view k y := fullViewAt (usualRate (inductionBound T U n)) h k e

theorem capacity (n : Nat) : price n ≤ 2^(2*n+3) := by
 have := formula n
 rw [Nat.pow_add,Nat.pow_mul]
 change price n≤4^n*8
 omega

/-- Agreement through n ancestor updates forces isomorphism below
    the cost of the first unbalanced inventory. -/
theorem fromRate (rate : Rate T U n d) (h : T.nodes.length<d) (room : d≤2^(2*n+3)) (m : Match V W)
 (z : ∀ x, T.shade n x=U.shade n (m.f x)) :
 T.Isomorphic U := by
 by_cases live : ∃ x : V, True
 · obtain ⟨x,_⟩ := live
   have g := whole rate m z h
   obtain ⟨f,i,a,b⟩ := assign x (m.f x) g T.once U.once
   let u : Match V W :=
     ⟨f,i,fun v => (a _ (T.all v)).2.1,fun w => (b _ (U.all w)).2.1⟩
   have e (v) : T.stamp n v=U.stamp n (u.f v) := (a _ (T.all v)).2.2
   obtain ⟨r⟩ := T.build U _ (Nat.le_trans (Nat.le_of_lt h) room)
   have p : T.Plan U (2*n+3) := ⟨u,fun v => fullViewAt rate h _ (e v),
     respectsTop u (fun v => equalE (stampEq.mp (e v)).1),r⟩
   exact p.isomorphism
 · exact ⟨m,fun x _ => False.elim (live ⟨x,trivial⟩)⟩

theorem fromLabels (h : T.nodes.length<price n) (m : Match V W)
 (z : ∀ x, T.shade n x=U.shade n (m.f x)) :
 T.Isomorphic U := fromRate (usualRate (inductionBound T U n)) h (capacity n) m z

/-- At most (14*4^n - 5)/3 vertices require at most n+1 rounds. -/
theorem bound (h : 3*T.nodes.length+2<14*4^n) (c : T.Same U (n+1)) :
 T.Isomorphic U := by
 have := formula n
 obtain ⟨m,z⟩ := c
 exact fromLabels (by omega : T.nodes.length<price n) m (fun x => recover (z x))

theorem walkBound (h : 3*T.nodes.length+2<14*4^n) (c : T.WalkSame U (n+1)) :
 T.Isomorphic U := bound h (forget c)

theorem baseFour (h : T.nodes.length≤4^n) (c : T.Same U (n+2)) :
 T.Isomorphic U := by
 have pos : 0<4^n := Nat.pow_pos (by decide)
 exact bound (n:=n+1) (by rw [Nat.pow_succ]; omega) c

theorem baseFourWalk (h : T.nodes.length≤4^n) (c : T.WalkSame U (n+2)) :
 T.Isomorphic U := baseFour h (forget c)

#print axioms bound
#print axioms walkBound
#print axioms baseFour
#print axioms baseFourWalk
end
end Distance.Tree
