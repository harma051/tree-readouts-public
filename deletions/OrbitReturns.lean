import TwoTen
import SharpMoments
namespace Distance.Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {x y : V} {z w : W}

def LocalGap (T : Tree V) (x y : V) (j : Nat) (c : Int) :=
 (∀ i<j, T.walks x x i=T.walks y y i) ∧ (T.walks x x j-T.walks y y j).natAbs=c.natAbs

theorem LocalGap.flip {j c} (p : T.LocalGap x y j c) : T.LocalGap y x j c :=
 ⟨fun i l => (p.1 i l).symm,by rw [←Int.natAbs_neg,Int.neg_sub,p.2]⟩

theorem edgeBound (f : V → W) (h : ∀ x y, T.d x y=1 → U.d (f x) (f y)=1) (x y) :
 U.d (f x) (f y)≤T.d x y := by
 induction n : T.d x y generalizing x with
 | zero => obtain rfl := (T.zero _ _).mp n; exact Nat.le_of_eq ((U.zero _ _).mpr rfl)
 | succ n ih =>
   obtain ⟨a,g,b⟩ := T.step x y (by intro u; have := (T.zero x y).mpr u; omega)
   have := U.tri (f x) (f a) (f y)
   have := ih a (by omega)
   have := h _ _ g
   omega

theorem metricMap (m : Match V W) (f : ∀ x y, T.d x y=1 ↔ U.d (m.f x) (m.f y)=1) (x y) :
 T.d x y=U.d (m.f x) (m.f y) := by
 have g : ∀ i j, U.d i j=1 → T.d (m.g i) (m.g j)=1 := by
   intro i j
   rw [f,m.right,m.right]; exact id
 have p := edgeBound m.g g (m.f x) (m.f y)
 rw [m.left,m.left] at p
 exact Nat.le_antisymm p (edgeBound m.f (fun _ _ => (f _ _).mp) _ _)

def testLocal (T : Tree V) (d : Nat) := T.nodes.all fun x => T.nodes.all fun y =>
 T.d x y != d || T.hue x != T.hue y ||
 (((List.range 6).all fun i => T.paths x x i == T.paths y y i) &&
   ((T.paths x x 6 : Int)-T.paths y y 6).natAbs == 2)

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem localTen {d} (e : T.Color T 1 x y) (i : T.Isomorphic U) (dist : T.d x y=d)
 (test : U.testLocal d=true) : T.LocalGap x y 6 2 := by
 obtain ⟨m,f⟩ := i
 have p := List.all_eq_true.mp (List.all_eq_true.mp test _ (U.all (m.f x))) _ (U.all (m.f y))
 have q (v) := T.hueEq (distanceOf (invariantAt m f 1 v))
 have a := T.hueEq e
 have s := (metricMap m f x y).symm.trans dist
 simp only [s,bne_self_eq_false,Bool.false_or,←q,a,Bool.and_eq_true,beq_iff_eq] at p
 have u (v) : T.walks v v=U.walks (m.f v) (m.f v) := invariantAt m f 0 v
 unfold LocalGap
 rw [u,u]
 constructor
 · intro n h
   rw [pathsEq,pathsEq,beq_iff_eq.mp (List.all_eq_true.mp p.1 _ (List.mem_range.mpr h))]
 · rw [pathsEq,pathsEq]; exact p.2

theorem forcedTen (e : T.Color T 1 x y) (no : ¬T.Orbit x y) (h : T.nodes.length=10) :
 T.LocalGap x y 6 2 := by
 rcases exactlyTen e no h with ⟨g,i⟩|⟨g,i⟩
 · exact localTen e i g (by decide +kernel)
 · exact localTen e i g (by decide +kernel)

theorem centerTransfer {j c} (a : T.top x) (b : T.top y) (d : T.d x y=1)
 (p : U.top z) (q : U.top w) (g : U.d z w=1) (i : T.Isomorphic U)
 (gap : U.LocalGap z w j c) : T.LocalGap x y j c := by
 obtain ⟨m,f⟩ := i
 have u (v) : T.walks v v=U.walks (m.f v) (m.f v) := invariantAt m f 0 v
 have t := respectsTop m (fun v => (distanceOf (invariantAt m f 1 v)).radius)
 have ne : z≠w := by intro h; have := (U.zero _ _).mpr h; omega
 have diff : m.f x≠m.f y := by intro h; have := (U.zero _ _).mpr h; have := metricMap m f x y; omega
 unfold LocalGap
 rw [u,u]
 change U.LocalGap (m.f x) (m.f y) j c
 rcases twoTops p q ne ((t x).mp a) with h|h <;> rcases twoTops p q ne ((t y).mp b) with k|k
 · exact False.elim (diff (h.trans k.symm))
 · rw [h,k]; exact gap
 · rw [h,k]; exact gap.flip
 · exact False.elim (diff (h.trans k.symm))

/-- Every minimum orbit failure, including both one-round examples,
    has the same first return discrepancy up to sign. -/
theorem forcedOrbit {n : Nat} (e : T.Color T (n+1) x y) (no : ¬T.Orbit x y)
 (h : T.nodes.length=2*(price n+1)) :
 T.LocalGap x y (cutoff (n+1)) ((2:Int)^(2^(n+1)-1:Nat)) := by
 cases n with
 | zero => exact forcedTen e no h
 | succ n =>
   obtain ⟨W,U,z,w,s,_,f,_,l,_,b⟩ := Piece.instantOrbit (n+2) (by omega)
   have g : U.nodes.length=2*(price (n+1)+1) := by
     rw [Nat.pow_succ] at s
     have := formula (n+1)
     omega
   obtain ⟨t,u,v⟩ := onlyCenters e no h
   obtain ⟨p,q,r⟩ := onlyCenters f b g
   apply centerTransfer t u v p q r (uniqueOrbitTree e no h f b g)
   obtain ⟨l,a⟩ := l
   dsimp only at l a
   exact ⟨fun i d => by have := l i d; omega,congrArg Int.natAbs a⟩

theorem orbitMoment {n : Nat} (e : T.Color T (n+1) x y)
 (h : T.nodes.length≤2*(price n+1))
 (q : T.walks x x (cutoff (n+1))=T.walks y y (cutoff (n+1))) : T.Orbit x y := by
 apply Classical.byContradiction
 intro ne
 have a := Nat.le_of_not_gt (fun i => ne (sharpOrbit i e))
 have g := (forcedOrbit e ne (Nat.le_antisymm h a)).2
 rw [q,Int.sub_self] at g
 have p : (2:Int)^(2^(n+1)-1:Nat)≠0 := powTwoNZ _
 omega

theorem orbitBudget (n L : Nat) :
 (∀ (V : Type) (T : Tree V) (x y : V), T.nodes.length≤2*(price n+1) →
   T.Color T (n+1) x y → (∀ i≤L, T.walks x x i=T.walks y y i) → T.Orbit x y) ↔
 cutoff (n+1)≤L := by
 constructor
 · intro all
   apply Nat.le_of_not_gt
   intro small
   obtain ⟨V,T,x,y,s,_,e,_,_,_,b⟩ := Piece.instantOrbit (n+1) (by omega)
   have h : T.nodes.length=2*(price n+1) := by
     rw [Nat.pow_succ] at s
     have := formula n
     omega
   exact b (all V T x y (Nat.le_of_eq h) e
     (fun i f => (forcedOrbit e b h).1 i (Nat.lt_of_le_of_lt f small)))
 · exact fun low _ _ _ _ h e q => orbitMoment e h (q _ low)

#print axioms forcedOrbit
#print axioms orbitMoment
#print axioms orbitBudget
end Distance.Tree
