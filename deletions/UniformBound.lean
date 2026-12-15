import ToneRise
import Orbit
import Thresholds
namespace Distance.Tree
open Classical
noncomputable section
variable {full : Bool}
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}

theorem wholeChart {x : V} (h : T.top x) {i} (e : i<T.ecc x) : T.chart x i=T.nodes := by
 apply List.filter_eq_self.mpr
 intro z _
 obtain ⟨y,g,b⟩ := T.hasTop z
 have a := h y
 have f := T.tri x y z
 unfold below at b
 apply decide_eq_true
 by_cases q : x=y
 · subst y; omega
 · have := T.centers h g q; omega

theorem topField {x : V} (h : T.top x) (e : T.ecc x=k) :
 T.field true k (32*T.sky k) (T.row k) := by
 intro v i
 have z := T.inRow.mp i
 have t : T.top v := fun y => by rw [z,←e]; exact h y
 exact ⟨z,(T.radialTop t).trans (by rw [z])⟩

theorem topWoods {x : V} (h : T.top x) (e : T.ecc x=k) (n) :
 (T.woods full n (T.row k)).Perm (T.nodes.map (T.tone full n)) := by
 have g := (T.rowPartition k x e).map (T.tone full n)
 rw [List.map_flatMap,List.filter_eq_self.mpr (fun z _ => decide_eq_true (e ▸ h z :
   k≤T.ecc z))] at g
 exact g

/-- The virtual parent of the center(s) sees the whole tree. -/
theorem topContext (p : (T.nodes.map (T.tone full n)).Perm (U.nodes.map (U.tone full n)))
 {x y} (h : T.top x) (g : U.top y) (a : T.ecc x=U.ecc y)
 (b : (T.bundle full n x).Perm (U.bundle full n y)) : T.tone full (n+1) x=U.tone full (n+1) y := by
 rw [tone,tone,Prod.mk.injEq]
 refine ⟨a,funext fun i => ?_⟩
 rcases Nat.lt_trichotomy i (T.ecc x) with q|q|q
 · rw [wholeChart h q,wholeChart g (by omega)]
   exact bagEq.mpr p
 · rw [q,T.ownChart,a,U.ownChart]
   exact bagEq.mpr b
 · rw [T.above x i q,U.above y i (by omega),List.map_nil,List.map_nil]

theorem toneJumpAt {d} (inner : ChargeAt T U full n d false) (outer : ChargeAt T U full n d true)
 (p : (T.nodes.map (T.tone full n)).Perm (U.nodes.map (U.tone full n)))
 (ne : ¬(T.nodes.map (T.tone full (n+1))).Perm (U.nodes.map (U.tone full (n+1)))) :
 Gap d (T.nodes.map (T.tone full (n+1))) (U.nodes.map (U.tone full (n+1))) := by
 have live : ∃ z : V, True := by
   apply Classical.byContradiction
   intro no
   have a : T.nodes=[] := by cases t : T.nodes with
                              | nil => rfl
                              | cons v _ => exact False.elim (no ⟨v,trivial⟩)
   have b := p.length_eq
   simp [a] at b
   exact ne (by simp [a,List.eq_nil_of_length_eq_zero b.symm])
 obtain ⟨z,_⟩ := live
 obtain ⟨x,t,_⟩ := T.hasTop z
 obtain ⟨y,_,e⟩ := List.mem_map.mp (p.mem_iff.mp (List.mem_map.mpr ⟨x,T.all _,rfl⟩))
 have eq := toneE e
 have u : U.top y := by
   intro w
   obtain ⟨v,_,i⟩ := List.mem_map.mp (p.mem_iff.mpr (List.mem_map.mpr ⟨w,U.all _,rfl⟩))
   rw [eq,←toneE i]; exact t v
 have h := T.skyEq (mapped p _ _ (fun _ _ _ _ i => toneHue i)) (T.ecc x)
 have b := topField u eq
 rw [←h] at b
 have l := topWoods (full:=full) t rfl (n+1)
 have r := topWoods (full:=full) u eq (n+1)
 refine Gap.change (toneDescentAt inner outer (topField t rfl) b
   (((topWoods (full:=full) t rfl n).trans p).trans (topWoods (full:=full) u eq n).symm) ?_ ?_
   (fun f => ne ((l.symm.trans f).trans r))) l r
 · intro v i w j q _
   have s := T.inRow.mp i
   have a := U.inRow.mp j
   exact topShell (fun z => by rw [s]; exact t z) (fun z => by rw [a,←eq]; exact u z)
     (s.trans a.symm) (mapped p _ _ (fun _ _ _ _ e => toneE e)) q
 intro v i w j
 have s := T.inRow.mp i
 have a := U.inRow.mp j
 exact topContext p (fun z => by rw [s]; exact t z)
   (fun z => by rw [a,←eq]; exact u z) (s.trans a.symm)

theorem toneJump (p : (T.nodes.map (T.tone full n)).Perm (U.nodes.map (U.tone full n)))
 (ne : ¬(T.nodes.map (T.tone full (n+1))).Perm (U.nodes.map (U.tone full (n+1)))) :
 Gap (price (n+1)) (T.nodes.map (T.tone full (n+1))) (U.nodes.map (U.tone full (n+1))) :=
 toneJumpAt (toneCharge T U n) (toneCharge T U n) p ne

/-- One weighted distance sum and eccentricity at initialization,
    followed by n chart updates, suffice below price (n+1). -/
theorem fromTones (h : T.nodes.length<price (n+1))
 (p : (T.nodes.map (T.tone false n)).Perm (U.nodes.map (U.tone false n))) : T.Isomorphic U := by
 have q : (T.nodes.map (T.tone false (n+1))).Perm (U.nodes.map (U.tone false (n+1))) := by
   apply Classical.byContradiction
   intro ne
   obtain ⟨f,g⟩ := toneJump p ne
   have a := hitBound f (T.nodes.map (T.tone false (n+1)))
   rw [List.length_map] at a; omega
 by_cases live : ∃ x : V, True
 · obtain ⟨x,_⟩ := live
   obtain ⟨y,_,_⟩ := List.mem_map.mp (p.mem_iff.mp (List.mem_map.mpr ⟨x,T.all _,rfl⟩))
   obtain ⟨f,i,a,b⟩ := assign x y q T.once U.once
   exact fromLabels h ⟨f,i,fun v => (a _ (T.all v)).2.1,fun w => (b _ (U.all w)).2.1⟩
     (fun v => toneShade (a _ (T.all v)).2.2)
 · have no (y : W) : False := by
     obtain ⟨x,_,_⟩ := List.mem_map.mp (p.mem_iff.mpr (List.mem_map.mpr ⟨y,U.all _,rfl⟩))
     exact live ⟨x,trivial⟩
   exact ⟨⟨fun x => False.elim (live ⟨x,trivial⟩),fun y => False.elim (no y),
     fun x => False.elim (live ⟨x,trivial⟩),fun y => False.elim (no y)⟩,
     fun x _ => False.elim (live ⟨x,trivial⟩)⟩

theorem uniformBound (h : T.nodes.length<price (n+1)) (c : T.Same U (n+1)) :
 T.Isomorphic U := by
 obtain ⟨m,e⟩ := c
 have p := (m.maps T.once U.once (fun _ => iff_of_true (T.all _) (U.all _))).map (U.tone false n)
 rw [List.map_map,show U.tone false n ∘ m.f=T.tone false n from funext fun z => (toneRecover (full:=false) (e z)).symm] at p
 exact fromTones h p

theorem uniformWalkBound (h : T.nodes.length<price (n+1)) (c : T.WalkSame U (n+1)) :
 T.Isomorphic U := uniformBound h (forget c)

/-- Sharp threshold for ordinary distance refinement from constant labels. -/
theorem exactUniform (r N : Nat) (hr : 1≤r) :
 (∃ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length≤N ∧ U.nodes.length≤N ∧
    T.Same U r ∧ ¬T.Isomorphic U) ↔ 14*4^r≤3*N+2 := by
 have eq := formula r
 constructor
 · rintro ⟨V,W,T,U,h,_,c,b⟩
   cases r with
   | zero => omega
   | succ n =>
     have : ¬ T.nodes.length<price (n+1) := fun g => b (uniformBound g c)
     omega
 · intro h
   obtain ⟨V,W,T,U,a,b,_,_,c,_,g⟩ := Piece.examplePair r hr
   exact ⟨V,W,T,U,by omega,by omega,c,g⟩

#print axioms toneJump
#print axioms fromTones
#print axioms uniformBound
#print axioms uniformWalkBound
#print axioms exactUniform
end
end Distance.Tree
