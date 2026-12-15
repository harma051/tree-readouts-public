import ColoredRows
import UniformBound
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W}
 {x : V} {y : W} {full : Bool} {n : Nat}

theorem zeroChart (T : Tree V) (x) : T.chart x 0=T.nodes := by
 obtain ⟨_,_,g⟩ := T.far x
 apply List.filter_eq_self.mpr
 intro z _
 apply decide_eq_true
 have := g z; omega

theorem allTones (e : T.tone full (n+1) x=U.tone full (n+1) y) :
 (T.nodes.map (T.tone full n)).Perm (U.nodes.map (U.tone full n)) := by
 rw [tone,tone,Prod.mk.injEq] at e
 have q := congrFun e.2 0
 rw [T.zeroChart,U.zeroChart] at q
 exact bagEq.mp q

/-- Recover each colored distance histogram from ancestor inventories.
    At a step toward a child, precisely its own subtree moves closer. -/
theorem toneToRows (e : T.tone full (n+1) x=U.tone full (n+1) y) :
 (T.nodes.map (T.coloredRow (T.tone full n) x)).Perm
   (U.nodes.map (U.coloredRow (U.tone full n) y)) := by
 induction k : T.ecc x using Nat.strongRecOn generalizing x y with
 | ind m ih =>
   have h := toneE e
   have p := allTones e
   have same : T.top x ↔ U.top y := by
     constructor
     · intro a w
       obtain ⟨v,_,t⟩ := List.mem_map.mp (p.mem_iff.mpr (List.mem_map.mpr ⟨w,U.all _,rfl⟩))
       rw [←h,←toneE t]; exact a v
     · intro a w
       obtain ⟨v,_,t⟩ := List.mem_map.mp (p.mem_iff.mp (List.mem_map.mpr ⟨w,T.all _,rfl⟩))
       rw [h,←toneE t]; exact a v
   by_cases a : T.top x
   · exact rowCenter a (same.mp a) h (fun _ _ z => toneE z) p (toneLocal e)
   obtain ⟨v,i,j⟩ := T.findParent x a
   obtain ⟨w,l,t⟩ := U.findParent y (mt same.mpr a)
   have b : T.child v x := ⟨(T.sym v x).trans i,j⟩
   have c : U.child w y := ⟨(U.sym w y).trans l,t⟩
   have u : T.below v x := by unfold below; rw [b.1,j]
   have g : U.below w y := by unfold below; rw [c.1,t]
   have eq : T.tone full (n+1) v=U.tone full (n+1) w := by
     rw [←T.toneClip u n,←U.toneClip g n,show T.ecc v=U.ecc w by omega,e]
   exact rowStep b c h (fun _ _ z => toneE z) (ih _ (by omega) eq rfl) (toneLocal e)

theorem fullColor (e : T.tone true n x=U.tone true n y) : T.Color U (n+1) x y := by
 induction n generalizing x y with
 | zero =>
   obtain ⟨f,g,a,b⟩ := assign x y (seedShell (toneSeed e) rfl) T.once U.once
   exact ⟨trivial,⟨f,g,fun z => (a _ (T.all z)).2.1,fun z => (b _ (U.all z)).2.1⟩,
     fun z => ⟨(a _ (T.all z)).2.2,trivial⟩⟩
 | succ n ih =>
   obtain ⟨f,g,a,b⟩ := assign x y (toneToRows e) T.once U.once
   refine ⟨ih (toneOld e),⟨f,g,fun z => (a _ (T.all z)).2.1,fun z => (b _ (U.all z)).2.1⟩,?_⟩
   intro z
   obtain ⟨t,u⟩ := Prod.mk.inj (a _ (T.all z)).2.2
   exact ⟨t,ih u⟩

theorem fullIff : T.tone true n x=U.tone true n y ↔ T.Color U (n+1) x y :=
 ⟨fullColor,toneRecover⟩

#print axioms fullIff
end
end Distance.Tree
