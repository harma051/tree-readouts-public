import Eighteen
namespace Distance.Examples
open Piece Tree
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

/-- Exchange two five-vertex subtrees between the sides of a 9+11 split. -/
def cherry := (leaf.mix fork 2).plant
def paired := (stick.mix stick 2).plant
theorem cherryOK : cherry.Sound := (singleton.forest forkOK).planted
theorem pairedOK : paired.Sound := (edgeOK.forest edgeOK).planted

def twentyL := tree (edgeOK.forest cherryOK).planted
  (tailOK.forest (singleton.forest pairedOK).planted)
def twentyR := tree (edgeOK.forest pairedOK).planted
  (tailOK.forest (singleton.forest cherryOK).planted)

def second {V : Type} (T : Tree V) (x : V) :=
 (T.nodes.map fun z => if T.d x z=2 then T.deg z else 0).count 2

theorem secondSame {V W : Type} {T : Tree V} {U : Tree W} {x : V} {y : W}
 (e : T.Color U 2 x y) : second T x=second U y := by
 obtain ⟨_,m,z⟩ := e
 exact counts (T:=T) (U:=U) m (fun i => if T.d x i=2 then T.deg i else 0)
   (fun i => if U.d y i=2 then U.deg i else 0) (fun i => by simp only [(z i).1,(z i).2.degree]) _

theorem twenty :
 twentyL.nodes.length=20 ∧ twentyR.nodes.length=20 ∧
 (∀ v, twentyL.deg v≤3) ∧ (∀ w, twentyR.deg w≤3) ∧
 twentyL.diameter 9 ∧ twentyR.diameter 9 ∧
 twentyL.Same twentyR 1 ∧ ¬twentyL.Same twentyR 2 ∧ ¬twentyL.Isomorphic twentyR := by
 have h : twentyL.nodes.all (fun x => decide (twentyL.deg x≤3))=true := by decide +kernel
 have g : twentyR.nodes.all (fun x => decide (twentyR.deg x≤3))=true := by decide +kernel
 have split : ¬twentyL.Same twentyR 2 := by
   have a : 4∈twentyL.nodes.map (second twentyL) := by decide +kernel
   have b : 4∉twentyR.nodes.map (second twentyR) := by decide +kernel
   obtain ⟨v,_,e⟩ := List.mem_map.mp a
   rintro ⟨m,h⟩
   exact b (List.mem_map.mpr ⟨_,twentyR.all (m.f v),(secondSame (h v)).symm.trans e⟩)
 refine ⟨rfl,rfl,fun x => of_decide_eq_true (List.all_eq_true.mp h x (twentyL.all _)),
   fun y => of_decide_eq_true (List.all_eq_true.mp g y (twentyR.all _)),?_,?_,?_,split,
   fun i => split (forget (invariant i 2))⟩
 · apply diameterOf <;> decide +kernel
 · apply diameterOf <;> decide +kernel
 · apply tableSame (.inl none) (.inl none)
   decide +kernel

#print axioms twenty
end Distance.Examples
