import RowCode
namespace Distance.Examples
open Piece Tree
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def stick := leaf.plant
def fork := (leaf.mix leaf 2).plant

/-- A root with a fork, an edge and a leaf. -/
def a := (fork.mix (stick.mix leaf 2) 2).plant
def b := (stick.mix (stick.mix leaf 2) 2).plant
def c := (stick.mix (stick.mix stick 2) 2).plant
def d := (fork.mix (leaf.mix leaf 2) 2).plant
def tail := stick.plant

theorem edgeOK : stick.Sound := singleton.planted
theorem forkOK : fork.Sound := (singleton.forest singleton).planted
theorem aOK : a.Sound := (forkOK.forest (edgeOK.forest singleton)).planted
theorem bOK : b.Sound := (edgeOK.forest (edgeOK.forest singleton)).planted
theorem cOK : c.Sound := (edgeOK.forest (edgeOK.forest edgeOK)).planted
theorem dOK : d.Sound := (forkOK.forest (singleton.forest singleton)).planted
theorem tailOK : tail.Sound := edgeOK.planted

def X := tree aOK (bOK.forest tailOK)
def Y := tree cOK (dOK.forest tailOK)

theorem sameSeven : X.Same Y 1 := by
 apply tableSame (.inl none) (.inl none)
 decide +kernel

theorem splitSeven : ¬ X.Same Y 2 := by
 apply absent (x:=.inl (some none))
 decide +kernel

theorem diamX : X.diameter 7 := by apply diameterOf <;> decide +kernel
theorem diamY : Y.diameter 7 := by apply diameterOf <;> decide +kernel

theorem smallDegrees :
 (∀ x, X.deg x≤4) ∧ (∀ y, Y.deg y≤4) := by
 have h : X.nodes.all (fun x => decide (X.deg x≤4))=true := by decide +kernel
 have g : Y.nodes.all (fun y => decide (Y.deg y≤4))=true := by decide +kernel
 exact ⟨fun x => of_decide_eq_true (List.all_eq_true.mp h x (X.all _)),
   fun y => of_decide_eq_true (List.all_eq_true.mp g y (Y.all _))⟩

def L := tree (start.left.forest start.left) (start.right.forest start.right)
def R := tree (start.left.forest start.right) (start.left.forest start.right)

theorem sameFive : L.Same R 1 := by
 apply tableSame (.inl none) (.inl none)
 decide +kernel

theorem splitFive : ¬ L.Same R 2 := by
 apply absent (x:=.inl none)
 decide +kernel

theorem diamL : L.diameter 5 := by apply diameterOf <;> decide +kernel
theorem diamR : R.diameter 5 := by apply diameterOf <;> decide +kernel

def Collision {V W : Type} (T : Tree V) (U : Tree W) (k : Nat) :=
 T.nodes.length=18 ∧ U.nodes.length=18 ∧ T.diameter k ∧ U.diameter k ∧
 T.Same U 1 ∧ ¬T.Same U 2 ∧ ¬T.Isomorphic U

/-- Two different pairs, distinguished from one another even by diameter. -/
theorem twoPairs : Collision L R 5 ∧ Collision X Y 7 ∧
 ¬L.Isomorphic X ∧ ¬L.Isomorphic Y ∧ ¬R.Isomorphic X ∧ ¬R.Isomorphic Y :=
 ⟨⟨rfl,rfl,diamL,diamR,sameFive,splitFive,fun i => splitFive (forget (invariant i 2))⟩,
  ⟨rfl,rfl,diamX,diamY,sameSeven,splitSeven,fun i => splitSeven (forget (invariant i 2))⟩,
  diamL.different diamX (by decide),diamL.different diamY (by decide),
  diamR.different diamX (by decide),diamR.different diamY (by decide)⟩

#print axioms twoPairs
#print axioms smallDegrees
end Distance.Examples
