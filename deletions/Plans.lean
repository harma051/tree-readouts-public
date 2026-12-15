import Graft
import SizeBounds
namespace Deletion.Three
open Tree Hierarchy

/-- Arbitrary binary bracketings of the additive switch. -/
inductive Plan where
 | seed
 | branch (p r : Plan)
open Plan

def level : Plan → Nat
 | .seed => 1
 | branch p r => level p + level r
/-- Vertex count plus one. -/
def weight : Plan → Nat
 | .seed => 10
 | branch p r => 2*weight p + 2*weight r

def make : Plan → Bool → Tree
 | .seed,s => if s then smallY else smallX
 | branch p r,s => fork (make p false) (make r s) (make p true) (make r (!s))

theorem size (p : Plan) (s) : vertices (make p s)+1=weight p := by
 induction p generalizing s with
 | seed => cases s <;> rfl
 | branch p r ih ig =>
   simp only [make,weight,fork,vertices]
   have := ih false; have := ih true; have := ig s; have := ig (!s)
   omega

theorem positiveLevel (p : Plan) : 1≤level p := by
 induction p <;> simp only [level] <;> omega

theorem usable (p : Plan) : Ready (level p) (make p false) (make p true) := by
 induction p with
 | seed => exact ready
 | branch _ _ l r => exact (combine l r).1.ready

theorem strong (p : Plan) (h : 2≤level p) : Strong (level p) (make p false) (make p true) := by
 cases p with
 | seed => simp [level] at h
 | branch l r => exact (combine (usable l) (usable r)).1

def balanced (q : Nat) : Plan :=
 if _h : q<2 then .seed else branch (balanced (q/2)) (balanced (q-q/2))
termination_by q
decreasing_by all_goals omega

theorem balance (q : Nat) (hq : 1≤q) : level (balanced q) = q ∧
 6*weight (balanced q)=5*(vertices (family q false)+1) := by
 induction q using Nat.strongRecOn with
 | ind q ih =>
   by_cases h : q<2
   · obtain rfl : q=1 := by omega
     rw [balanced,dif_pos (by decide),order1 _ _ (by decide)]; exact ⟨rfl,rfl⟩
   obtain ⟨a,b⟩ := ih (q/2) (by omega) (by omega)
   obtain ⟨c,d⟩ := ih (q-q/2) (by omega) (by omega)
   have e := equalOrder (q/2) (by omega)
   have f := equalOrder (q-q/2) (by omega)
   rw [balanced,dif_neg h,build (by omega : 2≤q)]
   simp only [level,weight,vertices,Bool.not_false]
   constructor <;> omega

theorem exactSize (q j : Nat) (a : 2^j≤q) (b : q≤2*2^j) :
 weight (balanced q)+20*2^j*2^j=30*2^j*q := by
 have t := Nat.two_pow_pos j
 have e := (balance q (by omega)).2
 have u := order j q a b false
 rw [Nat.mul_assoc 24,Nat.mul_assoc 36] at u
 rw [Nat.mul_assoc 20,Nat.mul_assoc 30]; omega

theorem plant (q : Nat) (h : 2≤q) :
 Strong q (make (balanced q) false) (make (balanced q) true) := by
 have e := (balance q (by omega)).1
 have g := strong (balanced q) (by omega)
 rw [e] at g; exact g

theorem grow {x y q} (p : Strong q x y) (n : Nat) :
 Strong q (wrap n x) (wrap n y) := by
 induction n generalizing x y with
 | zero => exact p
 | succ n ih => exact ih (p.graft nil)

theorem everySize (q N : Nat) (hq : 2≤q) (h : weight (balanced q)≤N+1) :
 ∃ x y, vertices x=N ∧ vertices y=N ∧ FirstAt q x y := by
 let a := make (balanced q) false
 have u := size (balanced q) false
 have v := size (balanced q) true
 have g := grow (plant q hq) (N-vertices a)
 refine ⟨_,_,?_,?_,g.exact⟩ <;> rw [wrapSize] <;> unfold a <;> omega

#print axioms everySize
#print axioms Strong.graft
end Deletion.Three
