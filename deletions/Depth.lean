import AnySize
import Rounds
namespace Deletion.Play
open Tree Hierarchy

theorem strategy (n) : Online (n+1) (tower n false) (tower n true) := by
 induction n with
 | zero =>
   have p : Online 0 X Y := startOnline (show Matched 1 X Y from ⟨initialPair⟩) (by decide)
   exact advance p p
 | succ _ ih => exact advance ih ih

theorem asFamily (n b) : tower n b=family (2^(n+1)) b := by
 induction n generalizing b with
 | zero =>
   have z (i : Bool) : family 1 i=if i then Y else X := by
     rw [family,dif_pos (by decide)]
   rw [show 2^(0+1)=2 by rfl,build (by decide : 2 ≤ 2)]
   rw [show 2/2=1 by rfl,show 2-1=1 by rfl,z,z,z,z]
   cases b <;> rfl
 | succ n ih =>
   have h := Nat.two_pow_pos (n+1)
   rw [Nat.pow_succ,build (by omega : 2≤2^(n+1)*2)]
   rw [show 2^(n+1)*2/2=2^(n+1) by omega,show 2^(n+1)*2-2^(n+1)=2^(n+1) by omega]
   rw [tower,ih,ih,ih,ih]

theorem size (n b) : vertices (tower n b)+1=12*4^(n+1) := by
 induction n generalizing b with
 | zero => cases b <;> rfl
 | succ n ih =>
   rw [tower,Nat.pow_succ 4 (n+1),Nat.mul_comm (4^(n+1)),←Nat.mul_assoc,
       Nat.mul_comm 12 4,Nat.mul_assoc]
   simp only [fork,vertices]
   have s := ih false
   have t := ih true
   have u := ih b
   have v := ih (!b)
   omega

theorem earlierColors {n k x y} (h : SameColors n x y) (e : k≤n) : SameColors k x y := by
 induction n generalizing k with
 | zero => rw [show k=0 by omega]; exact h
 | succ n ih =>
   by_cases p : k=n+1
   · rw [p]; exact h
   obtain ⟨f,g,u,v,t⟩ := h
   exact ih ⟨f,g,u,v,fun x => (t x).1⟩ (by omega)

/-- Three sharp thresholds on the same pair. The first color update has
    index one. The initial vertex color records closed walks of every length. -/
theorem sharp (r : Nat) (hr : 1≤r) :
 ∃ x y, vertices x+1=12*4^r ∧ vertices y+1=12*4^r ∧
 (∀ k<r, SameColors k x y) ∧ ¬ SameColors r x y ∧
 Online r x y ∧ ¬ Online (r+1) x y ∧
 AnySize.certified (2^r) x y := by
 cases r with
 | zero => omega
 | succ n =>
   have p := strategy n
   have u := separates n
   refine ⟨_,_,size n false,size n true,fun k h => earlierColors (colors p) (by omega),
     u,p,fun v => u (colors v),?_⟩
   rw [asFamily,asFamily]
   have h : 2≤2^(n+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega
   exact ⟨deletionThreshold _ h,Matched.protect (marked _ (by omega))⟩

#print axioms sharp
end Deletion.Play
