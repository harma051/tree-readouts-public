import JoinMarks
import Motion
namespace Deletion.Play
open Tree

def mirror (n) := node (sleeve (tower n false)) (sleeve (tower n true))
def west (n) : Pos (mirror n) := some (.inl none)
def east (n) : Pos (mirror n) := some (.inr none)

theorem blocked (n) : Color (mirror n) (mirror n) (n+1) (west n) (east n) := by
 have h := strategy n
 have l := Can.side h (Can.same (n+1) nil)
 exact (l.cross (Can.side (Online.reverse h) (Can.same _ nil))).color (p:=west n) (q:=east n) trivial

theorem reflected (n h k) (p : h=0 ∨ h=1) (e : k≤n) :
 marks (mirror n) h k=(0,marks (sleeve (tower n false)) 1 k,marks (sleeve (tower n true)) 1 k) := by
 induction k with
 | zero => exact startJoin (leavesJoin rfl rfl p) (thick _ _) (thick _ _)
 | succ k ih =>
   rw [marks,ih (by omega)]
   exact growJoin (sleeveMarks _ _ _ (by omega)).2 (sleeveMarks _ _ _ (by omega)).2

theorem unlocked (n) : ¬ Color (mirror n) (mirror n) (n+2) (west n) (east n) := by
 intro h
 have v := h.aggregates (u:=marks (mirror n) 0 n) (v:=marks (mirror n) 0 n)
    (fun _ _ p => colored p) 2
 rw [reflected n 0 n (Or.inl rfl) (Nat.le_refl _),(sleeveMarks n false n (Nat.le_refl _)).1,
    (sleeveMarks n true n (Nat.le_refl _)).1] at v
 have a := reaches n false 1 (Or.inr rfl)
 have b := reaches n true 1 (Or.inr rfl)
 simp only [act,west,east,mirror,sleeve,value,tick,nodeRoot,a.count,b.count] at v
 revert v; decide

theorem mirrorSize (n) : vertices (mirror n)=24*4^(n+1)+1 := by
 simp only [mirror,sleeve,vertices]
 have := size n false; have := size n true; omega

/-- Inside a single subcubic tree even all walk counts leave two distinct
    orbits together for r rounds. The next update separates them. -/
theorem spectralSplit (r) (hr : 1≤r) :
 ∃ x p q, (space x).nodes.length=24*4^r+1 ∧ (∀ v, (space x).walks v v 2≤3) ∧
   (space x).WC (space x) r p q ∧ ¬(space x).WC (space x) (r+1) p q ∧
   (space x).Color (space x) r p q ∧ ¬(space x).Orbit p q := by
 cases r with
 | zero => omega
 | succ n =>
   have h := (colorsEq _ _ _ _ _).mpr (blocked n)
   have e := mt (colorsEq _ _ _ _ _).mp (unlocked n)
   refine ⟨mirror n,west n,east n,?_,?_,h,e,Distance.Tree.distanceOf h,?_⟩
   · rw [orderEq,mirrorSize]
   · intro v; rw [←sameWalk]; exact atMostThree _ _
   · rintro ⟨m,g,t⟩
     have z := Distance.Tree.invariantAt (T:=space (mirror n)) (U:=space (mirror n)) m t (n+2) (west n)
     rw [g] at z; exact e z

#print axioms spectralSplit
end Deletion.Play
