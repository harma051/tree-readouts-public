import Canopy
namespace Deletion.Play
open Tree

theorem below (k n) (e : k≤n) (b h) (p : h=0 ∨ h=1) :
 let x := tower (n+1) b
 let v := marks x h k
 v = pack (tower n false) (tower n b) (tower n true) (tower n (!b)) 0 0
    (marks (tower n false) 1 k) (marks (tower n b) 1 k)
    (marks (tower n true) 1 k) (marks (tower n (!b)) 1 k) ∧ quiet x v := by
 induction k generalizing n b h with
 | zero =>
   dsimp only
   have z := firstPack n b h p
   refine ⟨z,?_⟩
   rw [marks,z]; exact quietPack _ _ _ _ _ _ _ _
 | succ k ih =>
   cases n with
   | zero => omega
   | succ n =>
     have u (i) := (ih n (by omega) i 1 (Or.inr rfl)).2
     have c := (ih (n+1) (by omega) b h p).1
     dsimp only
     rw [marks,c]
     have z := growPack (u false).1 (u b).1 (u true).1 (u (!b)).1
     rw [(u false).2,(u b).2,(u true).2,(u (!b)).2] at z
     erw [z]
     exact ⟨rfl,quietPack _ _ _ _ _ _ _ _⟩

def indicator (b : Bool) : Int := if b then 0 else 1

set_option maxRecDepth 4000 in
theorem base (b h) (p : h=0 ∨ h=1) :
 Ready (tower 0 b) (marks (tower 0 b) h 0) (indicator b) := by
 rcases p with rfl|rfl <;> cases b
 · exact rowsReady X X Y Y 0 1 (.inl rfl) (.inr rfl) (.inr rfl)
 · exact rowsReady X Y Y X 0 0 (.inl rfl) (.inl rfl) (.inl rfl)
 · exact rowsReady X X Y Y 0 1 (.inl rfl) (.inr rfl) (.inr rfl)
 · exact rowsReady X Y Y X 0 0 (.inl rfl) (.inl rfl) (.inl rfl)

theorem reaches (n b h) (p : h=0 ∨ h=1) :
 Ready (tower n b) (marks (tower n b) h n) (indicator b) := by
 induction n generalizing b h with
 | zero => exact base b h p
 | succ n ih =>
   have u (i) := ih i 1 (.inr rfl)
   have z := growRows (u false) (u b) (u true) (u (!b))
   rw [marks,(below n n (Nat.le_refl _) b h p).1]
   erw [z]
   cases b
   · exact rowsReady _ _ _ _ 1 0 (.inr rfl) (.inl rfl) (.inr rfl)
   · exact rowsReady _ _ _ _ 0 0 (.inl rfl) (.inl rfl) (.inl rfl)

theorem separates (n) : ¬ SameColors (n+1) (tower n false) (tower n true) := by
 intro h
 have z := equalTotals h
 rw [(reaches n false 0 (.inl rfl)).mass,(reaches n true 0 (.inl rfl)).mass] at z
 revert z; decide
#print axioms separates
end Deletion.Play
