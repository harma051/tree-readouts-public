import LongStem
namespace Deletion.Play
open Tree Hierarchy

theorem padMass (n b k) : tally (pad k (tower n b)) (marks (pad k (tower n b)) 0 n) =
 indicator b := by
 rw [padMarks k n (live _ _) (buffered _ _) (towerQuiet _ _),←(reaches n b 1 (.inr rfl)).mass]
 simp only [tally,pad,dot,flat,emptyDot,Int.zero_mul,Int.zero_add,Int.add_zero]

theorem padSplit (n k) :
 ¬ SameColors (n+1) (pad k (tower n false)) (pad k (tower n true)) := by
 intro e
 have t := equalTotals e
 rw [padMass,padMass] at t
 revert t; decide

open Threshold in
theorem residue (z) (h : ray k z ∨ ray l z) : (B z (1,1,1)).1 ≠ 0 := by
 rcases h with h|h <;> rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

open Threshold in
theorem padDeck (q) (h : 2≤q) (j) :
 AnySize.certified q (pad j (family q false)) (pad j (family q true)) := by
 have a : Gap q (family q false) (family q true) (lead q) := inductiveBound (by omega)
 have e := attach a (AnySize.stem (j+2))
 have u : reduce (coeff (deck (AnySize.stem (j+2))) 0)=(1,1,1) := by
   change reduce (Signal.atZero _)=(1,1,1)
   rw [AnySize.invariant]; rfl
 rw [u] at e
 have d := classify q h
 have t : ray k (lead q) ∨ ray l (lead q) := by
   unfold dir at d
   split at d
   · exact Or.inl d
   · exact Or.inr d
 have m : Matched q (family q false) (family q true) := marked _ (by omega)
 exact ⟨e.separates (residue _ t),(m.extend _).protect⟩

/-- The three exact thresholds hold simultaneously at every sufficiently
    large prescribed order. -/
theorem everyRound (r N : Nat) (hr : 1≤r) (hN : 12*4^r+5≤N) :
 ∃ x y, vertices x=N ∧ vertices y=N ∧
 (∀ i<r, SameColors i x y) ∧ ¬ SameColors r x y ∧
 Online r x y ∧ ¬ Online (r+1) x y ∧ AnySize.certified (2^r) x y := by
 cases r with
 | zero => omega
 | succ n =>
   let k := N-(12*4^(n+1)+5)
   have p := (strategy n).extend (AnySize.stem (k+2))
   have e := padSplit n k
   have len (b) : vertices (pad k (tower n b))=N := by
     rw [padSize]; have := size n b; unfold k; omega
   refine ⟨_,_,len false,len true,fun i h => earlierColors (colors p) (by omega),
     e,p,fun f => e (colors f),?_⟩
   rw [asFamily,asFamily]
   exact padDeck _ (by rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega) _

#print axioms everyRound
end Deletion.Play
