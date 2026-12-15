import SplitFlags
namespace Deletion.Relay
open Hierarchy AnySize
variable {I : Type} {f : I → I → Nat}

def Realizes (f : I → I → Nat) (T : I → Tree) :=
 ∀ x y, x≠y → FirstAt (f x y) (T x) (T y)

theorem cumulative {T : I → Tree} (s : Realizes f T) (k : Nat) (x y : I) :
 together f k x y ↔ ∀ j≤k, multiplicity (T x) j=multiplicity (T y) j := by
 by_cases e : x=y
 · subst x;simp [together]
 have p := s x y e
 constructor
 · intro h j l
   exact p.1 j (Nat.lt_of_le_of_lt l (h.resolve_left e))
 intro v
 exact .inr (Nat.lt_of_not_ge (fun w => p.2 (v _ w)))

theorem necessary {T : I → Tree} (s : Realizes f T) : Nested f := by
 constructor
 · intro x y
   by_cases e : x=y
   · rw [e]
   have p := s x y e
   have q := s y x (Ne.symm e)
   exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => q.2 (p.1 _ h).symm))
     (Nat.le_of_not_gt (fun h => p.2 (q.1 _ h).symm))
 intro k x y z a b
 exact (cumulative s k x z).mpr (fun j h =>
   ((cumulative s k x y).mp a j h).trans ((cumulative s k y z).mp b j h))

/-- Every nested finite sequence of splits can be realized on all large
orders. At the first split the same sum of squares distinguishes the pair. -/
theorem universal (l : List I) (all : ∀ i, i∈l) (Q : Nat)
 (pos : ∀ x y, x≠y → 1≤f x y) (bound : ∀ x y, x≠y → f x y≤Q) (h : Nested f) :
 ∃ (N : Nat) (T : Nat → I → Tree), 8*N ≤ 48+(l.length-1)*(195*Q*Q) ∧
 (∀ k x, vertices (T k x)=N+k) ∧
 ∀ k x y, x≠y → certified (f x y) (T k x) (T k y) ∧
   score (f x y) (T k x) ≠ score (f x y) (T k y) ∧
   Safe (f x y) (T k x) (T k y) ∧
   ∀ r, 2^(r+1)≤f x y → Play.SameColors r (T k x) (T k y) := by
 obtain ⟨s,r,p,b⟩ := flags h l
 have fit : Fits s f := by
   intro x y e k
   exact ⟨fun u => r _ _ _ (.inr u),fun a => by subst k;exact p x (all x) y (all y) e⟩
 obtain ⟨N,T,v,z,w⟩ := realize s fit pos Q bound
 exact ⟨N,T,Nat.le_trans v (Nat.add_le_add_left (Nat.mul_le_mul_right _ (b Q)) _),z,w⟩

theorem classification (l : List I) (all : ∀ i, i∈l) (Q : Nat)
 (pos : ∀ x y, x≠y → 1≤f x y) (bound : ∀ x y, x≠y → f x y≤Q) :
 (∃ T, Realizes f T) ↔ Nested f := by
 constructor
 · rintro ⟨T,h⟩;exact necessary h
 intro h
 obtain ⟨_,T,_,_,v⟩ := universal l all Q pos bound h
 exact ⟨T 0,fun x y e => (v 0 x y e).1.1⟩

#print axioms cumulative
#print axioms universal
#print axioms classification
end Deletion.Relay
