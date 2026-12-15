import SpectralBand
namespace Distance.GF
open Series Tree Classical
noncomputable section

def EvenSeries (a : Seq) := ∀ i, i%2=1 → a i=0

private theorem zeroConv (a b : Seq) (n : Nat)
 (h : ∀ i j, i+j=n → a i=0 ∨ b j=0) : conv a b n=0 := by
 induction n generalizing a with
 | zero => rw [conv];rcases h 0 0 rfl with e|e <;> simp [e]
 | succ n ih =>
   rw [conv,ih (tail a) (fun i j e => h (i+1) j (by omega))]
   rcases h 0 (n+1) (by omega) with e|e <;> simp [e]

theorem evenRoof {a : State} (h : EvenSeries a.r) : EvenSeries (roof a).r := by
 let y := inv (den a.r)
 have eq : y=one ⊞ z ⊠ (a.r ⊠ y) := by
   have e : (one ⊟ z ⊠ a.r) ⊠ y=one := mulInv _ (denU a.r)
   rw [ms,mo,ma] at e
   funext i
   have p := congrFun e i
   rw [atSub] at p
   rw [atPlus];omega
 change EvenSeries y
 intro i
 induction i using Nat.strongRecOn with
 | ind i ih =>
   intro odd
   rw [eq,atPlus,zz]
   match i with
   | 0 => contradiction
   | 1 => rfl
   | n+2 =>
     change 0+conv a.r y n=0
     rw [Int.zero_add]
     apply zeroConv
     intro j k e
     by_cases o : j%2=1
     · exact .inl (h _ o)
     exact .inr (ih k (by omega) (by omega))

theorem evenParts {V : Type} (T : Tree V) (d) (l : List V) :
 EvenSeries (parts T d l).r := by
 induction d generalizing l with
 | zero =>
   induction l with
   | nil => exact fun _ _ => rfl
   | cons _ _ ih => exact fun i e => (Int.zero_add _).trans (ih i e)
 | succ d ih =>
   induction l with
   | nil => exact fun _ _ => rfl
   | cons a s p =>
     change EvenSeries ((state T (d+1) a).r ⊞ (parts T (d+1) s).r)
     rw [stateRoof]
     intro i e
     rw [atPlus,evenRoof (ih _) i e,p i e,Int.zero_add]

theorem firstEven {a b : Seq} (x : EvenSeries a) (y : EvenSeries b) (ne : a≠b) :
 ∃ i u, Hit (a ⊟ b) i u ∧ u≠0 ∧ i%2=0 := by
 obtain ⟨k,h⟩ := Classical.not_forall.mp (fun g => ne (funext g))
 obtain ⟨i,p,m⟩ := leastOrder (fun j => a j≠b j) k h
 refine ⟨i,a i-b i,⟨fun j e => Int.sub_eq_zero.mpr (by
   apply Classical.byContradiction; intro f
   have := m j f
   omega),rfl⟩,fun f => p (Int.sub_eq_zero.mp f),?_⟩
 apply Classical.byContradiction; intro f
 exact p ((x i (by omega)).trans (y i (by omega)).symm)

-- Index 1 never equals a span. Only nonvanishing is needed here.
theorem rawFour {a b c e : State} (pa : EvenSeries a.r) (pb : EvenSeries b.r)
 (pc : EvenSeries c.r) (pe : EvenSeries e.r) (x : a.r≠b.r) (y : c.r≠e.r) :
 ∃ M, Four 1 M (roof (join a c)) (roof (join b e)) (roof (join a e)) (roof (join b c)) := by
 obtain ⟨i,u,h,p,w⟩ := firstEven pa pb x
 obtain ⟨j,v,g,q,t⟩ := firstEven pc pe y
 have no (r) : 1≠span r := by cases r <;> rw [span] <;> omega
 exact ⟨i+j+4,crossed h g p q (by unfold Limit Window;omega)
   ⟨⟨by decide,fun r e => False.elim (no r e)⟩,fun r e => False.elim (no r e)⟩⟩

#print axioms rawFour
end
end Distance.GF
