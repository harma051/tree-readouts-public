import EveryRound
import SpectralSplit
namespace Deletion.Play
open Tree

theorem mirrorBuffer (n) : buffer (mirror n) (leaves (mirror n) 1) := by
 have p := thick n false
 have q := thick n true
 rw [show leaves (mirror n) 1=_ from leavesJoin (a:=sleeve (tower n false))
     (b:=sleeve (tower n true)) rfl rfl (.inr rfl)]
 simp only [mirror,buffer,quiet,tick,nodeRoot,p.1.1,q.1.1,p.1.2,q.1.2]
 exact ⟨⟨trivial,rfl⟩,rfl⟩

theorem mirrorQuiet (n i) (e : i<n) : quiet (mirror n) (marks (mirror n) 1 i) := by
 rw [reflected n 1 i (.inr rfl) (by omega)]
 simp only [mirror,quiet,tick,nodeRoot,(sleeveMarks n false i (by omega)).2.1,
    (sleeveMarks n true i (by omega)).2.1]
 exact ⟨trivial,rfl⟩

def host (n k) := pad k (mirror n)
def leftPin (n k) : Pos (host n k) := some (.inl (west n))
def rightPin (n k) : Pos (host n k) := some (.inl (east n))

theorem protectedPins (n k) :
 Color (host n k) (host n k) (n+1) (leftPin n k) (rightPin n k) := by
 have h := strategy n
 have l := Can.side h (Can.same (n+1) nil)
 have w := l.cross (Can.side (Online.reverse h) (Can.same _ nil))
 exact (w.side (Can.same _ (AnySize.stem (k+2)))).color
   (p:=leftPin n k) (q:=rightPin n k) trivial

theorem splitPins (n k) :
 ¬Color (host n k) (host n k) (n+2) (leftPin n k) (rightPin n k) := by
 intro h
 have v := h.aggregates (u:=marks (host n k) 0 n) (v:=marks (host n k) 0 n)
    (fun _ _ p => colored p) 2
 unfold host at v
 rw [padMarks k n rfl (mirrorBuffer n) (mirrorQuiet n),
    reflected n 1 n (.inr rfl) (Nat.le_refl _),
    (sleeveMarks n false n (Nat.le_refl _)).1,
    (sleeveMarks n true n (Nat.le_refl _)).1] at v
 have a := reaches n false 1 (Or.inr rfl)
 have b := reaches n true 1 (Or.inr rfl)
 simp only [act,leftPin,rightPin,host,pad,west,east,mirror,sleeve,value,tick,nodeRoot,
   rootZero,a.count,b.count] at v
 revert v; decide

theorem everyOrbit (r N : Nat) (hr : 1≤r) (hn : 24*4^r+7≤N) :
 ∃ x p q, (space x).nodes.length=N ∧ (∀ v, (space x).walks v v 2≤3) ∧
   (space x).WC (space x) r p q ∧ ¬(space x).WC (space x) (r+1) p q ∧
   (space x).Color (space x) r p q ∧ ¬(space x).Orbit p q := by
 cases r with
 | zero => omega
 | succ n =>
   let k := N-(24*4^(n+1)+7)
   have h := (colorsEq _ _ _ _ _).mpr (protectedPins n k)
   have e := mt (colorsEq _ _ _ _ _).mp (splitPins n k)
   refine ⟨host n k,leftPin n k,rightPin n k,?_,?_,h,e,Distance.Tree.distanceOf h,?_⟩
   · rw [orderEq,host,padSize,mirrorSize]; unfold k; omega
   · intro v; rw [←sameWalk]; exact atMostThree _ _
   · rintro ⟨m,g,t⟩
     have z := Distance.Tree.invariantAt (T:=space (host n k)) (U:=space (host n k)) m t (n+2) (leftPin n k)
     rw [g] at z; exact e z

theorem everyPair (r N : Nat) (hr : 1≤r) (hn : 12*4^r+5≤N) :
 ∃ x y, (space x).nodes.length=N ∧ (space y).nodes.length=N ∧
 (∀ p, (space x).walks p p 2 ≤ 3) ∧ (∀ q, (space y).walks q q 2 ≤ 3) ∧
 (space x).Same (space y) (r-1) ∧
 (space x).WalkSame (space y) (r-1) ∧ ¬ (space x).WalkSame (space y) r ∧
 ¬ (space x).Isomorphic (space y) ∧ AnySize.certified (2^r) x y := by
 obtain ⟨x,y,a,b,h,e,_,_,z⟩ := everyRound r N hr hn
 have u := (sameEq x y _).mpr (h (r-1) (by omega))
 have v := mt (sameEq x y _).mp e
 refine ⟨x,y,?_,?_,?_,?_,Distance.Tree.forget u,u,v,fun i => v (Distance.Tree.invariant i r),z⟩
 · rw [orderEq]; exact a
 · rw [orderEq]; exact b
 · intro p; rw [←sameWalk]; exact atMostThree _ _
 · intro p; rw [←sameWalk]; exact atMostThree _ _

#print axioms everyOrbit
#print axioms everyPair
end Deletion.Play
