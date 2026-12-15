import Exact
namespace Deletion
open Tree

/-
Expand det(zI-A) on the remaining forest by local permutation choices.
The four boundary entries index how the subtree root uses its parent:
 neither, outgoing only, incoming only, both.
Each remaining row and column must be occupied once. A diagonal entry
has weight z. The product on a transposed edge is (-1)² with sign -1.
Unpaired boundary choices have no valid completion inside a tree.
-/
structure Boundary where
 closed : Int
 outOnly : Int
 inOnly : Int
 bothWays : Int

def step (deleted : Bool) (z : Int) (l r : Boundary) : Boundary :=
 if deleted then ⟨l.closed*r.closed,0,0,0⟩
 else
   ⟨z*l.closed*r.closed
      - l.bothWays*r.closed - l.closed*r.bothWays
      + l.outOnly*r.inOnly + l.inOnly*r.outOnly,
    l.outOnly*r.closed + l.closed*r.outOnly,
    l.inOnly*r.closed + l.closed*r.inOnly,
    l.closed*r.closed⟩

def expand (z : Int) : (t : Tree) → Mask t → Boundary
 | nil,_ => ⟨1,0,0,0⟩
 | node a b,m => step m.1 z (expand z a m.2.1) (expand z b m.2.2)

theorem noFlow (z : Int) (t : Tree) (m : Mask t) :
 expand z t m = ⟨(card t m).d z,0,0,(card t m).e z⟩ := by
 induction t with
 | nil => rfl
 | node a b ih ig =>
   rw [expand,ih,ig,card]
   cases h : m.1 <;> simp [step,keep,erase]

def removed : (t : Tree) → Mask t → Nat
 | nil,_ => 0
 | node a b,m => removed a m.2.1 + removed b m.2.2 + m.1.toNat

theorem sizeMatches (t) (m : Mask t) : removed t m = (card t m).size := by
 induction t with
 | nil => rfl
 | node a b ih ig =>
   rw [removed,ih,ig,card]
   cases h : m.1 <;> simp [keep,erase]

def characteristic (t) (m : Mask t) : Poly := fun z => (expand z t m).closed
theorem correct (t) (m : Mask t) : characteristic t m = (card t m).d := by
 funext z; rw [characteristic,noFlow]

/- Multiplicity, without having to pick an order for the deleted subsets. -/
open Classical in
noncomputable def multiplicity (t) (k : Nat) (p : Poly) :=
 allSets t fun m => if removed t m=k ∧ characteristic t m = p then 1 else 0

theorem support {X : Func} (p : Finite X) :
 ∃ l : List Poly, ∀ f : Obs, (∀ x, x.d ∈ l → f x=0) → X f=0 := by
 induction p with
 | single x => exact ⟨[x.d],fun f h => h x (by simp)⟩
 | plus _ _ ih ig =>
   obtain ⟨a,u⟩ := ih
   obtain ⟨b,v⟩ := ig
   refine ⟨a++b,fun f h => ?_⟩
   rw [add,u f (fun x hx => h x (by simp [hx])),v f (fun x hx => h x (by simp [hx]))]
   rfl
 | minus _ _ ih ig =>
   obtain ⟨a,u⟩ := ih
   obtain ⟨b,v⟩ := ig
   refine ⟨a++b,fun f h => ?_⟩
   rw [diff,u f (fun x hx => h x (by simp [hx])),v f (fun x hx => h x (by simp [hx]))]
   rfl

open Classical in
noncomputable def indicator (k : Nat) (p : Poly) : Obs :=
 fun x => if x.size=k ∧ x.d=p then 1 else 0

theorem counting (t k p) : multiplicity t k p = deck t (indicator k p) := by
 unfold multiplicity deck indicator
 apply congrArg (allSets t)
 funext m
 split <;> split <;> simp_all [correct,sizeMatches]

theorem extensional {X : Func} (p : Finite X) (k : Nat)
 (h : ∀ r, X (indicator k r) = 0) (f : Poly → Int) :
 X (fun x => if x.size=k then f x.d else 0) = 0 := by
 classical
 obtain ⟨l,u⟩ := support p

 suffices step : ∀ (s : List Poly) (g : Poly → Int),
     (∀ x ∈ l, x ∉ s → g x = 0) → X (fun x => if x.size=k then g x.d else 0) = 0 from
   step l f (fun _ hx hn => (hn hx).elim)
 intro s
 induction s with
 | nil =>
   intro g a
   apply u; intro x hx
   simp [a _ hx (by simp)]
 | cons a s ih =>
   intro g hg
   let b : Poly → Int := fun x => if x=a then 0 else g x
   have e : (fun x : Card => if x.size=k then g x.d else 0) =
       (fun x => (if x.size=k then b x.d else 0) + g a * indicator k a x) := by
     funext x; by_cases q : x.d=a <;> by_cases j : x.size=k <;> simp [b,indicator,q,j]
   rw [e,p.sum,p.mul,h,Int.mul_zero,Int.add_zero]
   apply ih b
   intro x hx hn
   by_cases q : x=a
   · simp [b,q]
   · exact (if_neg q).trans (hg x hx (by simp [q,hn]))

theorem sameDeck (x y k) : multiplicity x k = multiplicity y k ↔ spectrum x k = spectrum y k := by
 classical
 constructor
 · intro h; funext f
   have z (r) : diff (deck x) (deck y) (indicator k r) = 0 := by
     rw [diff,←counting,←counting,h,Int.sub_self]
   exact Int.sub_eq_zero.mp (extensional (.minus (finite x) (finite y)) k z f)
 · intro h; funext p
   have e (t) : multiplicity t k p = spectrum t k (fun r => if r=p then 1 else 0) := by
     rw [counting]
     unfold deck spectrum indicator
     apply congrArg (allSets t)
     funext m
     by_cases a : (card t m).size=k <;> simp [a]
   rw [e,e,h]

theorem deletionThreshold (q : Nat) (hq : 2≤q) :
 let x := family q false
 let y := family q true
 (∀ s<q, multiplicity x s = multiplicity y s) ∧ multiplicity x q ≠ multiplicity y q := by
 obtain ⟨h,g⟩ := exactThreshold q hq
 exact ⟨fun s hs => (sameDeck _ _ _).mpr (h s hs),fun e => g ((sameDeck _ _ _).mp e)⟩

#print axioms deletionThreshold
end Deletion
