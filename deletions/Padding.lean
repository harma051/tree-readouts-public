import Determinant
namespace Deletion
open Threshold Tree

def up (x : V) := B x (1,0,0)
def twig (x : V) := B x (4,2,1)
def run : Nat → V → V
 | 0,x => x
 | n+1,x => run n (up x)

def good (x : V) (n : Nat) : V :=
 if n%5=0 then run n x else run (n-2) (twig x)

theorem cycle (x : V) (hx : ray k x ∨ ray l x) :
 run 5 x = x ∧ run 5 (twig x) = twig x := by
 rcases hx with h|h <;> rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem periodic (x) (h : run 5 x = x) (n : Nat) : run n x = run (n%5) x := by
 induction n using Nat.strongRecOn with
 | ind n ih =>
   by_cases hn : n<5
   · rw [Nat.mod_eq_of_lt hn]
   · obtain ⟨r,rfl⟩ : ∃ r,n=r+5 := ⟨n-5,by omega⟩
     change run r (run 5 x) = _
     rw [h,ih r (by omega),show (r+5)%5=r%5 by omega]

theorem reliable (x : V) (hx : ray k x ∨ ray l x) (n : Nat) (hn : 2≤n) :
 (good x n).1 ≠ 0 := by
 unfold good
 split
 · rename_i e
   rw [periodic _ (cycle _ hx).1,e]
   exact nz _ hx
 · rename_i e
   rw [periodic _ (cycle _ hx).2]
   have small : (n-2)%5=0 ∨ (n-2)%5=1 ∨ (n-2)%5=2 ∨ (n-2)%5=4 := by omega
   rcases small with j|j|j|j <;> rw [j] <;>
     rcases hx with h|h <;> rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

def wrap : Nat → Tree → Tree
 | 0,t => t
 | n+1,t => wrap n (node t nil)

def extend (n : Nat) (t : Tree) :=
 if n%5=0 then wrap n t else wrap (n-2) (node t leaf)

theorem wrapSize (n t) : vertices (wrap n t) = vertices t+n := by
 induction n generalizing t with
 | zero => rfl
 | succ n ih => rw [wrap,ih,vertices,vertices]; omega

theorem extendSize (n t) (h : 2≤n) : vertices (extend n t) = vertices t+n := by
 unfold extend
 split
 · exact wrapSize n t
 · rw [wrapSize,vertices,show vertices leaf=1 by rfl]; omega

def Gap (q : Nat) (x y : Tree) (z : V) : Prop :=
 Starts (diff (deck x) (deck y)) q ∧ reduce (coeff (diff (deck x) (deck y)) q) = z

theorem attach {q x y z} (p : Gap q x y z) (t) :
 Gap q (node x t) (node y t) (B z (reduce (coeff (deck t) 0))) := by
 refine ⟨p.1.prod (base (deck t)),?_⟩
 change reduce (coeff (join (diff (deck x) (deck y)) (deck t)) (q+0)) = _
 rw [coeffJoin (.minus (finite x) (finite y)) (finite t) p.1 (base _),reduceBil,p.2]

theorem wrapGap {q x y z} (n) (p : Gap q x y z) :
 Gap q (wrap n x) (wrap n y) (run n z) := by
 induction n generalizing x y z with
 | zero => exact p
 | succ n ih =>
   rw [wrap,wrap,run]
   exact ih (attach p nil)

theorem extendedGap (q n : Nat) (h : 2≤q) :
 Gap q (extend n (family q false)) (extend n (family q true)) (good (lead q) n) := by
 have p : Gap q (family q false) (family q true) (lead q) := inductiveBound (by omega)
 unfold extend good
 split
 · exact wrapGap _ p
 · exact wrapGap _ (attach p leaf)

theorem Gap.separates {q x y z} (a : Gap q x y z) (hz : z.1≠0) :
 (∀ s<q, multiplicity x s = multiplicity y s) ∧ multiplicity x q ≠ multiplicity y q := by
 obtain ⟨p,h⟩ := a
 have g : Finite (diff (deck x) (deck y)) := .minus (finite _) (finite _)
 constructor
 · intro j hj
   apply (sameDeck _ _ _).mpr
   funext f
   have e := p (fun r => if r.size=j then f r.d else 0) (fun _ => 0)
      (fun r hr => if_neg (by omega))
   rw [g.zero] at e
   exact Int.sub_eq_zero.mp e
 · intro eq
   have e := p (low q (fun r => r.d 2*r.d 2))
       (fun r => if r.size=q then r.d 2*r.d 2 else 0)
       (by intro r hr; simp only [low]; split <;> split <;> first | rfl | omega)
   have k := congrFun ((sameDeck _ _ _).mp eq) (fun f => f 2*f 2)
   have r : (coeff (diff (deck x) (deck y)) q).1=0 := e.trans (Int.sub_eq_zero.mpr k)
   rw [←h] at hz
   change red (coeff (diff (deck x) (deck y)) q).1 ≠ 0 at hz
   rw [r] at hz; exact hz rfl

theorem equalOrder (q) (h : 1≤q) : vertices (family q false)=vertices (family q true) := by
 induction q using Nat.strongRecOn with
 | ind q ih =>
   by_cases a : q<2
   · rw [order1 _ _ a,order1 _ _ a]
   rw [build (by omega : 2≤q),build (by omega : 2≤q) true]
   simp only [vertices,Bool.not_false,Bool.not_true]
   omega

/-- Every order at least two beyond the base order is realized. -/
theorem allLarger (q N : Nat) (h : 2≤q) (cap : vertices (family q false)+2≤N) :
 ∃ x y, vertices x=N ∧ vertices y=N ∧
 (∀ s<q, multiplicity x s = multiplicity y s) ∧ multiplicity x q ≠ multiplicity y q := by
 let n := N - vertices (family q false)
 have hn : 2≤n := by unfold n; omega
 refine ⟨_,_,?_,?_,(extendedGap q n h).separates (reliable _ ?_ n hn)⟩
 · rw [extendSize _ _ hn]; unfold n; omega
 · rw [extendSize _ _ hn,←equalOrder q (by omega)]; unfold n; omega
 · have z := classify q h
   unfold dir at z
   split at z
   · exact .inl z
   · exact .inr z
#print axioms allLarger
end Deletion
