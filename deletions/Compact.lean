import Limits
namespace Deletion.Three
open Tree Hierarchy

def encode : Nat → List Bool → Tree
 | _,[] => nil
 | q,i::s => node (make (balanced q) i) (encode (q+1) s)

def cost : Nat → Nat → Nat
 | _,0 => 0
 | q,d+1 => weight (balanced q)+cost (q+1) d

theorem length (q) (s : List Bool) : vertices (encode q s) = cost q s.length := by
 induction s generalizing q with
 | nil => rfl
 | cons i s ih =>
   rw [encode,vertices,ih,List.length_cons,cost]
   have := size (balanced q) i
   omega

variable {q : Nat} {x y z : Tree}
theorem agreeZero (p : Agree (q+1) x y) : atZero x=atZero y := by
 have h : layer (deck x) 0 = layer (deck y) 0 := by
   funext f
   have h := p (low 0 f) (fun _ => 0) (fun a ha => if_neg (by omega))
   rw [(Finite.minus (finite _) (finite _)).zero] at h
   exact Int.sub_eq_zero.mp h
 unfold atZero coeff; rw [h]

theorem skip (p : Strong q x y) (e : Agree (q+1) y z) : Strong q x z := by
 have w : Agree q y z := fun i j g => e i j (fun t ht => g t (by omega))
 have h : layer (diff (deck x) (deck z)) q = layer (diff (deck x) (deck y)) q := by
   funext f
   have a := e (low q f) (fun _ => 0) (fun r hr => if_neg (by omega))
   rw [(Finite.minus (finite _) (finite _)).zero] at a
   unfold layer diff
   rw [Int.sub_eq_zero.mp a]
 refine ⟨chain p.lower w,?_⟩
 unfold gap coeff
 rw [h,←agreeZero e]
 exact p.data

theorem Strong.right (p : Strong q x y) (t) : Strong q (node t x) (node t y) := by
 have w := p.graft t
 constructor
 · exact rhs p.lower t
 · have h := w.data
   unfold atZero gap at *
   simp only [nodeDeck,commute (finite t) (finite x),commute (finite t) (finite y)]
   simp only [nodeDeck] at h
   exact h

def Either (k : Nat) (a b : Tree) := Strong k a b ∨ Strong k b a
theorem Either.lower {k} (e : Either k x y) (hk : q≤k) : Agree q x y := by
 intro f g h
 have t : ∀ z : Card, k≤z.size → f z=g z := fun z a => h z (by omega)
 rcases e with p|p
 · exact p.lower f g t
 · have w := p.lower f g t; unfold diff at *; omega

theorem firstGe (q s t) : q≤firstDiff q s t := by
 induction s generalizing q t with
 | nil => exact Nat.le_refl _
 | cons i s ih =>
   cases t with
   | nil => exact Nat.le_refl _
   | cons j t => rw [firstDiff]; split <;> have := ih (q+1) t <;> omega

theorem detect {s t : List Bool} (len : s.length=t.length) (ne : s≠t) (hq : 2≤q) :
 Either (firstDiff q s t) (encode q s) (encode q t) := by
 induction s generalizing t q with
 | nil => cases t <;> simp_all
 | cons i s ih =>
   cases t with
   | nil => simp at len
   | cons j t =>
     have e : s.length=t.length := by simpa using len
     by_cases h : i=j
     · subst j
       have g := ih e (fun a => ne (by rw [a])) (by omega : 2≤q+1)
       simp only [firstDiff,if_true,encode]
       exact Or.imp (fun p => Strong.right p _) (fun p => Strong.right p _) g
     have l : Agree (q+1) (encode (q+1) s) (encode (q+1) t) := by
       by_cases a : s=t
       · subst t; intro f g _; simp [diff]
       exact Either.lower (ih e a (by omega)) (firstGe _ _ _)
     have r : Agree (q+1) (encode (q+1) t) (encode (q+1) s) := by
       intro f g p; have u := l f g p; unfold diff at *; omega
     simp only [firstDiff,if_neg h,encode]
     cases i <;> cases j
     · contradiction
     · exact Or.inl (skip ((plant _ hq).graft _) (rhs l _))
     · exact Or.inr (skip ((plant _ hq).graft _) (rhs r _))
     · contradiction

theorem compact {s t : List Bool} (len : s.length=t.length) (ne : s≠t) (hq : 2≤q) :
 vertices (encode q s)=cost q s.length ∧ vertices (encode q t)=cost q s.length ∧
 FirstAt (firstDiff q s t) (encode q s) (encode q t) := by
 refine ⟨length _ _,(length _ _).trans (by rw [len]),?_⟩
 rcases detect len ne hq with p|p
 · exact p.exact
 · obtain ⟨e,g⟩ := p.exact
   exact ⟨fun j h => (e j h).symm,Ne.symm g⟩

theorem saving (q d : Nat) (hq : 2≤q) :
 6*cost q d + 55 = 5*Hierarchy.cost q d := by
 induction d generalizing q with
 | zero => rfl
 | succ d ih =>
   rw [cost,Hierarchy.cost]
   have := ih (q+1) (by omega)
   have := (balance q (by omega)).2
   omega

#print axioms compact
#print axioms saving
end Deletion.Three
