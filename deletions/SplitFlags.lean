import DeckSchedule
namespace Deletion.Relay
open Classical
noncomputable section
variable {I : Type} {f : I → I → Nat}

/-- Equality through level k, specified just by the proposed first split. -/
def together (f : I → I → Nat) (k : Nat) (x y : I) := x=y ∨ k<f x y

structure Nested (f : I → I → Nat) : Prop where
 symm : ∀ x y, f x y=f y x
 trans : ∀ k x y z, together f k x y → together f k y z → together f k x z

def Respects (s : Schedule I) (f : I → I → Nat) :=
 ∀ x y k, together f k x y → bits s k x=bits s k y

def Splits (s : Schedule I) (f : I → I → Nat) (l : List I) :=
 ∀ x∈l, ∀ y∈l, x≠y → bits s (f x y) x≠bits s (f x y) y

def flag (f : I → I → Nat) (x : I) (q : Nat) (s : Schedule I) : Schedule I :=
 fun k => if k=q then (fun y => decide (together f q x y)) :: s k else s k

theorem budget (x : I) (q : Nat) (s : Schedule I) (Q) :
 count (flag f x q s) Q ≤ count s Q + (if q≤Q then 1 else 0) := by
 induction Q with
 | zero => simp [count]
 | succ Q ih =>
   simp only [count]
   unfold flag at *
   by_cases a : Q+1=q <;> simp only [a,ite_true,ite_false,if_neg,List.length_cons] <;> split at ih <;> split <;> omega

theorem respects (h : Nested f) {s : Schedule I} (r : Respects s f) (x q) :
 Respects (flag f x q s) f := by
 intro y z k t
 have e := r _ _ _ t
 by_cases l : k=q
 · subst k
   have a : together f q z y := by unfold together at *;rw [h.symm z y,eq_comm (a:=z) (b:=y)];exact t
   have w : together f q x y=together f q x z :=
     propext ⟨fun g => h.trans q x y z g t,fun g => h.trans q x z y g a⟩
   simp only [bits,flag,ite_true,List.map_cons] at *
   rw [e];simp [w]
 simp only [bits,flag,if_neg l] at *
 exact e

theorem keep {s : Schedule I} {x y k} (a : bits s k x≠bits s k y) (v q) :
 bits (flag f v q s) k x≠bits (flag f v q s) k y := by
 intro e
 apply a
 unfold bits flag at e
 split at e
 · exact (List.cons.inj e).2
 exact e

private theorem greatest (g : I → Nat) (l : List I) (h : l≠[]) :
 ∃ y∈l, ∀ z∈l, g z≤g y := by
 induction l with
 | nil => contradiction
 | cons x l ih =>
   by_cases p : l=[]
   · subst l; exact ⟨x,by simp,by simp⟩
   obtain ⟨y,u,v⟩ := ih p
   by_cases e : g x≤g y
   · refine ⟨y,List.mem_cons_of_mem _ u,?_⟩
     intro z t
     rcases List.mem_cons.mp t with rfl|t
     · exact e
     exact v _ t
   refine ⟨x,List.mem_cons_self,?_⟩
   intro z t
   rcases List.mem_cons.mp t with rfl|t
   · exact Nat.le_refl _
   have := v _ t
   omega

-- One new flag suffices, at the last level where the new label
-- separates from a previously inserted label.
theorem flags (h : Nested f) (l : List I) :
 ∃ s, Respects s f ∧ Splits s f l ∧ ∀ Q, count s Q ≤ l.length-1 := by
 induction l with
 | nil =>
   refine ⟨fun _ => [],fun _ _ _ _ => rfl,by simp [Splits],?_⟩
   intro Q
   induction Q <;> simp_all [count]
 | cons x l ih =>
   obtain ⟨s,r,p,b⟩ := ih
   by_cases old : x∈l
   · have mem (a) (m : a∈x::l) : a∈l := by
       rcases List.mem_cons.mp m with rfl|v
       · exact old
       exact v
     exact ⟨s,r,fun _ i _ j => p _ (mem _ i) _ (mem _ j),fun Q => by have := b Q;simp;omega⟩
   by_cases empty : l=[]
   · subst l
     exact ⟨s,r,by simp [Splits],b⟩
   obtain ⟨y,u,v⟩ := greatest (f x) l empty
   let t := flag f x (f x y) s
   have new (z) (m : z∈l) : bits t (f x z) x≠bits t (f x z) z := by
     have ne : x≠z := fun a => old (a.symm ▸ m)
     rcases Nat.eq_or_lt_of_le (v z m) with eq|lt
     · rw [eq]
       simp [t,bits,flag,together,ne,eq]
     have a : together f (f x z) x y := .inr lt
     have d : y≠z := by intro w;subst y;omega
     have eq : f y z=f x z := by
       apply Nat.le_antisymm
       · apply Nat.le_of_not_gt
         intro larger
         exact (h.trans _ _ _ _ a (.inr larger)).elim ne (Nat.lt_irrefl _)
       apply Nat.le_of_not_gt
       intro smaller
       have e : together f (f y z) y x := .inr (by rw [h.symm y x];omega)
       exact (h.trans _ _ _ _ e (.inr smaller)).elim d (Nat.lt_irrefl _)
     have w := p y u z m d
     rw [eq] at w
     exact keep (f:=f) (by rw [r x y _ a];exact w) x (f x y)
   refine ⟨t,respects h r _ _,?_,?_⟩
   · intro a i c j e
     rcases List.mem_cons.mp i with rfl|i' <;> rcases List.mem_cons.mp j with rfl|j'
     · contradiction
     · exact new _ j'
     · rw [h.symm];exact Ne.symm (new _ i')
     exact keep (p _ i' _ j' e) x (f x y)
   intro Q
   have := budget (f:=f) x (f x y) s Q
   have := b Q
   have pos : l.length≠0 := fun w => empty (List.eq_nil_of_length_eq_zero w)
   simp only [List.length_cons,t]
   split at * <;> omega

#print axioms flags
end
end Deletion.Relay
