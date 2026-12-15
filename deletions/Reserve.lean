import Sharing
namespace Distance
open Classical
noncomputable section
variable {A B C : Type} {l : List A} {r : List B} {d s k : Nat}

theorem peelAll {f g : A → List C} {u : List C}
 (e : ∀ x∈l, (f x).Perm (u++g x)) :
 (l.flatMap f).Perm ((List.replicate l.length u).flatten ++ l.flatMap g) := by
 induction l with
 | nil => exact .refl _
 | cons a l ih =>
   rw [List.length_cons,List.replicate_succ,List.flatten_cons,List.flatMap_cons,List.flatMap_cons]
   apply ((e a List.mem_cons_self).append (ih (fun x i => e _ (List.mem_cons_of_mem _ i)))).trans
   simp only [List.append_assoc]
   simpa only [List.append_assoc] using
     (((List.perm_append_comm (l₁:=g a) (l₂:=(List.replicate l.length u).flatten)).append_right
       (l.flatMap g)).append_left u)

/-- Remove a common multiset from every row before applying the overlap
    inequality. This charges the same entries once per root. -/
theorem removeCore {f : A → List C} {u : List C}
 (h : ∀ x∈l, ∃ t, (f x).Perm (u++t)) :
 ∃ g : A → List C, (∀ x∈l, (f x).Perm (u++g x)) ∧
 (l.flatMap f).Perm ((List.replicate l.length u).flatten ++ l.flatMap g) := by
 have all (x) : ∃ t, x∈l → (f x).Perm (u++t) := by
   by_cases i : x∈l
   · obtain ⟨t,p⟩ := h _ i; exact ⟨t,fun _ => p⟩
   · exact ⟨[],fun j => False.elim (i j)⟩
 let g := fun x => Classical.choose (all x)
 have e (x) (i : x∈l) : (f x).Perm (u++g x) := Classical.choose_spec (all x) i
 refine ⟨g,e,?_⟩
 change (l.flatMap f).Perm ((List.replicate l.length u).flatten ++ l.flatMap g)
 exact peelAll e

namespace Pool
variable (P : Pool A B C l r d s k)
include P

theorem reserve (len : l.length=r.length) {a} (i : a∈l) (u : List C)
 (left : ∀ x∈l, ∃ t, (P.f x).Perm (u++t))
 (right : ∀ y∈r, ∃ t, (P.g y).Perm (u++t)) :
 4*d+l.length*u.length≤l.length*s := by
 obtain ⟨f,h,p⟩ := removeCore left
 obtain ⟨g,o,q⟩ := removeCore right
 rw [←len] at q
 have eq := peel ((p.symm.trans P.total).trans q) (.refl _)
 have width (x) (v : x∈l) : s=u.length+(f x).length := by
   rw [←P.sizeL x v,(h _ v).length_eq,List.length_append]
 have b := quadruple (d:=d) (s:=s-u.length) (List.ne_nil_of_mem i) len eq (by
   intro x j; rw [width _ j,Nat.add_sub_cancel_left]) (by
   intro x j y w
   obtain ⟨z,t⟩ := (P.far _ j _ w).change (h _ j) (o _ w)
   rw [hitAdd,hitAdd] at t
   exact ⟨z,by omega⟩)
 have e : s-u.length+u.length=s := by have := width a i; omega
 exact Nat.le_trans (Nat.add_le_add_right b _) (by rw [←Nat.mul_add,e]; exact Nat.le_refl _)

theorem oneMore (pos : 0<d) (cap : k≤3) (two : l.length=2) (len : l.length=r.length) :
 4*d+2≤l.length*s := by
 obtain ⟨a,c,p⟩ : ∃ a c, l.Perm [a,c] := by
   match l with
   | [a,c] => exact ⟨a,c,.refl _⟩
   | [] | [_] | _::_::_::_ => simp at two
 obtain ⟨b,w,q⟩ : ∃ b w, r.Perm [b,w] := by
   have u : r.length=2 := by omega
   match r with
   | [b,w] => exact ⟨b,w,.refl _⟩
   | [] | [_] | _::_::_::_ => simp at u
 obtain ⟨z,g,h⟩ := P.ternary pos cap p q
 have o := P.reserve len (p.mem_iff.mpr List.mem_cons_self) [z] (by
   intro x i
   obtain ⟨t,f⟩ := P.prefixL _ i
   exact extract (f.mem_iff.mpr (List.mem_append_left _ (g _ i)))) (by
   intro y i
   obtain ⟨t,f⟩ := P.prefixR _ i
   exact extract (f.mem_iff.mpr (List.mem_append_left _ (h _ i))))
 rw [List.length_singleton,Nat.mul_one] at o; omega

theorem allMore (pos : 0<d) (cap : k≤2) (len : l.length=r.length)
 (many : 2≤r.length) (small : r.length≤3) :
 4*d+l.length*k≤l.length*s ∧
 ∀ a∈l, ∀ b∈r, (P.front a).Perm (P.back b) := by
 obtain ⟨a,i⟩ := List.exists_mem_of_ne_nil l (by intro h; rw [h,List.length_nil] at len; omega)
 obtain ⟨b,j⟩ := List.exists_mem_of_ne_nil r (by intro h; simp [h] at many)
 have f {a b} (i : a∈l) (j : b∈r) := P.binaryAll pos cap many small i j
 refine ⟨?_,fun _ u _ v => f u v⟩
 rw [←P.widthL _ i]
 apply P.reserve len i
 · intro x t
   obtain ⟨z,h⟩ := P.prefixL _ t
   exact ⟨_,h.trans (((f t j).trans (f i j).symm).append_right _)⟩
 · intro y t
   obtain ⟨z,h⟩ := P.prefixR _ t
   exact ⟨_,h.trans ((f i t).symm.append_right _)⟩

theorem estimate (wide : Bool) (pos : 4≤d) (cap : k≤Tree.slots wide)
 (len : l.length=r.length) (many : 2≤l.length) :
 4*d+(if wide then 4 else 6) ≤ l.length*(s+1) ∨
 (wide=false ∧ k=1 ∧ ∀ a∈l, ∀ b∈r, (P.front a).Perm (P.back b)) := by
 obtain ⟨a,i⟩ := List.exists_mem_of_ne_nil l (by intro h; simp [h] at many)
 obtain ⟨b,j⟩ := List.exists_mem_of_ne_nil r (by intro h; rw [h,List.length_nil] at len; omega)
 obtain ⟨t,p⟩ := extract i
 obtain ⟨u,q⟩ := extract j
 obtain ⟨_,_,z,g,_⟩ := P.meet (by omega) i q
 have := List.length_pos_of_mem g
 rw [P.widthL _ i] at this
 obtain ⟨f,h⟩ := intersection (P.f a) P.g r d (P.far _ i)
 have pay : l.length*d+s≤l.length*s := by
   rw [←hitEq P.total,hitEq (p.flatMap_right P.f),List.flatMap_cons,hitAdd,P.sizeL _ i,←len] at h
   omega
 have bound : d≤s := by
   obtain ⟨v,e⟩ := P.far _ i _ j
   have u := hitBound v (P.f a)
   rw [P.sizeL _ i] at u; omega
 by_cases big : 4≤l.length
 · left
   have m : d<s := by
     by_cases e : d=s
     · rw [e] at pay; omega
     omega
   apply Nat.le_trans _ (Nat.mul_le_mul_right (s+1) big)
   split <;> omega
 rcases (show l.length=2 ∨ l.length=3 by omega) with two|three
 · cases wide
   · have r := P.allMore (by omega) cap len (by omega) (by omega)
     by_cases v : k=1
     · exact .inr ⟨rfl,v,r.2⟩
     · left; have := r.1; rw [two] at this ⊢; simp; omega
   · left
     have := P.oneMore (by omega) cap two len
     rw [two] at this ⊢; simp; omega
 · left
   rw [three] at pay ⊢
   cases wide
   · have w := (P.allMore (by omega) cap len (by omega) (by omega)).1
     rw [three] at w; simp; omega
   · simp; omega

#print axioms estimate
end Pool
end
end Distance
