import Bags
namespace Distance
open Classical
noncomputable section

variable {A B C D : Type}

def hits (p : A → Bool) (l : List A) := (l.filter p).length
def Gap (d : Nat) (l r : List A) : Prop := ∃ p, hits p r+d ≤ hits p l

theorem hitBound (p : A → Bool) (l : List A) : hits p l≤l.length :=
 List.filter_sublist.length_le

theorem hitEq {l r : List A} (e : l.Perm r) (p : A → Bool) : hits p l=hits p r :=
 (e.filter p).length_eq

theorem hitAdd (p : A → Bool) (l r) : hits p (l++r)=hits p l+hits p r := by
 simp [hits]

theorem hitTrue (l : List A) : hits (fun _ => true) l=l.length := by simp [hits]

theorem hitInter (p q : A→Bool) (l : List A) :
 hits p l+hits q l ≤ l.length+hits (fun i => p i && q i) l ∧
 hits (fun i => p i && q i) l ≤ hits p l ∧ hits (fun i => p i && q i) l ≤ hits q l := by
 unfold hits
 induction l with
 | nil => simp
 | cons a l ih =>
   cases hp : p a <;> cases hq : q a <;>
     simp only [List.filter_cons,hp,hq,Bool.false_and,Bool.true_and,Bool.false_eq_true,
       if_false,if_true,List.length_cons] <;> omega

theorem Gap.change {d : Nat} {l r s t : List A} (h : Gap d l r)
 (a : l.Perm s) (b : r.Perm t) : Gap d s t := by
 obtain ⟨p,e⟩ := h
 exact ⟨p,by rwa [←hitEq a,←hitEq b]⟩

theorem Gap.lift {d : Nat} {l r : List A} {p}
 (h : Gap d (l.filter p) (r.filter p)) : Gap d l r := by
 obtain ⟨q,e⟩ := h
 unfold hits at e
 rw [List.filter_filter,List.filter_filter] at e
 exact ⟨_,e⟩

theorem oneGap {l r : List A} (e : l.length=r.length) (h : ¬l.Perm r) : Gap 1 l r := by
 have z : ¬ ∀ i, l.count i=r.count i := mt List.perm_iff_count.mpr h
 obtain ⟨i,w⟩ := Classical.not_forall.mp z
 have split (s : List A) : hits (fun j => j==i) s=s.count i ∧
    hits (fun j => !(j==i)) s+s.count i=s.length := by
   unfold hits
   induction s with
   | nil => simp
   | cons a s ih =>
     by_cases v : a=i <;> simp [List.count_cons,v] at * <;> omega
 have := split l
 have := split r
 by_cases u : r.count i<l.count i
 · exact ⟨fun j => j==i,by omega⟩
 · exact ⟨fun j => !(j==i),by omega⟩

/-- The loss to an entire list is no greater than the sum of the losses
    to its individual entries. Here loss means the overlap missing from a
    chosen excess set. -/
theorem intersection (x : List C) (g : B→List C) (r : List B) (d : Nat)
 (e : ∀ j∈r, Gap d x (g j)) :
 ∃ p, hits p (r.flatMap g)+r.length*d+x.length ≤ hits p x+r.length*x.length := by
 induction r with
 | nil => exact ⟨fun _ => true,by rw [hitTrue,hitTrue]; simp⟩
 | cons b r ih =>
   obtain ⟨p,u⟩ := e b List.mem_cons_self
   obtain ⟨q,v⟩ := ih (fun i h => e i (List.mem_cons_of_mem _ h))
   refine ⟨fun i => p i && q i,?_⟩
   rw [List.flatMap_cons,hitAdd,List.length_cons,Nat.succ_mul,Nat.succ_mul]
   have := (hitInter p q (g b)).2.1
   have := (hitInter p q (r.flatMap g)).2.2
   have := (hitInter p q x).1
   omega

theorem lengthFlat {l : List A} {f : A→List C} {s : Nat} (e : ∀ i∈l, (f i).length=s) :
 (l.flatMap f).length=l.length*s := by
 induction l with
 | nil => simp
 | cons a l ih =>
   rw [List.flatMap_cons,List.length_append,e a List.mem_cons_self,
     ih (fun i h => e i (List.mem_cons_of_mem _ h)),List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- A balanced exchange of k disjoint types of common mass s, with every
    cross difference at least d, has total mass at least 4d. -/
theorem quadruple {l : List A} {r : List B} {f : A→List C} {g : B→List C} {s d : Nat}
 (z : l≠[]) (len : l.length=r.length) (eq : (l.flatMap f).Perm (r.flatMap g))
 (width : ∀ i∈l, (f i).length=s) (far : ∀ i∈l, ∀ j∈r, Gap d (f i) (g j)) :
 4*d ≤ l.length*s := by
 cases l with
 | nil => contradiction
 | cons a l =>
   have k := far a List.mem_cons_self
   obtain ⟨p,h⟩ := intersection (f a) g r d k
   have w := width a List.mem_cons_self
   rw [←hitEq eq,List.flatMap_cons,hitAdd,w] at h
   have z : d≤s := by
     cases r with
     | nil => simp at len
     | cons b r =>
       obtain ⟨t,u⟩ := k b List.mem_cons_self
       have := hitBound t (f a); omega
   have e : r.length*d+s≤r.length*s := by omega
   rw [len]
   have pos : 0<r.length := by rw [←len,List.length_cons]; omega
   by_cases u : 4≤r.length
   · exact Nat.mul_le_mul u z
   have casesK : r.length=1 ∨ r.length=2 ∨ r.length=3 := by omega
   rcases casesK with v|v|v <;> rw [v] at e ⊢ <;> omega

#print axioms quadruple
end
end Distance
