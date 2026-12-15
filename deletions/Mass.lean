import EvenSplit
namespace Distance.Catalog
open Classical

theorem sumPerm {A : Type} {l r : List A} (h : l.Perm r) (f : A→Nat) :
 (l.map f).sum=(r.map f).sum := by
 induction h with
 | nil => rfl
 | cons _ _ ih => simp [ih]
 | swap => simp only [List.map_cons,List.sum_cons]; omega
 | trans _ _ u v => exact u.trans v

theorem sort {A : Type} (l : List A) (f : A→Nat) :
 ∃ s : List A, s.Perm l ∧ s.Pairwise (fun x y => f x≤f y) := by
 let g (x y : A) := decide (f x≤f y)
 have sorted := List.sorted_mergeSort (le:=g)
   (by intro a b c; simp [g]; omega) (by intro a b; simp [g]; omega) l
 exact ⟨_,List.mergeSort_perm l g,sorted.imp (fun h => of_decide_eq_true h)⟩

abbrev Swap := Nat × Code × Code

def left (b : Bool) (x : Swap) := tags b x.2.1
def right (b : Bool) (x : Swap) := tags b x.2.2

theorem mass {l : List Swap} (bi : Bool)
 (many : 2≤l.length)
 (valid : ∀ x∈l, x.2∈changes x.1)
 (no : ∀ x∈l, ∀ y∈l, copy x.2.1 y.2.2=false)
 (balance : (l.flatMap (left bi)).Perm (l.flatMap (right bi))) :
 (if l.length=2 ∧ (bi=false → ∀ x∈l, x.1=9) then 18 else 19)≤(l.map Prod.fst).sum := by
 apply Nat.le_of_not_gt
 intro small
 obtain ⟨s,p,h⟩ := sort l Prod.fst
 rw [←sumPerm p] at small
 rw [←p.length_eq] at many small
 simp only [←p.mem_iff] at small
 have a (x) (u : x∈s) := valid x (p.mem_iff.mp u)
 have ne (x) (u : x∈s) (y) (v : y∈s) := no x (p.mem_iff.mp u) y (p.mem_iff.mp v)
 have eq := ((p.flatMap_right _).trans balance).trans (p.flatMap_right _).symm
 clear valid no balance p
 match s with
 | [] | [_] => simp at many
 | [x,y] =>
   have A := a x (by simp)
   have B := a y (by simp)
   simp at small
   simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at eq
   have order := (List.pairwise_cons.mp h).1 _ List.mem_cons_self
   have bound : x.1+y.1≤17 := by
     split at small
     · omega
     next bad =>
       have z : bi=false := by cases bi <;> simp_all
       subst bi
       by_cases big : x.1+y.1=18
       · obtain ⟨u,v⟩ := evenSplit A B order big eq
         simp [u,v] at bad
       omega
   have v := twoCase A B order bound bi eq
   rw [ne x (by simp) y (by simp)] at v; contradiction
 | [x,y,z] =>
   have A := a x (by simp)
   have B := a y (by simp)
   have C := a z (by simp)
   simp at small
   simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at eq
   have u := List.pairwise_cons.mp h
   have v := tripleCase A B C (u.1 _ List.mem_cons_self)
     ((List.pairwise_cons.mp u.2).1 _ List.mem_cons_self) (by omega) bi eq
   simp [ne x (by simp) y (by simp),ne x (by simp) z (by simp),
     ne y (by simp) x (by simp),ne y (by simp) z (by simp),
     ne z (by simp) x (by simp),ne z (by simp) y (by simp)] at v
 | x::y::z::w::r =>
   have := atLeast (a x (by simp))
   have := atLeast (a y (by simp))
   have := atLeast (a z (by simp))
   have := atLeast (a w (by simp))
   simp only [List.map_cons,List.sum_cons] at small; split at small <;> omega

#print axioms mass
end Distance.Catalog
