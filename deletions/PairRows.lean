import Mass
import Bags
namespace Distance.Catalog
open Classical
variable {A B : Type} {l : List A} {r : List B}
 {f : A → Code} {g : B → Code} {p : A → Nat} {q : B → Nat}

def Good (f : A → Code) (p : A → Nat) (l : List A) :=
 ∀ x∈l, f x∈trees (p x) ∧ (f x).d % 31=p x

theorem combine (bi : Bool)
 (hf : Good f p l) (hg : Good g q r)
 (no : ∀ x∈l, ∀ y∈r, copy (f x) (g y)=false)
 (h : (l.map (fun x => (f x).d)).Perm (r.map (fun y => (g y).d))) :
 ∃ s : List Swap, s.length=l.length ∧ s.map Prod.fst=l.map p ∧
   (∀ z∈s, z.2∈changes z.1 ∧ (∃ x∈l, z.2.1=f x) ∧ ∃ y∈r, z.2.2=g y) ∧
   (s.flatMap (left bi)).Perm (l.flatMap (fun x => tags bi (f x))) ∧
   (s.flatMap (right bi)).Perm (r.flatMap (fun y => tags bi (g y))) := by
 induction l generalizing r with
 | nil =>
   have := h.length_eq
   simp only [List.length_map,List.length_nil] at this
   subst_vars
   have u := List.eq_nil_of_length_eq_zero this.symm
   subst r
   exact ⟨[],rfl,rfl,by simp,.refl _,.refl _⟩
 | cons a l ih =>
   obtain ⟨b,t,pr,d,e⟩ := takeMatch h
   have j (y) (v : y∈t) := pr.mem_iff.mpr (List.mem_cons_of_mem b v)
   have k : b∈r := pr.mem_iff.mpr List.mem_cons_self
   have x := hf a List.mem_cons_self
   have y := hg b k
   have cost : q b=p a := y.2.symm.trans ((congrArg (·%31) d.symm).trans x.2)
   have ne : ¬(f a).rows.Perm (g b).rows := by
     intro z
     have := no a List.mem_cons_self b k
     rw [copy,beq_iff_eq.mpr d,List.isPerm_iff.mpr z] at this; contradiction
   obtain ⟨s,w,u,v,pl,pt⟩ := ih
     (fun x h => hf x (by simp [h])) (fun y h => hg y (j y h))
     (fun x a y b => no x (by simp [a]) y (j y b)) e
   refine ⟨(p a,f a,g b)::s,by simp [w],by simp [u],?_,?_,?_⟩
   · intro z m
     rcases List.mem_cons.mp m with rfl|m
     · exact ⟨changeMem x.1 (cost ▸ y.1) d ne,⟨a,List.mem_cons_self,rfl⟩,b,k,rfl⟩
     obtain ⟨c,⟨i,m,h⟩,j',o,t'⟩ := v z m
     exact ⟨c,⟨i,by simp [m],h⟩,j',j j' o,t'⟩
   · exact pl.append_left _
   · exact (pt.append_left (tags bi (g b))).trans (pr.flatMap_right (fun y => tags bi (g y))).symm

theorem costBound (bi : Bool)
 (hf : Good f p l) (hg : Good g q r) (many : 2≤l.length)
 (no : ∀ x∈l, ∀ y∈r, copy (f x) (g y)=false)
 (h : (l.map (fun x => (f x).d)).Perm (r.map (fun y => (g y).d)))
 (e : (l.flatMap (fun x => tags bi (f x))).Perm (r.flatMap (fun y => tags bi (g y)))) :
 (if l.length=2 ∧ (bi=false → ∀ x∈l, p x=9) then 18 else 19)≤(l.map p).sum := by
 obtain ⟨s,w,u,v,pl,pr⟩ := combine bi hf hg no h
 have same : (∀ x∈l, p x=9) ↔ (∀ y∈s, y.1=9) := by
   constructor
   · intro z y i
     obtain ⟨x,h,g⟩ := List.mem_map.mp (u ▸ List.mem_map.mpr ⟨y,i,rfl⟩ : y.1∈l.map p)
     exact g.symm.trans (z _ h)
   · intro z x i
     obtain ⟨y,h,g⟩ := List.mem_map.mp (u.symm ▸ List.mem_map.mpr ⟨x,i,rfl⟩ : p x∈s.map Prod.fst)
     exact g.symm.trans (z _ h)
 simp only [←u,←w,same]
 refine mass bi (by omega) (fun x a => (v x a).1) ?_ ((pl.trans e).trans pr.symm)
 intro x a y b
 obtain ⟨i,j,k⟩ := (v x a).2.1
 obtain ⟨l,m,t⟩ := (v y b).2.2
 rw [k,t]; exact no i j l m

#print axioms costBound
end Distance.Catalog
