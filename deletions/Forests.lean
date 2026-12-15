import Overlap
import Charts
namespace Distance
open Classical
noncomputable section

variable {A B C : Type}

theorem unmatched (l : List A) (r : List B) (f : A → C) (g : B → C) :
 ∃ s i t j, l.Perm (s++i) ∧ r.Perm (t++j) ∧ (s.map f).Perm (t.map g) ∧
   ∀ x∈i, ∀ y∈j, f x≠g y := by
 induction k : l.length using Nat.strongRecOn generalizing l r with
 | ind k ih =>
   by_cases e : ∃ a∈l, ∃ b∈r, f a=g b
   · obtain ⟨a,u,b,v,z⟩ := e
     obtain ⟨l',p⟩ := extract u
     obtain ⟨r',q⟩ := extract v
     have m := p.length_eq
     rw [List.length_cons] at m
     obtain ⟨s,i,t,j,h,w,r,d⟩ := ih l'.length (by omega) l' r' rfl
     refine ⟨a::s,i,b::t,j,p.trans (h.cons _),q.trans (w.cons _),?_,d⟩
     rw [List.map_cons,List.map_cons,z]; exact r.cons _
   · exact ⟨[],l,[],r,.refl _,.refl _,.refl _,fun a u b v z => e ⟨a,u,b,v,z⟩⟩

theorem choosePart {l r : List A} (f : A→B) (h : ¬l.Perm r) :
 ∃ b : B, ¬(l.filter (fun x => decide (f x=b))).Perm (r.filter (fun x => decide (f x=b))) := by
 obtain ⟨a,p⟩ := Classical.not_forall.mp (mt List.perm_iff_count.mpr h)
 have q (u : List A) : (u.filter (fun x => decide (f x=f a))).count a=u.count a := by
   induction u with
   | nil => rfl
   | cons x u ih =>
     by_cases e : x=a
     · subst x; simp [List.count_cons,ih]
     by_cases w : f x=f a <;> simp [List.count_cons,w,e,ih]
 exact ⟨f a,fun e => p (by rw [←q l,←q r]; exact List.perm_iff_count.mp e a)⟩

theorem peel {l r i j : List A} (h : (l++i).Perm (r++j)) (e : l.Perm r) : i.Perm j :=
 (List.perm_append_left_iff l).mp (h.trans (e.symm.append_right _))

theorem Gap.pad {l r i j : List A} {d} (h : Gap d i j) (e : l.Perm r) :
 Gap d (l++i) (r++j) := by
 obtain ⟨p,g⟩ := h
 exact ⟨p,by rw [hitAdd,hitAdd,hitEq e]; omega⟩

theorem filterNodes (l : List A) (f : A→List B) (p : A→Bool) (q : B→Bool)
 (h : ∀ a∈l, ∀ b∈f a, q b=p a) :
 (l.filter p).flatMap f=(l.flatMap f).filter q := by
 induction l with
 | nil => rfl
 | cons a l ih =>
   have g := ih (fun x u => h x (List.mem_cons_of_mem _ u))
   rw [List.filter_cons,List.flatMap_cons,List.filter_append]
   split
   · rename_i e
     rw [List.flatMap_cons,g,List.filter_eq_self.mpr (fun x u => (h a List.mem_cons_self x u).trans e)]
   · rename_i e
     rw [g,List.filter_eq_nil_iff.mpr (fun x u k => e ((h a List.mem_cons_self x u).symm.trans k)),
        List.nil_append]

namespace Tree
variable {V W : Type} (T : Tree V) (U : Tree W)

def forest (n) (l : List V) := l.flatMap (T.cluster n)
def children (l : List V) := l.flatMap T.kids
def band (l : List V) (k : Nat) := ∀ x∈l, T.ecc x=k

theorem nextBand {l k} (h : T.band l k) : T.band (T.children l) (k+1) := by
 intro y e
 obtain ⟨x,u,v⟩ := List.mem_flatMap.mp e
 rw [←(T.kid.mp v).2,h x u]

theorem forestFilter {l k} (h : T.band l k) (n) (p : Label n → Bool) :
 T.forest n (l.filter (p ∘ T.shade n)) =
 (T.forest n l).filter (p ∘ ancestor k n) := by
 apply filterNodes
 intro x e z f
 obtain ⟨y,v,rfl⟩ := List.mem_map.mp f
 simp only [Function.comp_apply,←h x e,T.cutShade (T.subMem.mp v)]

theorem clusterLen (n x) : (T.cluster n x).length=T.size x := by
 rw [cluster,List.length_map]; rfl

theorem expand (n l) :
 (T.forest n l).Perm (l.map (T.shade n) ++ T.forest n (T.children l)) := by
 have p (x) : (T.cluster n x).Perm (T.shade n x :: T.forest n (T.kids x)) := by
   have u := (T.allBelow x).map (T.shade n)
   rw [List.map_cons,List.map_flatMap] at u; exact u
 induction l with
 | nil => exact .refl _
 | cons a l ih =>
   have g : T.forest n (T.children (a::l)) = T.forest n (T.kids a) ++ T.forest n (T.children l) := by
     simp [forest,children]
   rw [g,List.map_cons,List.cons_append]
   change (T.cluster n a ++ T.forest n l).Perm _
   apply ((p a).append ih).trans
   rw [List.cons_append,←List.append_assoc,←List.append_assoc,List.perm_cons]
   exact List.perm_append_comm.append_right _

theorem oneForest (n x) : T.forest n [x]=T.cluster n x := by simp [forest]

variable {T U} {n : Nat} {l : List V} {r : List W}

theorem previous (h : (l.map (T.shade (n+1))).Perm (r.map (U.shade (n+1)))) :
 (l.map (T.shade n)).Perm (r.map (U.shade n)) :=
 mapped h _ _ (fun _ _ _ _ e => old e)

theorem childrenEq (h : (l.map (T.shade (n+1))).Perm (r.map (U.shade (n+1)))) :
 (T.forest n (T.children l)).Perm (U.forest n (U.children r)) := by
 have e : (T.forest n l).Perm (U.forest n r) :=
   transport h _ _ (fun _ _ _ _ e => localEq e)
 exact peel (((T.expand _ _).symm.trans e).trans (U.expand _ _)) (previous h)

theorem immediate {k} (b : T.band l k) (c : U.band r k)
 (e : (T.forest n l).Perm (U.forest n r)) : (l.map (T.shade n)).Perm (r.map (U.shade n)) := by
 have aux {A : Type} (S : Tree A) (s) (a : S.band s k) :
     ((S.forest n s).filter (fun z => decide (height n z=k))).Perm (s.map (S.shade n)) := by
   have p := (S.expand n s).filter (fun z => decide (height n z=k))
   have w : ((S.forest n (S.children s)).filter (fun z => decide (height n z=k)))=[] := by
     apply List.filter_eq_nil_iff.mpr
     intro z u
     obtain ⟨x,f,g⟩ := List.mem_flatMap.mp u
     obtain ⟨y,h,rfl⟩ := List.mem_map.mp g
     have := S.nextBand a x f
     have v := S.subMem.mp h
     unfold below at v
     simp only [S.heightShade,decide_eq_true_eq]; omega
   have t : (s.map (S.shade n)).filter (fun z => decide (height n z=k))=s.map (S.shade n) := by
     apply List.filter_eq_self.mpr
     intro z f; obtain ⟨x,h,rfl⟩ := List.mem_map.mp f
     simp [S.heightShade,a x h]
   rw [List.filter_append,t,w,List.append_nil] at p; exact p
 exact ((aux T l b).symm.trans (e.filter _)).trans (aux U r c)

end Tree
end
end Distance
