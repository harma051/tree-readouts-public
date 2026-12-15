import ShortCycles
namespace Distance.Profile
open Classical
variable {l r : List Edge} {a b c D : Nat}

def Balanced (l : List Edge) := (l.map Prod.fst).Perm (l.map Prod.snd)
def Reverse (l : List Edge) := l.Perm (l.map Prod.swap)
def pairs (r : List Edge) := r.flatMap fun x => [x,x.swap]

theorem paired (r : List Edge) : Reverse (pairs r) ∧ (pairs r).length=2*r.length := by
 induction r with
 | nil => exact ⟨.refl _,rfl⟩
 | cons z r ih =>
   rcases z with ⟨a,b⟩
   constructor
   · change ((a,b)::(b,a)::pairs r).Perm ((b,a)::(a,b)::(pairs r).map Prod.swap)
     exact (List.Perm.swap _ _ _).trans ((ih.1.cons _).cons _)
   · change ((a,b)::(b,a)::pairs r).length=_
     rw [List.length_cons,List.length_cons,List.length_cons,ih.2]; omega

theorem Balanced.perm (p : Balanced l) (q : l.Perm r) : Balanced r :=
 ((q.map _).symm.trans p).trans (q.map _)

theorem Clear.perm (p : Clear l) (q : l.Perm r) : Clear r :=
 fun _ _ i j => p _ _ (q.mem_iff.mpr i) (q.mem_iff.mpr j)

theorem Clear.tail {x} (p : Clear (x::l)) : Clear l :=
 fun _ _ i j => p _ _ (List.mem_cons_of_mem _ i) (List.mem_cons_of_mem _ j)

theorem Clear.head (p : Clear ((a,b)::l)) : a≠b := by
 intro z; subst b; exact p a a List.mem_cons_self List.mem_cons_self

theorem Clear.turn (p : Clear ((a,b)::(b,c)::l)) : a≠c := by
 intro z; subst c; exact p a b List.mem_cons_self (by simp)

theorem reducePairs (p : Balanced l) (ne : ∀ a b, (a,b)∈l → a≠b) :
 ∃ s t, l.Perm (s++pairs t) ∧ Balanced s ∧ Clear s := by
 induction n : l.length using Nat.strongRecOn generalizing l with
 | ind n ih =>
   by_cases h : Clear l
   · exact ⟨l,[],by simp [pairs],p,h⟩
   unfold Clear at h
   obtain ⟨a,h⟩ := Classical.not_forall.mp h
   obtain ⟨b,h⟩ := Classical.not_forall.mp h
   obtain ⟨i,j⟩ := Classical.not_imp.mp h
   have g : (b,a)∈l := Classical.byContradiction j
   obtain ⟨r,u⟩ := extract i
   have w : (b,a)∈r := (List.mem_cons.mp (u.mem_iff.mp g)).resolve_left
     (fun z => ne a b i (Prod.mk.inj z).2)
   obtain ⟨s,v⟩ := extract w
   have q := u.trans (v.cons _)
   have bal := p.perm q
   have m : Balanced s := peel (l:=[a,b]) (r:=[b,a])
     (i:=s.map Prod.fst) (j:=s.map Prod.snd) bal (.swap _ _ _)
   have f := q.length_eq
   rw [List.length_cons,List.length_cons] at f
   obtain ⟨x,y,t,z,k⟩ := ih s.length (by omega) m
     (fun _ _ e => ne _ _ (q.mem_iff.mpr (by simp [e]))) rfl
   refine ⟨x,(a,b)::y,?_,z,k⟩
   apply q.trans
   apply ((t.cons _).cons _).trans
   exact List.perm_append_comm (l₁:=[(a,b),(b,a)]) (l₂:=x) |>.append_right (pairs y) |>.trans
     (by simp [pairs])

theorem pairedSome (f : Fit D l) (p : Balanced l) (h : Clear l) : l=[] := by
 obtain ⟨s,q,w⟩ := Catalog.sort l Prod.fst
 cases s with
 | nil => exact (List.Perm.nil_eq q).symm
 | cons z s =>
   rcases z with ⟨a,b⟩
   have min (v : Edge) (i : v∈l) : a≤v.1 := by
     rcases List.mem_cons.mp (q.mem_iff.mpr i) with rfl|j
     · exact Nat.le_refl _
     · exact (List.pairwise_cons.mp w).1 _ j
   have i : (a,b)∈l := q.mem_iff.mp List.mem_cons_self
   have low (k) (r : (a,k)∈l ∨ (k,a)∈l) : a+k=D+2 := by
     rcases r with r|r
     · obtain ⟨x,_,_,_,e⟩ := f _ _ r
       exact e.resolve_right (fun z => by have t : a≤a-1 := min _ z; omega)
     · obtain ⟨_,x,_,_,e⟩ := f _ _ r
       rcases e with g|g
       · omega
       obtain ⟨v,j,u⟩ := List.mem_map.mp (p.mem_iff.mpr (List.mem_map.mpr ⟨_,g,rfl⟩))
       have := min v j; change v.1=a-1 at u; omega
   obtain ⟨⟨c,d⟩,j,u⟩ := List.mem_map.mp (p.mem_iff.mp (List.mem_map.mpr ⟨_,i,rfl⟩))
   change d=a at u; subst d
   have := low _ (.inl i)
   have := low _ (.inr j)
   obtain rfl : c=b := by omega
   exact False.elim (h _ _ i j)

end Distance.Profile
