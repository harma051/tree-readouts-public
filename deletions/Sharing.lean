import NarrowTrees
namespace Distance
open Classical
noncomputable section

/-- One branch row with the root stripped. 'front' lists the immediate
    children, and 'body' includes all descendants, children included. -/
structure Pool (A B C : Type) (l : List A) (r : List B) (d s k : Nat) where
 f : A → List C
 g : B → List C
 front : A → List C
 back : B → List C
 clip : C → C
 projL : ∀ a∈l, ∀ c∈f a, clip c∈front a
 projR : ∀ b∈r, ∀ c∈g b, clip c∈back b
 prefixL : ∀ a∈l, ∃ t, (f a).Perm (front a++t)
 prefixR : ∀ b∈r, ∃ t, (g b).Perm (back b++t)
 sizeL : ∀ a∈l, (f a).length=s
 sizeR : ∀ b∈r, (g b).length=s
 widthL : ∀ a∈l, (front a).length=k
 widthR : ∀ b∈r, (back b).length=k
 total : (l.flatMap f).Perm (r.flatMap g)
 roots : (l.flatMap front).Perm (r.flatMap back)
 far : ∀ a∈l, ∀ b∈r, Gap d (f a) (g b)
 /-- After pairing all but one child, the previous inventories force
     the last two children to have the same new label. -/
 last : ∀ a∈l, ∀ b∈r, ∀ x y t, (front a).Perm (x::t) → (back b).Perm (y::t) → x=y

variable {A B C : Type} {l : List A} {r : List B} {d s k : Nat}

theorem Gap.onlyLeft {L R : List C} (h : Gap d L R) :
 ∃ p, hits p R+d ≤ hits p L ∧ ∀ c, p c=true → c∈L := by
 obtain ⟨p,e⟩ := h
 refine ⟨fun z => p z && decide (z∈L),?_,by simp⟩
 have a := (hitInter p (fun z => decide (z∈L)) R).2.1
 have b := (hitInter p (fun z => decide (z∈L)) L).1
 have g : hits (fun z => decide (z∈L)) L=L.length := by
   rw [hits,List.filter_eq_self.mpr (fun _ i => decide_eq_true i)]
 omega

namespace Pool
variable (P : Pool A B C l r d s k)
include P

/-- A row must meet another partner even after one partner is excluded. -/
theorem meet (pos : 0<d) {a b t} (i : a∈l) (q : r.Perm (b::t)) :
 ∃ w∈t, ∃ c∈P.front a, c∈P.back w := by
 obtain ⟨p,v,u⟩ := (P.far a i b (q.mem_iff.mpr List.mem_cons_self)).onlyLeft
 obtain ⟨m,o⟩ := extract i
 have e := hitEq (((o.flatMap_right _).symm.trans P.total).trans (q.flatMap_right _)) p
 rw [List.flatMap_cons,List.flatMap_cons,hitAdd,hitAdd] at e
 have g : (t.flatMap P.g).filter p ≠ [] := by
   intro z
   have : hits p (t.flatMap P.g)=0 := by rw [hits,z]; rfl
   omega
 obtain ⟨c,h⟩ : ∃ c, c∈(t.flatMap P.g).filter p := by
   cases f : (t.flatMap P.g).filter p with
   | nil => contradiction
   | cons => exact ⟨_,List.mem_cons_self⟩
 obtain ⟨w,j,b'⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
 exact ⟨w,j,P.clip c,P.projL _ i _ (u _ (List.mem_filter.mp h).2),
   P.projR _ (q.mem_iff.mpr (List.mem_cons_of_mem _ j)) _ b'⟩

theorem twoMeet (pos : 0<d) {a b w} (i : a∈l) (q : r.Perm [b,w]) :
 ∃ c∈P.front a, c∈P.back b := by
 obtain ⟨z,j,g⟩ := P.meet pos i (q.trans (List.Perm.swap _ _ []))
 obtain rfl := List.mem_singleton.mp j
 exact g

theorem binary (cap : k≤2) {a b c} (i : a∈l) (j : b∈r)
 (h : c∈P.front a) (g : c∈P.back b) : (P.front a).Perm (P.back b) := by
 obtain ⟨v,p⟩ := extract h
 obtain ⟨w,q⟩ := extract g
 have e := p.length_eq
 have z := q.length_eq
 rw [P.widthL _ i,List.length_cons] at e
 rw [P.widthR _ j,List.length_cons] at z
 cases v with
 | nil =>
   obtain rfl := List.eq_nil_of_length_eq_zero (show w.length=0 by simp at e; omega)
   exact p.trans q.symm
 | cons x v =>
   rw [List.length_cons] at e
   obtain rfl := List.eq_nil_of_length_eq_zero (show v.length=0 by omega)
   obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (show w.length=1 by omega)
   have f := P.last a i b j x y [c] (p.trans (.swap _ _ [])) (q.trans (.swap _ _ []))
   subst y
   exact p.trans q.symm

theorem enough (pos : 0<d) (cap : k≤2) (many : 2≤r.length) {a} (i : a∈l) :
 2≤(r.filter (fun b => decide ((P.front a).Perm (P.back b)))).length := by
 let f := fun b => decide ((P.front a).Perm (P.back b))
 have g : ∀ b t, r.Perm (b::t) → ∃ w∈t, f w=true := by
   intro b t p
   obtain ⟨w,j,c,s,h⟩ := P.meet pos i p
   exact ⟨_,j,decide_eq_true (P.binary cap i (p.mem_iff.mpr (List.mem_cons_of_mem _ j)) s h)⟩
 obtain ⟨b,t,p⟩ : ∃ b t, r.Perm (b::t) := by
   cases u : r with
   | nil => simp [u] at many
   | cons b t => exact ⟨b,t,.refl _⟩
 obtain ⟨w,j,z⟩ := g b t p
 obtain ⟨l',o⟩ := extract (p.mem_iff.mpr (List.mem_cons_of_mem _ j))
 obtain ⟨v,h,k⟩ := g _ _ o
 have m := List.length_pos_of_mem (List.mem_filter.mpr ⟨h,k⟩)
 change 2≤(r.filter f).length
 rw [(o.filter f).length_eq,List.filter_cons,if_pos z,List.length_cons]; omega

theorem binaryAll (pos : 0<d) (cap : k≤2) (many : 2≤r.length) (small : r.length≤3)
 {a b} (i : a∈l) (j : b∈r) : (P.front a).Perm (P.back b) := by
 obtain ⟨t,p⟩ := extract j
 obtain ⟨_,_,z,g,_⟩ := P.meet pos i p
 have w := P.widthL _ i
 have v := P.widthR _ j
 have non := List.length_pos_of_mem g
 obtain ⟨c,u⟩ : ∃ c, c∈P.back b := by
   cases q : P.back b with
   | nil => simp [q] at v; omega
   | cons => exact ⟨_,List.mem_cons_self⟩
 obtain ⟨x,o,h⟩ := List.mem_flatMap.mp (P.roots.mem_iff.mpr (List.mem_flatMap.mpr ⟨_,j,u⟩))
 let f := fun x y => decide ((P.front x).Perm (P.back y))
 have l1 : 2≤hits (f a) r := P.enough pos cap many i
 have l2 : 2≤hits (f x) r := P.enough pos cap many o
 have := (hitInter (f a) (f x) r).1
 have zz : (r.filter (fun y => f a y && f x y))≠[] := by
   intro eq
   unfold hits at *
   rw [eq,List.length_nil] at this; omega
 obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ zz
 obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hw).2
 exact (of_decide_eq_true s : (P.front a).Perm (P.back w)).trans
   ((of_decide_eq_true t : (P.front x).Perm (P.back w)).symm.trans (P.binary cap o j h u))

end Pool

theorem forcePart {u v w z : List C} (e : (u++v).Perm (w++z))
 (dis : ∀ x∈u, x∉w) : ∃ t, z.Perm (u++t) := by
 induction u generalizing z with
 | nil => exact ⟨z,.refl _⟩
 | cons x u ih =>
   have h := (List.mem_append.mp (e.mem_iff.mp (by simp))).resolve_left (dis x List.mem_cons_self)
   obtain ⟨l,p⟩ := extract h
   have q := (e.trans (p.append_left w)).trans List.perm_middle
   obtain ⟨t,s⟩ := ih q.cons_inv (fun a i => dis a (List.mem_cons_of_mem _ i))
   exact ⟨_,p.trans (s.cons _)⟩

namespace Pool
variable (P : Pool A B C l r d s k)
include P

theorem ternary (pos : 0<d) (cap : k≤3) {a c b w}
 (p : l.Perm [a,c]) (q : r.Perm [b,w]) :
 ∃ z, (∀ x∈l, z∈P.front x) ∧ (∀ y∈r, z∈P.back y) := by
 have i := p.mem_iff.mpr List.mem_cons_self
 have j := q.mem_iff.mpr List.mem_cons_self
 have o : w∈r := q.mem_iff.mpr (by simp)
 have eq := (((p.flatMap_right P.front).symm.trans P.roots).trans (q.flatMap_right P.back))
 simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at eq
 have branch : (P.front a).Perm (P.back b) ∨ (P.front a).Perm (P.back w) := by
   obtain ⟨v,f,t,g,L,R,h,dis⟩ := unmatched (P.front a) (P.back b) id id
   simp only [List.map_id,id_eq] at h dis
   have z := L.length_eq
   have u := R.length_eq
   rw [P.widthL _ i,List.length_append] at z
   rw [P.widthR _ j,List.length_append] at u
   have len := h.length_eq
   by_cases nil : f.length=0
   · have r1 := List.eq_nil_of_length_eq_zero nil
     have r2 := List.eq_nil_of_length_eq_zero (show g.length=0 by omega)
     rw [r1,List.append_nil] at L; rw [r2,List.append_nil] at R
     exact .inl ((L.trans h).trans R.symm)
   have two : 2≤f.length := by
     apply Nat.le_of_not_lt
     intro small
     obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (show f.length=1 by omega)
     obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (show g.length=1 by omega)
     have r1 := L.trans List.perm_append_comm
     have r2 := (R.trans List.perm_append_comm).trans (h.symm.cons y)
     exact dis _ List.mem_cons_self _ List.mem_cons_self (P.last _ i _ j x y v r1 r2)
   have live : v≠[] := by
     intro no
     obtain ⟨x,a1,b1⟩ := P.twoMeet pos i q
     have r1 := List.eq_nil_of_length_eq_zero (by simp [no] at len; omega : t.length=0)
     rw [no,List.nil_append] at L
     rw [r1,List.nil_append] at R
     exact dis x (L.mem_iff.mp a1) x (R.mem_iff.mp b1) rfl
   have m := (((L.symm.append_right _).trans eq).trans (R.append_right _))
   rw [List.append_assoc,List.append_assoc] at m
   obtain ⟨b',z'⟩ := forcePart (peel m h) (fun x e g => dis x e x g rfl)
   have w1 := z'.length_eq
   rw [P.widthR _ o,List.length_append] at w1
   have : 0<v.length := Nat.pos_of_ne_zero (fun t => live (List.eq_nil_of_length_eq_zero t))
   obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (show v.length=1 by omega)
   obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (show b'.length=1 by omega)
   have r2 := z'.trans List.perm_append_comm
   have a1 := P.last _ i _ o x y f L r2
   subst y
   exact .inr (L.trans r2.symm)
 rcases branch with e|e
 · obtain ⟨z,g,r⟩ := P.twoMeet pos i (q.trans (.swap _ _ []))
   have f := peel eq e
   refine ⟨z,fun x v => ?_,fun y v => ?_⟩
   · rcases (show x=a ∨ x=c by simpa using p.mem_iff.mp v) with rfl|rfl
     · exact g
     · exact f.mem_iff.mpr r
   · rcases (show y=b ∨ y=w by simpa using q.mem_iff.mp v) with rfl|rfl
     · exact e.mem_iff.mp g
     · exact r
 · obtain ⟨z,g,r⟩ := P.twoMeet pos i q
   have f := peel (eq.trans List.perm_append_comm) e
   refine ⟨z,fun x v => ?_,fun y v => ?_⟩
   · rcases (show x=a ∨ x=c by simpa using p.mem_iff.mp v) with rfl|rfl
     · exact g
     · exact f.mem_iff.mpr r
   · rcases (show y=b ∨ y=w by simpa using q.mem_iff.mp v) with rfl|rfl
     · exact r
     · exact e.mem_iff.mp g

end Pool
end
end Distance
