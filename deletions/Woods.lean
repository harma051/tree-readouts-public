import Tones
namespace Distance.Tree
open Classical
noncomputable section
variable {full : Bool}
variable {V W : Type} (T : Tree V) (U : Tree W) {k d : Nat}

theorem woodsFilter {l k} (h : T.band l k) (n) (p : Tone (n+1) → Bool) :
 T.woods full (n+1) (l.filter (p ∘ T.tone full (n+1))) =
 (T.woods full (n+1) l).filter (p ∘ clipTone k n) := by
 apply filterNodes
 intro x e z f
 obtain ⟨y,v,rfl⟩ := List.mem_map.mp f
 simp only [Function.comp_apply,←h x e,T.toneClip (full:=full) (T.subMem.mp v)]

theorem bundleLen (n x) : (T.bundle full n x).length=T.size x := by
 rw [bundle,List.length_map]; rfl

theorem woodsExpand (n l) :
 (T.woods full n l).Perm (l.map (T.tone full n) ++ T.woods full n (T.children l)) := by
 have p (x) : (T.bundle full n x).Perm (T.tone full n x :: T.woods full n (T.kids x)) := by
   have u := (T.allBelow x).map (T.tone full n)
   rw [List.map_cons,List.map_flatMap] at u; exact u
 induction l with
 | nil => exact .refl _
 | cons a l ih =>
   have g : T.woods full n (T.children (a::l)) = T.woods full n (T.kids a) ++ T.woods full n (T.children l) := by
     simp [woods,children]
   rw [g,List.map_cons,List.cons_append]
   change (T.bundle full n a ++ T.woods full n l).Perm _
   apply ((p a).append ih).trans
   rw [List.cons_append,←List.append_assoc,←List.append_assoc,List.perm_cons]
   exact List.perm_append_comm.append_right _

theorem oneWoods (n x) : T.woods full n [x]=T.bundle full n x := by simp [woods]

variable {T U} {n : Nat} {l : List V} {r : List W}

theorem tonePrev (h : (l.map (T.tone full (n+1))).Perm (r.map (U.tone full (n+1)))) :
 (l.map (T.tone full n)).Perm (r.map (U.tone full n)) :=
 mapped h _ _ (fun _ _ _ _ e => toneOld e)

theorem toneKids (h : (l.map (T.tone full (n+1))).Perm (r.map (U.tone full (n+1)))) :
 (T.woods full n (T.children l)).Perm (U.woods full n (U.children r)) := by
 have e : (T.woods full n l).Perm (U.woods full n r) :=
   transport h _ _ (fun _ _ _ _ e => toneLocal e)
 exact peel (((T.woodsExpand (full:=full) _ _).symm.trans e).trans (U.woodsExpand (full:=full) _ _)) (tonePrev h)

theorem toneImmediate {k} (b : T.band l k) (c : U.band r k)
 (e : (T.woods full n l).Perm (U.woods full n r)) : (l.map (T.tone full n)).Perm (r.map (U.tone full n)) := by
 have aux {A : Type} (S : Tree A) (s) (a : S.band s k) :
     ((S.woods full n s).filter (fun z => decide (altitude n z=k))).Perm (s.map (S.tone full n)) := by
   have p := (S.woodsExpand (full:=full) n s).filter (fun z => decide (altitude n z=k))
   have w : ((S.woods full n (S.children s)).filter (fun z => decide (altitude n z=k)))=[] := by
     apply List.filter_eq_nil_iff.mpr
     intro z u
     obtain ⟨x,f,g⟩ := List.mem_flatMap.mp u
     obtain ⟨y,h,rfl⟩ := List.mem_map.mp g
     have := S.nextBand a x f
     have v := S.subMem.mp h
     unfold below at v
     simp only [S.toneHeight (full:=full),decide_eq_true_eq]; omega
   have t : (s.map (S.tone full n)).filter (fun z => decide (altitude n z=k))=s.map (S.tone full n) := by
     apply List.filter_eq_self.mpr
     intro z f; obtain ⟨x,h,rfl⟩ := List.mem_map.mp f
     simp [S.toneHeight (full:=full),a x h]
   rw [List.filter_append,t,w,List.append_nil] at p; exact p
 exact ((aux T l b).symm.trans (e.filter _)).trans (aux U r c)

theorem trimTone (T : Tree V) (n x) :
 (T.bundle full n x).Perm (T.tone full n x :: T.woods full n (T.kids x)) := by
 have u := (T.allBelow x).map (T.tone full n)
 rw [List.map_cons,List.map_flatMap] at u; exact u

theorem trimToneLen (T : Tree V) (n x) :
 (T.woods full n (T.kids x)).length+1=T.size x := by
 rw [←T.bundleLen (full:=full) n,(T.trimTone (full:=full) n x).length_eq,List.length_cons]

/-- The common root in each histogram costs an additional vertex.
    Apply the overlap bound only to the remaining entries. -/
theorem tonePayRoots (hl : T.band l k) (hr : U.band r k)
 (lo : (T.woods full (n+1) l).Perm (U.woods full (n+1) r))
 (len : l.length=r.length) (many : 2≤l.length)
 (common : ∀ x∈l, ∀ y∈r, T.tone full (n+1) x=U.tone full (n+1) y)
 (far : ∀ x∈l, ∀ y∈r, Gap d (T.bundle full (n+1) x) (U.bundle full (n+1) y))
 (j : Nat) :
 4*d+l.length ≤ (T.woods full j l).length := by
 have live : ∃ a, a∈r := by
   cases r with
   | nil => rw [List.length_nil] at len; omega
   | cons a r => exact ⟨a,List.mem_cons_self⟩
 obtain ⟨a,h⟩ := live
 have width (b) (g : b∈l) := toneSize (common _ g _ h)
 have v := peel (((T.woodsExpand (full:=full) _ _).symm.trans lo).trans (U.woodsExpand (full:=full) _ _)) (toneImmediate hl hr lo)
 let f := fun x => T.woods full (n+1) (T.kids x)
 let g := fun y => U.woods full (n+1) (U.kids y)
 have v' : (l.flatMap f).Perm (r.flatMap g) := by
   unfold woods children at v
   rw [List.flatMap_assoc,List.flatMap_assoc] at v; exact v
 have w : ∀ x∈l, (f x).length=U.size a-1 := by
   intro x e
   unfold f; rw [←width _ e,←T.trimToneLen (full:=full) (n+1)]
   omega
 have bound := quadruple (d:=d) (by intro z; subst l; simp at many) len v' w (by
   intro x i y j
   obtain ⟨p,e⟩ := (far x i y j).change (T.trimTone (full:=full) _ _) (U.trimTone (full:=full) _ _)
   refine ⟨p,?_⟩
   rw [common x i y j] at e
   unfold hits at *
   rw [List.filter_cons,List.filter_cons] at e
   unfold f g; split at e
   · simp only [List.length_cons] at e; omega
   · exact e)
 rw [woods,lengthFlat (s:=U.size a) (fun b i => (T.bundleLen (full:=full) _ b).trans (width b i))]
 have pos := U.trimToneLen (full:=full) j a
 have eq : U.size a=U.size a-1+1 := by omega
 conv => rhs; rhs; rw [eq]
 rw [Nat.mul_succ]; omega

theorem tonePay (hl : T.band l k) (hr : U.band r k)
 (lo : (T.woods full (n+1) l).Perm (U.woods full (n+1) r))
 (len : l.length=r.length) (many : 2≤l.length)
 (common : ∀ x∈l, ∀ y∈r, T.tone full (n+1) x=U.tone full (n+1) y)
 (far : ∀ x∈l, ∀ y∈r, Gap d (T.bundle full (n+1) x) (U.bundle full (n+1) y))
 (j : Nat) :
 4*d+2 ≤ (T.woods full j l).length := by
 exact Nat.le_trans (Nat.add_le_add_left many _) (tonePayRoots hl hr lo len many common far j)

theorem woodsCost (T : Tree V) (l : List V) (j n) :
 (T.woods full j l).length=(T.woods full n l).length := by
 induction l with
 | nil => rfl
 | cons x l ih =>
   unfold woods at *
   rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,
     T.bundleLen (full:=full),T.bundleLen (full:=full),ih]

end
end Distance.Tree
