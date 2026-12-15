import Frame
namespace Distance.Tree
open Classical
noncomputable section
variable {V W A : Type} {T : Tree V} {U : Tree W} {f : V → A} {g : W → A}
 {l : List V} {r : List W} {d s k : Nat} {x : V} {y : W}

theorem hasRoom (h : T.size x<T.nodes.length) : (T.kids x).length+1≤T.deg x := by
 by_cases t : T.top x
 · by_cases m : ∀ a, T.top a → a=x
   · rw [size,centerSub t m] at h; omega
   obtain ⟨a,b⟩ := Classical.not_forall.mp m
   obtain ⟨e,g⟩ := Classical.not_imp.mp b
   exact degreeKids t e (Ne.symm g)
 obtain ⟨a,e,b⟩ := T.findParent x t
 have p : (a::T.kids x).Nodup := by
   refine List.nodup_cons.mpr ⟨?_,T.distinct x (fun i => i=1)⟩
   intro i
   have := (T.kid.mp i).2
   omega
 obtain ⟨l,w⟩ := keepPart p T.once (fun _ _ => T.all _)
 have q : ∀ s : List V, (∀ z∈s, T.d x z=1) → (s.map (T.d x)).count 1=s.length := by
   intro l a
   induction l with
   | nil => rfl
   | cons v l ih =>
     simp [a v List.mem_cons_self,ih (fun z i => a z (List.mem_cons_of_mem _ i))]
 have a' := q (a::T.kids x) (by
   intro z i
   rcases List.mem_cons.mp i with rfl|j
   · exact e
   · exact (T.kid.mp j).1)
 rw [deg,(w.map (T.d x)).count_eq 1,List.map_append,List.count_append,a',List.length_cons]
 omega

theorem projectBody (S : Tree V) (u : V → A) (clip : Nat → A → A)
 (h : ∀ a z, S.below a z → clip (S.ecc a) (u z)=u a)
 {x k} (e : S.ecc x=k) (z) (i : z∈S.belowRows u x) : clip (k+1) z∈S.frontRow u x := by
 obtain ⟨v,j,p⟩ := List.mem_flatMap.mp i
 obtain ⟨w,m,rfl⟩ := List.mem_map.mp p
 exact List.mem_map.mpr ⟨v,j,by rw [←e,(S.kid.mp j).2,h _ _ (S.subMem.mp m)]⟩

theorem fullSub (S : Tree V) (x : V) (h : S.nodes.length≤S.size x) : S.sub x=S.nodes := by
 have : (S.sub x).Sublist S.nodes := List.filter_sublist
 exact this.eq_of_length (Nat.le_antisymm this.length_le h)

theorem makePool (frame : Frame T U f g) {a b} (i : a∈l) (j : b∈r)
 (hl : T.band l k) (hr : U.band r k)
 (lo : (l.flatMap (T.parcel f)).Perm (r.flatMap (U.parcel g)))
 (eq : ∀ x∈l, ∀ y∈r, f x=g y)
 (far : ∀ x∈l, ∀ y∈r, Gap d (T.parcel f x) (U.parcel g y)) :
 ∃ P : Pool V W A l r d (U.size b-1) (U.kids b).length,
   P.f=T.belowRows f ∧ P.g=U.belowRows g ∧ P.front=T.frontRow f ∧ P.back=U.frontRow g := by
 have e := lo.filter (fun z => decide (frame.E z=k))
 rw [T.readLevel _ _ frame.L hl,U.readLevel _ _ frame.R hr] at e
 have tot := peel (((T.frontFirst _ _).symm.trans lo).trans (U.frontFirst _ _)) e
 have ht (x) (p : x∈l) := frame.size _ _ (eq x p b j)
 have hs (y) (q : y∈r) := frame.size _ _ (eq a i y q)
 have width (x) (p : x∈l) := frame.count _ _ (eq x p b j)
 have num (y) (q : y∈r) := frame.count _ _ (eq a i y q)
 let P : Pool V W A l r d (U.size b-1) (U.kids b).length :=
   { f := T.belowRows f, g := U.belowRows g, front := T.frontRow f, back := U.frontRow g
     clip := frame.clip (k+1)
     projL := fun _ h => projectBody _ _ _ frame.left (hl _ h)
     projR := fun _ h => projectBody _ _ _ frame.right (hr _ h)
     prefixL := fun x _ => ⟨_,T.frontFirst f (T.kids x)⟩
     prefixR := fun y _ => ⟨_,U.frontFirst g (U.kids y)⟩
     sizeL := fun x p => by rw [←ht _ p,←T.bodySize f]; omega
     sizeR := fun y q => by rw [←ht _ i,hs _ q,←U.bodySize g]; omega
     widthL := fun x p => by rw [frontRow,List.length_map,width _ p]
     widthR := fun y q => by rw [frontRow,List.length_map,←width _ i,num _ q]
     total := tot
     roots := by
       have v := tot.filter (fun z => decide (frame.E z=k+1))
       unfold belowRows at v
       have a1 := T.readLevel _ _ frame.L (T.nextBand hl)
       have b1 := U.readLevel _ _ frame.R (U.nextBand hr)
       unfold children at a1 b1
       rw [←List.flatMap_assoc,←List.flatMap_assoc,a1,b1] at v
       simpa only [List.map_flatMap,frontRow] using v
     far := by
       intro x p y q
       have v := (far x p y q).change (T.rootFirst _ _) (U.rootFirst _ _)
       rw [eq _ p _ q] at v; exact v.strip
     last := fun _ p _ q => frame.last _ _ (eq _ p _ q) }
 exact ⟨P,rfl,rfl,rfl,rfl⟩

theorem trimPool (frame : Frame T U f g) (wide : Bool) (pos : 4≤d)
 (cap : ∀ v, T.deg v≤slots wide+1) (global : (T.nodes.map f).Perm (U.nodes.map g))
 (hl : T.band l k) (hr : U.band r k)
 (lo : (l.flatMap (T.parcel f)).Perm (r.flatMap (U.parcel g)))
 (len : l.length=r.length) (many : 2≤l.length)
 (eq : ∀ x∈l, ∀ y∈r, f x=g y)
 (far : ∀ x∈l, ∀ y∈r, Gap d (T.parcel f x) (U.parcel g y)) :
 4*d+(if wide then 4 else 6) ≤ (l.flatMap (T.parcel f)).length ∨
 (wide=false ∧ (∀ x∈l, (T.kids x).length=1) ∧ (∀ y∈r, (U.kids y).length=1) ∧
   (∀ x∈l, ∀ y∈r, (T.frontRow f x).Perm (U.frontRow g y)) ∧
   (l.flatMap (T.belowRows f)).Perm (r.flatMap (U.belowRows g))) := by
 obtain ⟨a,i⟩ := List.exists_mem_of_ne_nil l (by intro v; simp [v] at many)
 obtain ⟨b,j⟩ := List.exists_mem_of_ne_nil r (by intro v; rw [v,List.length_nil] at len; omega)
 have ht (x) (p : x∈l) := frame.size _ _ (eq x p b j)
 have width (x) (p : x∈l) := frame.count _ _ (eq x p b j)
 have room : T.size a<T.nodes.length := by
   apply Nat.lt_of_not_ge
   intro bad
   have v := global.length_eq
   rw [List.length_map,List.length_map] at v
   obtain ⟨p,h⟩ := far a i b j
   rw [parcel,parcel,fullSub T a bad,fullSub U b (by rw [←ht _ i,←v]; exact bad),hitEq global] at h
   omega
 have bound : (U.kids b).length≤slots wide := by
   have := hasRoom room
   have := cap a
   rw [←width _ i]; omega
 obtain ⟨P,p,q,m,n⟩ := makePool frame i j hl hr lo eq far
 rcases P.estimate wide pos bound len many with v|⟨u,w,g⟩
 · left
   rw [lengthFlat (s:=U.size b) (by intro x h; rw [parcel,List.length_map]; exact ht x h)]
   have := U.bodySize g b
   rwa [show U.size b-1+1=U.size b by omega] at v
 · right
   have tot := P.total
   rw [p,q] at tot
   rw [m,n] at g
   exact ⟨u,fun x h => (width _ h).trans w,
     fun y h => (frame.count _ _ (eq a i y h)).symm.trans ((width _ i).trans w),g,tot⟩

end
end Distance.Tree
