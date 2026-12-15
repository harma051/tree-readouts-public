import Reserve
namespace Distance
open Classical
noncomputable section

theorem Gap.strip {A : Type} {d : Nat} {a : A} {l r : List A}
 (g : Gap d (a::l) (a::r)) : Gap d l r := by
 obtain ⟨p,h⟩ := g
 refine ⟨p,?_⟩
 unfold hits at *
 rw [List.filter_cons,List.filter_cons] at h
 split at h <;> first | omega | (simp only [List.length_cons] at h; omega)

namespace Tree
variable {V W A B : Type} (T : Tree V)

def parcel (f : V → A) (x) := (T.sub x).map f
def belowRows (f : V → A) (x) := (T.kids x).flatMap (T.parcel f)
def frontRow (f : V → A) (x) := (T.kids x).map f

theorem rootFirst (f : V → A) (x) :
 (T.parcel f x).Perm (f x :: T.belowRows f x) := by
 have p := (T.allBelow x).map f
 rw [List.map_cons,List.map_flatMap] at p; exact p

theorem bodySize (f : V → A) (x) : (T.belowRows f x).length+1=T.size x := by
 have h := (T.rootFirst f x).length_eq
 rw [parcel,List.length_map,List.length_cons] at h; exact h.symm

theorem frontFirst (f : V → A) (l : List V) :
 (l.flatMap (T.parcel f)).Perm (l.map f ++ l.flatMap (T.belowRows f)) := by
 induction l with
 | nil => exact .refl _
 | cons x l ih =>
   rw [List.flatMap_cons,List.map_cons,List.flatMap_cons]
   apply ((T.rootFirst f x).append ih).trans
   simp only [List.cons_append,List.perm_cons]
   simpa only [List.append_assoc] using
     ((List.perm_append_comm (l₁:=T.belowRows f x) (l₂:=l.map f)).append_right (l.flatMap (T.belowRows f)))

theorem levelOnly (f : V → A) (E : A → Nat) (h : ∀ z, E (f z)=T.ecc z)
 {x : V} {k} (e : T.ecc x=k) :
 ((T.parcel f x).filter (fun z => decide (E z=k)))=[f x] := by
 have p : ((T.sub x).filter (fun z => decide (E (f z)=k))).Perm [x] := by
   apply byMem (List.Nodup.sublist List.filter_sublist (T.distinct _ _)) (by simp)
   intro z
   simp only [List.mem_filter,T.partMem,and_true,decide_eq_true_eq,h,List.mem_singleton]
   constructor
   · rintro ⟨w,u⟩; unfold below at w
     exact ((T.zero _ _).mp (by omega)).symm
   · rintro rfl; exact ⟨T.own _,e⟩
 rw [parcel,List.filter_map]
 exact List.perm_singleton.mp (p.map _)

theorem readLevel (f : V → A) (E : A → Nat) (h : ∀ z, E (f z)=T.ecc z)
 {l k} (b : T.band l k) :
 ((l.flatMap (T.parcel f)).filter (fun z => decide (E z=k)))=l.map f := by
 induction l with
 | nil => rfl
 | cons x l ih =>
   rw [List.flatMap_cons,List.filter_append,T.levelOnly f E h (b _ List.mem_cons_self),
     ih (fun z i => b z (List.mem_cons_of_mem _ i))]
   rfl

theorem kidsBand {k x} (e : T.ecc x=k) : T.band (T.kids x) (k+1) := by
 intro z i; rw [←(T.kid.mp i).2,e]

variable {T} {U : Tree W} {f : V → A} {g : W → A} {x : V} {y : W}

theorem parcelHead {p : V → B} {q : W → B} (E : B → Nat)
 (a : ∀ v, E (p v)=T.ecc v) (b : ∀ v, E (q v)=U.ecc v)
 (h : T.ecc x=U.ecc y) (e : (T.parcel p x).Perm (U.parcel q y)) : p x=q y := by
 have r := e.filter (fun z => decide (E z=U.ecc y))
 rw [T.levelOnly p E a h,U.levelOnly q E b rfl] at r
 exact List.mem_singleton.mp (r.mem_iff.mp List.mem_cons_self)

theorem parcelLast {p : V → B} {q : W → B}
 (same : (T.belowRows p x).Perm (U.belowRows q y))
 (prev : ∀ v w, f v=g w → (T.parcel p v).Perm (U.parcel q w))
 (make : ∀ v w, T.child x v → U.child y w → (T.parcel p v).Perm (U.parcel q w) → f v=g w)
 {u v t} (i : (T.frontRow f x).Perm (u::t)) (j : (U.frontRow g y).Perm (v::t)) :
 u=v := by
 obtain ⟨a,l,h,z,m⟩ := takeMatch (f:=id) (g:=f) (l:=t) (a:=u) (by simpa [frontRow] using i.symm)
 obtain ⟨b,r,e,w,o⟩ := takeMatch (f:=id) (g:=g) (l:=t) (a:=v) (by simpa [frontRow] using j.symm)
 have left := (h.mem_iff.mpr List.mem_cons_self)
 have right := (e.mem_iff.mpr List.mem_cons_self)
 have k := transport (m.symm.trans o) (T.parcel p) (U.parcel q) (fun v _ w _ a => prev v w a)
 have c := (((h.flatMap_right (T.parcel p)).symm.trans same).trans (e.flatMap_right (U.parcel q)))
 rw [List.flatMap_cons,List.flatMap_cons] at c
 exact z.trans ((make a b (T.kid.mp left) (U.kid.mp right) (cancel c k)).trans w.symm)

/-- Data needed for a single step of the bounded-degree argument. -/
structure Frame (T : Tree V) (U : Tree W) (f : V → A) (g : W → A) where
 E : A → Nat
 L : ∀ z, E (f z)=T.ecc z
 R : ∀ z, E (g z)=U.ecc z
 clip : Nat → A → A
 left : ∀ a z, T.below a z → clip (T.ecc a) (f z)=f a
 right : ∀ a z, U.below a z → clip (U.ecc a) (g z)=g a
 size : ∀ x y, f x=g y → T.size x=U.size y
 count : ∀ x y, f x=g y → (T.kids x).length=(U.kids y).length
 last : ∀ x y, f x=g y → ∀ u v t,
   (T.frontRow f x).Perm (u::t) → (U.frontRow g y).Perm (v::t) → u=v

end Tree
end
end Distance
