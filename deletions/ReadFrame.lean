import Unary
namespace Distance.Tree
open Classical
noncomputable section
variable {V W A B : Type} {T : Tree V} {U : Tree W}
 {f : V → A} {g : W → A} {p : V → B} {q : W → B} {n : Nat}

def readFrame (E : A → Nat) (h : B → Nat)
 (l : ∀ v, E (f v)=T.ecc v) (r : ∀ w, E (g w)=U.ecc w)
 (hl : ∀ v, h (p v)=T.ecc v) (hr : ∀ w, h (q w)=U.ecc w)
 (clip : Nat → A → A)
 (left : ∀ a z, T.below a z → clip (T.ecc a) (f z)=f a)
 (right : ∀ a z, U.below a z → clip (U.ecc a) (g z)=g a)
 (prev : ∀ v w, f v=g w → (T.parcel p v).Perm (U.parcel q w))
 (make : ∀ x y v w, f x=g y → T.child x v → U.child y w → p v=q w →
   (T.parcel p v).Perm (U.parcel q w) → f v=g w) : Frame T U f g := by
 have height {x y} (e : f x=g y) : T.ecc x=U.ecc y := by rw [←l,←r,e]
 have kids {x y} (e : f x=g y) : (T.belowRows p x).Perm (U.belowRows q y) := by
   have z := (((T.rootFirst p x).symm.trans (prev x y e)).trans (U.rootFirst q y))
   rw [parcelHead h hl hr (height e) (prev x y e)] at z
   exact z.cons_inv
 refine ⟨E,l,r,clip,left,right,?_,?_,?_⟩
 · intro x y e
   have := (prev _ _ e).length_eq
   simpa only [parcel,List.length_map] using this
 · intro x y e
   have a := (kids e).filter (fun z => decide (h z=U.ecc y+1))
   unfold belowRows at a
   rw [T.readLevel _ _ hl (T.kidsBand (height e)),U.readLevel _ _ hr (U.kidsBand rfl)] at a
   simpa only [List.length_map] using a.length_eq
 · intro x y e u v t
   apply parcelLast (kids e) prev
   intro z w a b c
   exact make _ _ _ _ e a b (parcelHead h hl hr (by rw [←a.2,←b.2,height e]) c) c

def shadeFrame (T : Tree V) (U : Tree W) (n : Nat) :
 Frame T U (T.shade (n+1)) (U.shade (n+1)) :=
 readFrame (p:=T.shade n) (q:=U.shade n) (height (n+1)) (height n)
   (T.heightShade _) (U.heightShade _) (T.heightShade _) (U.heightShade _)
   (fun k => ancestor k (n+1)) (fun _ _ b => T.cutShade b _) (fun _ _ b => U.cutShade b _)
   (fun _ _ e => localEq e) (fun _ _ _ _ e a b u h => childEq a b e u h)

def toneFrame (T : Tree V) (U : Tree W) (full : Bool) (n : Nat) :
 Frame T U (T.tone full (n+1)) (U.tone full (n+1)) :=
 readFrame (p:=T.tone full n) (q:=U.tone full n) (altitude (n+1)) (altitude n)
   (T.toneHeight _) (U.toneHeight _) (T.toneHeight _) (U.toneHeight _)
   (fun k => clipTone k n) (fun _ _ b => T.toneClip b _) (fun _ _ b => U.toneClip b _)
   (fun _ _ e => toneLocal e) (fun _ _ _ _ e a b _ h => toneChild a b e h)
end
end Distance.Tree
