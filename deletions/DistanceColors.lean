import Promotion
namespace Distance
open Classical
noncomputable section
variable {V W : Type}

structure Match (V W : Type) where
 f : V → W
 g : W → V
 left : ∀ x, g (f x)=x
 right : ∀ y, f (g y)=y

theorem Match.maps (m : Match V W) {l : List V} {r : List W}
 (a : l.Nodup) (b : r.Nodup) (e : ∀ x, x∈l ↔ m.f x∈r) : (l.map m.f).Perm r := by
 have k : (l.map m.f).Nodup := List.Pairwise.map m.f (by
   intro x y h w
   apply h
   have := congrArg m.g w
   rwa [m.left,m.left] at this) a
 refine byMem k b ?_
 intro y
 rw [List.mem_map]
 constructor
 · rintro ⟨x,p,rfl⟩; exact (e _).mp p
 · exact fun h => ⟨m.g y,(e _).mpr (by rwa [m.right]),m.right _⟩

namespace Tree
variable (T : Tree V) (U : Tree W)

/-- Equivalence after distance-based color updates, starting uniformly. -/
def Color : Nat → V → W → Prop
 | 0,_,_ => True
 | n+1,x,y => Color n x y ∧ ∃ m : Match V W, ∀ z,
      T.d x z=U.d y (m.f z) ∧ Color n z (m.f z)

def Same (n : Nat) := ∃ m : Match V W, ∀ x, T.Color U n x (m.f x)

variable {T U} {n : Nat} {x : V} {y : W}

theorem radii (m : Match V W) (e : ∀ z, T.d x z=U.d y (m.f z)) : T.ecc x=U.ecc y := by
 obtain ⟨u,l,h⟩ := T.far x
 obtain ⟨v,r,k⟩ := U.far y
 have a := h (m.g v)
 have b := k (m.f u)
 rw [e,m.right] at a
 rw [←e] at b
 omega

theorem Color.radius (h : T.Color U (n+1) x y) : T.ecc x=U.ecc y := by
 obtain ⟨_,m,e⟩ := h
 exact radii m (fun z => (e z).1)

theorem matchBelow (m : Match V W) (e : ∀ z, T.d x z=U.d y (m.f z) ∧
 T.Color U (n+1) z (m.f z)) (p : Nat → Prop) :
 ((T.part x p).map m.f).Perm (U.part y p) := by
 refine m.maps (T.distinct _ _) (U.distinct _ _) ?_
 intro z
 rw [T.partMem,U.partMem]
 unfold below
 rw [(e z).1,(e z).2.radius,radii m (fun z => (e z).1)]

theorem projects (h : T.Color U (n+2) x y) : T.view n x=U.view n y := by
 induction n generalizing x y with
 | zero =>
   obtain ⟨_,m,e⟩ := h
   have u := (matchBelow m e (fun _ => True)).length_eq
   rw [List.length_map] at u
   exact u
 | succ n ih =>
   obtain ⟨l,m,e⟩ := h
   refine viewEq.mpr ⟨ih l,?_⟩
   intro k
   have u := (matchBelow m e (fun j => j=k)).map (U.view n)
   rw [List.map_map,show U.view n ∘ m.f=T.view n from funext fun z => (ih (e z).2).symm] at u
   exact u

theorem respectsTop (m : Match V W) (h : ∀ v, T.ecc v=U.ecc (m.f v)) (x) :
 T.top x ↔ U.top (m.f x) := by
 constructor
 · intro l w
   have a := l (m.g w)
   rwa [h,h,m.right] at a
 · intro l v
   rw [h,h]; exact l _

end Tree
end
end Distance
