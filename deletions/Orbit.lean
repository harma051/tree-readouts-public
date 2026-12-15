import SwapPath
namespace Distance.Tree
open Classical
noncomputable section
variable {V : Type} {T : Tree V} {x y : V} {n : Nat}

def Orbit (T : Tree V) (x y : V) :=
 ∃ m : Match V V, m.f x=y ∧ ∀ a b, T.d a b=1 ↔ T.d (m.f a) (m.f b)=1

theorem along (e : T.shade n x=T.shade n y) {a b}
 (p : T.below a x) (q : T.below b y) (k : T.ecc a=T.ecc b) :
 T.shade n a=T.shade n b := by
 rw [←T.cutShade p n,←T.cutShade q n,k,e]

theorem hasTop (T : Tree V) (x : V) : ∃ a, T.top a ∧ T.below a x := by
 induction e : T.ecc x using Nat.strongRecOn generalizing x with
 | ind m ih =>
   by_cases h : T.top x
   · exact ⟨x,h,T.own x⟩
   obtain ⟨z,a,b⟩ := T.findParent x h
   obtain ⟨p,k,t⟩ := ih _ (show T.ecc z<m by omega) z rfl
   have := T.lip p x
   have := T.tri p z x
   rw [T.sym x z] at a
   exact ⟨p,k,by unfold below at *; omega⟩

theorem linkPath (P : T.Plan T n) (w : Aligned P.rule x y)
 (first : ∀ a b, T.top a → T.top b → T.below a x → T.below b y → P.initial.f a=b)
 (z : ∀ a b, T.below a x → T.below b y → T.ecc a=T.ecc b → T.view n a=T.view n b)
 (a b : V) (u : T.below a x) (v : T.below b y) (eq : T.ecc a=T.ecc b) :
 P.Link a b := by
 induction e : T.ecc a using Nat.strongRecOn generalizing a b with
 | ind m ih =>
   have same : T.top a ↔ T.top b := by simp only [top,eq]
   by_cases h : T.top a
   · have p := Plan.Link.start (P:=P) a h
     rw [first a b h (same.mp h) u v] at p; exact p
   obtain ⟨i,l,t⟩ := T.findParent a h
   obtain ⟨j,g,f⟩ := T.findParent b (mt same.mpr h)
   have p : T.child i a := ⟨(T.sym i a).trans l,t⟩
   have q : T.child j b := ⟨(T.sym j b).trans g,f⟩
   have r := (T.descendant p u).1
   have s := (T.descendant q v).1
   have k := ih (T.ecc i) (by omega) i j r s (by omega) rfl
   have next := Plan.Link.step k a p
   rw [w i j a b k.label p q u v (z a b u v eq)] at next
   exact next

theorem pathOrbit (R : T.Rule T n) (e : T.ecc x=T.ecc y)
 (z : ∀ a b, T.below a x → T.below b y → T.ecc a=T.ecc b → T.view n a=T.view n b) :
 T.Orbit x y := by
 obtain ⟨a,p,h⟩ := T.hasTop x
 obtain ⟨b,q,g⟩ := T.hasTop y
 have same := Nat.le_antisymm (p b) (q a)
 let m : Match V V := ⟨swapAt a b,swapAt a b,swapTwice _ _,swapTwice _ _⟩
 obtain ⟨S,w⟩ := align R x y
 let P : T.Plan T n := ⟨m,fun i => (swapLabel (z a b h g same) i).symm,
   respectsTop m (fun i => (swapLabel same i).symm),S⟩
 have first (i j) (u : T.top i) (v : T.top j) (k : T.below i x) (l : T.below j y) :
     P.initial.f i=j := by
   obtain rfl := T.uniqueAbove h k (Nat.le_antisymm (p i) (u a))
   obtain rfl := T.uniqueAbove g l (Nat.le_antisymm (q j) (v b))
   change swapAt a b a=b; simp [swapAt]
 have k := linkPath P w first z x y (T.own _) (T.own _) e
 refine ⟨P.glued,(P.links x).functional k,?_⟩
 intro i j
 have ne : P.glued.f i≠P.glued.f j ↔ i≠j :=
   ⟨fun u v => u (congrArg _ v),fun u v => u (by
     have t := congrArg P.glued.g v; rwa [P.glued.left,P.glued.left] at t)⟩
 rw [T.edge,T.edge,P.branches i j,P.branches j i,(P.links i).top,(P.links j).top,ne]

end
end Distance.Tree
