import Spine
namespace Deletion
open Tree Signal

/-- A bijection of all masks, aligned whenever fewer than n marks are used. -/
def Matched (n : Nat) (x y : Tree) := Nonempty (Pairing x y n)

namespace Matched
variable {m n : Nat} {x y u v : Tree}

theorem same (n) (x) : Matched n x x :=
 ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => .refl _⟩

theorem flip (a : Matched n x y) : Matched n y x := by
 obtain ⟨p⟩ := a
 exact ⟨p.g,p.f,p.forth,p.back,p.reverseCount,p.reverseHits⟩

theorem weaken (a : Matched n x y) (e : m≤n) : Matched m x y := by
 obtain ⟨p⟩ := a
 exact ⟨p.f,p.g,p.back,p.forth,p.count,fun l h => p.hits l (by omega)⟩

theorem both (a : Matched n x y) (b : Matched n u v) :
 Matched n (node x u) (node y v) := by
 obtain ⟨p⟩ := a
 obtain ⟨r⟩ := b
 refine ⟨fun i => (i.1,p.f i.2.1,r.f i.2.2),fun i => (i.1,p.g i.2.1,r.g i.2.2),?_,?_,?_,?_⟩
 · rintro ⟨_,_,_⟩; simp only [p.back,r.back]
 · rintro ⟨_,_,_⟩; simp only [p.forth,r.forth]
 · intro i; simp only [removed,p.count,r.count]
 · rintro ⟨i,j,k⟩ h; simp only [removed] at h
   exact .pair i (p.hits j (by omega)) (r.hits k (by omega))

theorem extend (a : Matched n x y) (u) : Matched n (node x u) (node y u) := a.both (same _ _)

theorem normalized (a : Matched n x y) : Matched n (norm x) (norm y) :=
 (a.extend _).extend _

theorem crossed (a : Matched m x y) (b : Matched n u v) :
 Matched (m+n) (norm (fork x u y v)) (norm (fork x v y u)) := by
 obtain ⟨p⟩ := a
 obtain ⟨r⟩ := b
 exact normalized ⟨combine p r⟩

theorem pickBoth (a : Matched n x y) (s t) : Matched n (pick x y s) (pick x y t) := by
 cases s <;> cases t
 · exact same _ _
 · exact a.flip
 · exact a
 · exact same _ _

theorem words (a : Matched n x y) {s t : List Bool} (e : s.length=t.length) :
 Matched n (line x y s) (line x y t) := by
 induction s generalizing t with
 | nil => cases t; exact same _ _; simp at e
 | cons i s ih =>
   cases t with
   | nil => simp at e
   | cons j t => exact (ih (t:=t) (by simpa using e)).both (a.pickBoth i j)

end Matched

/-- Every matching works simultaneously for all allowed programs on any one
    sufficiently small marked set. -/
def Protected (n : Nat) (x y : Tree) :=
 ∃ b : Pairing x y n,
 ∀ m, removed x m < n → ∃ z : Bridge x y m (b.f m),
 ∀ (α : Type) (s : α → Mask x), (∀ j, within x (s j) m) →
 ∀ e d : Expr α,
 root _ (runExpr _ s e) = root _ (runExpr _ (z.p.f ∘ s) e) ∧
 dot _ (runExpr _ s e) (runExpr _ s d) =
 dot _ (runExpr _ (z.p.f ∘ s) e) (runExpr _ (z.p.f ∘ s) d)

theorem Matched.protect {n x y} (a : Matched n x y) : Protected n x y := by
 obtain ⟨b⟩ := a
 refine ⟨b,?_⟩
 intro m h
 obtain ⟨z⟩ := (b.hits m h).bridge
 exact ⟨z,fun _ s hs => z.observe s hs⟩
end Deletion
