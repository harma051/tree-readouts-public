import Offers
import Matched
namespace Deletion.Play
open Tree Signal

variable {x y u w : Tree} {n a b : Nat}

def Online (n : Nat) (x y : Tree) := Can n (empty x y)

theorem Online.same (n x) : Online n x x := (Can.same n x).clear

theorem Online.reverse (p : Online n x y) : Online n y x := Can.reverse p

theorem Online.both (p : Online n x y) (r : Online n u w) :
 Online n (node x u) (node y w) := (Can.side p r).clear

theorem Online.extend (p : Online n x y) (u) : Online n (node x u) (node y u) :=
 p.both (.same _ _)

theorem startOnline {q} (p : Matched q x y) (h : 0<q) : Online 0 x y := by
 obtain ⟨s⟩ := p
 have a := s.hits (mask false x) (by rw [noMark]; exact h)
 obtain ⟨z⟩ := a.bridge
 exact show Safe (empty x y) from ⟨_,_,z,fun _ _ f => False.elim f⟩

/-- Keep the first column in place and exchange the two subtrees of
    the second column. This is a vertex bijection, not a tree isomorphism. -/
def offer (x u y w) : Pos (fork x u y w) → Pos (fork x w y u)
 | none => none
 | some (.inl none) => some (.inl none)
 | some (.inr none) => some (.inr none)
 | some (.inl (some (.inl p))) => some (.inl (some (.inl p)))
 | some (.inr (some (.inl p))) => some (.inr (some (.inl p)))
 | some (.inl (some (.inr p))) => some (.inr (some (.inr p)))
 | some (.inr (some (.inr p))) => some (.inl (some (.inr p)))

theorem undo (x u y w) (p) : offer x w y u (offer x u y w p)=p := by
 rcases p with _|((_|(_|_))|(_|(_|_))) <;> rfl

theorem advance (p : Online n x y) (r : Online n u w) :
 Online (n+1) (fork x u y w) (fork x w y u) := by
 have rows := ((Can.same n x).side r).side ((Can.same n y).side r.reverse)
 have cols := (Can.side p (Can.same n u)).cross (Can.side p.reverse (Can.same n w))
 refine Can.succ.mpr ⟨rows.clear.safe,offer x u y w,offer x w y u,undo _ _ _ _,undo _ _ _ _,?_⟩
 rintro (_|((_|(_|_))|(_|(_|_))))
 · exact ⟨_,fun _ _ e => False.elim e,trivial,rows⟩
 · exact ⟨_,fun _ _ e => False.elim e,trivial,rows⟩
 · exact ⟨_,fun _ _ e => False.elim e,rfl,rows⟩
 · exact ⟨_,fun _ _ e => False.elim e,rfl,cols⟩
 · exact ⟨_,fun _ _ e => False.elim e,trivial,rows⟩
 · exact ⟨_,fun _ _ e => False.elim e,rfl,rows⟩
 · exact ⟨_,fun _ _ e => False.elim e,rfl,cols⟩

theorem Online.picks (p : Online n x y) (s t) : Online n (pick x y s) (pick x y t) := by
 cases s <;> cases t
 · exact same _ _
 · exact p.reverse
 · exact p
 · exact same _ _

theorem Online.words (p : Online n x y) {s t : List Bool} (e : s.length=t.length) :
 Online n (line x y s) (line x y t) := by
 induction s generalizing t with
 | nil => cases t; exact same _ _; simp at e
 | cons j s ih =>
   cases t with
   | nil => simp at e
   | cons k t => exact (ih (t:=t) (by simpa using e)).both (p.picks j k)

#print axioms advance
end Deletion.Play
