import Strata
namespace Distance
namespace Ink
variable {P Q : Ink} {n k : Nat}

/-- Before the last update the histograms match. The last update
    exposes a distinguished root on just one side. -/
def SplitAt (P Q : Ink) (n : Nat) :=
 (∀ m, n=m+1 → P.Fits Q m) ∧ P.Layers Q n ∧ ∃ t, P.one t n ∧ Q.noneGood t n

theorem SplitAt.fail (h : P.SplitAt Q n) : ¬ P.Fits Q n := by
 obtain ⟨_,_,t,a,b⟩ := h
 exact conflict a b

theorem SplitAt.more (h : P.SplitAt Q n) (a) (u : 1≤k) :
 (P.parallel Q k a).SplitAt (P.crossed Q k a) (n+1) := by
 obtain ⟨h,levels,t,p,q⟩ := h
 refine ⟨?_,levels.more k a,t,p.more q u⟩
 intro m e
 obtain rfl := Nat.succ.inj e
 cases n with
 | succ n => exact (h n rfl).arrange k a
 | zero =>
   let f : (P.parallel Q k a).V → (P.crossed Q k a).V
     | .inl none => .inl none
     | .inr none => .inr none
     | .inl (some (.inl x)) => .inl (some (.inl x))
     | .inl (some (.inr x)) => .inr (some (.inl x))
     | .inr (some (.inl y)) => .inl (some (.inr y))
     | .inr (some (.inr y)) => .inr (some (.inr y))
   let g : (P.crossed Q k a).V → (P.parallel Q k a).V
     | .inl none => .inl none
     | .inr none => .inr none
     | .inl (some (.inl x)) => .inl (some (.inl x))
     | .inr (some (.inl x)) => .inl (some (.inr x))
     | .inl (some (.inr y)) => .inr (some (.inl y))
     | .inr (some (.inr y)) => .inr (some (.inr y))
   refine ⟨⟨f,g,by rintro ((_ | (_|_))|(_ | (_|_))) <;> rfl,
       by rintro ((_ | (_|_))|(_ | (_|_))) <;> rfl⟩,?_⟩
   rintro ((_ | (_|_))|(_ | (_|_))) <;> exact ⟨rfl,rfl⟩

end Ink

open Series
def clip (L : Nat) (s : Seq) : Seq := fun i => if i≤L then s i else 0

theorem clipped {L : Nat} {s t : Seq} : clip L s=clip L t ↔ ∀ i≤L, s i=t i := by
 constructor
 · intro e i u; simpa [clip,u] using congrFun e i
 · intro h; funext i; unfold clip; split
   · exact h i (by assumption)
   · rfl

namespace Piece
variable {P Q : Piece} {V W : Type} {T : Tree V} {U : Tree W} {L : Nat}

def Block.ink (A : Block P T) (L : Nat) : Ink :=
 ⟨P,fun x => clip L (T.walks (A.atV x) (A.atV x))⟩

theorem Block.sameInk (A : Block P T) (B : Block P U)
 (h : clip L A.row=clip L B.row) : A.ink L=B.ink L := by
 apply congrArg (Ink.mk P)
 funext x
 apply clipped.mpr
 intro i u
 exact A.delay B (j:=L+1) (fun k z => clipped.mp h k (by omega)) i (by omega) x

theorem Block.mixInk (A : Block (P.mix Q 2) T) (L) :
 A.ink L=(A.fst.ink L).mix (A.snd.ink L) 2 := by
 apply congrArg (Ink.mk _)
 funext x
 cases x <;> rfl

end Piece
end Distance
