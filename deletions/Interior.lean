import Reversal
namespace Distance.Piece
variable {P Q R : Piece} {V W : Type} {T : Tree V} {U : Tree W}

/-- A forest attached through its roots to a single external vertex. -/
structure Block (P : Piece) (T : Tree V) where
 atV : P.V → V
 center : V
 inj : ∀ x y, atV x=atV y → x=y
 apart : ∀ x, center≠atV x
 update : ∀ z x k, T.walks z (atV x) (k+1)=
   P.source x (T.walks z center k)+P.input x (fun y => T.walks z (atV y) k)

theorem stepInside (p : P.Sound) (q : Q.Sound) (z x k) :
 (tree p q).walks z x (k+1)=(P.linked Q).input x (fun y => (tree p q).walks z y k) := by
 rw [Tree.walks]
 apply congrArg (total (P.linked Q).nodes)
 funext y
 unfold Tree.adj
 change (if (P.linked Q).d x y=1 then 1 else 0)*_ = _
 split <;> simp

def onLeft (p : P.Sound) (q : Q.Sound) : Block P (tree p q) where
 atV x := .inl (some x)
 center := .inl none
 inj := by intro x y h; cases h; rfl
 apart := by intro x h; cases h
 update := by
   intro z x k
   rw [stepInside,inputL,offRoot]
   have e : P.plant.source (some x) ((tree p q).walks z (.inr none) k)=0 := by simp [source,plant]
   rw [e,Int.add_zero]

def onRight (p : P.Sound) (q : Q.Sound) : Block Q (tree p q) where
 atV x := .inr (some x)
 center := .inr none
 inj := by intro x y h; cases h; rfl
 apart := by intro x h; cases h
 update := by
   intro z x k
   rw [stepInside,inputR,offRoot]
   have e : Q.plant.source (some x) ((tree p q).walks z (.inl none) k)=0 := by simp [source,plant]
   rw [e,Int.zero_add]

def Block.fst (B : Block (P.mix Q 2) T) : Block P T where
 atV x := B.atV (.inl x)
 center := B.center
 inj := fun _ _ h => Sum.inl.inj (B.inj _ _ h)
 apart := fun _ => B.apart _
 update := by intro z x k; rw [B.update,leftInput]; rfl

def Block.snd (B : Block (P.mix Q 2) T) : Block Q T where
 atV x := B.atV (.inr x)
 center := B.center
 inj := fun _ _ h => Sum.inr.inj (B.inj _ _ h)
 apart := fun _ => B.apart _
 update := by intro z x k; rw [B.update,rightInput]; rfl

variable (A : Block P T) (B : Block P U) {j : Nat}

theorem Block.transport (z w) (init : ∀ x, z=A.atV x ↔ w=B.atV x)
 (h : ∀ i<j, T.walks z A.center i=U.walks w B.center i) :
 ∀ k<j+1, ∀ x, T.walks z (A.atV x) k=U.walks w (B.atV x) k := by
 intro k
 induction k with
 | zero =>
   intro _ x
   rw [Tree.walks,Tree.walks]
   split <;> split <;> try rfl
   · rename_i a b; exact False.elim (b ((U.zero _ _).mpr ((init x).mp ((T.zero _ _).mp a))))
   · rename_i a b; exact False.elim (a ((T.zero _ _).mpr ((init x).mpr ((U.zero _ _).mp b))))
 | succ k ih =>
   intro e x
   rw [A.update,B.update,h _ (by omega),funext (ih (by omega))]

/-- A return discrepancy outside the block takes two more steps to
    become visible at a corresponding vertex inside it. -/
theorem Block.delay
 (h : ∀ i<j, T.walks A.center A.center i=U.walks B.center B.center i) :
 ∀ k<j+2, ∀ x, T.walks (A.atV x) (A.atV x) k=U.walks (B.atV x) (B.atV x) k := by
 have u := A.transport B _ _ (fun x => iff_of_false (A.apart x) (B.apart x)) h
 intro k e x
 have v : ∀ i<j+1, T.walks (A.atV x) A.center i=U.walks (B.atV x) B.center i := by
   intro i l
   rw [T.reverseWalk,U.reverseWalk,u i l]
 exact A.transport B _ _ (fun y =>
   ⟨fun g => congrArg B.atV (A.inj _ _ g),fun g => congrArg A.atV (B.inj _ _ g)⟩) v k e x

#print axioms Block.delay
end Distance.Piece
