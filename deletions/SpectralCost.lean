import SilentSteps
namespace Distance.Piece
open Tree

theorem minimalPorts {D : Nat} (lo : 2≤D) (hi : D≤5) (n : Nat) :
 ∃ x y, ports x+ports y≤D ∧ initialWidth D n ≤ D ∧
   stemWidth (initialWidth D n) x + ports y ≤ D ∧ x≤1 ∧ y≤1 ∧ x+y=4-D := by
 rcases (show D=2 ∨ D=3 ∨ D=4 ∨ D=5 by omega) with rfl|rfl|rfl|rfl
 · cases n <;> exact ⟨1,1,by simp [initialWidth,stemWidth,ports]⟩
 · cases n <;> exact ⟨1,0,by simp [initialWidth,stemWidth,ports]⟩
 · cases n <;> exact ⟨0,0,by simp [initialWidth,stemWidth,ports]⟩
 · cases n <;> exact ⟨0,0,by simp [initialWidth,stemWidth,ports]⟩

theorem ordersSix (r : Nat) : stageOrder 5 r = price r := by
 induction r with
 | zero => rfl
 | succ r ih => rw [stageOrder,price,ih]

def spectralSize (D n : Nat) := stageOrder D n+surcharge D*2^n

theorem nextSizes {D x y : Nat} (g : x+y=4-D) (n : Nat) :
 joinSize (stageOrder D n) (stageOrder D n) x y=stageOrder D (n+1) ∧
 joinSize (spectralSize D n) (stageOrder D n) x y=spectralSize D (n+1) := by
 unfold spectralSize joinSize
 rw [stageOrder,g,Nat.pow_succ,←Nat.mul_assoc]
 omega

/- A lower bound for recursive exchanges, not for unrestricted trees.
   The parameter c is a lower bound on the extra order of an input
   with no nonzero response difference. The inputs can be different
   at every leaf. Common branches and stems may be inserted freely. -/
def Visible (P Q : Piece) := ∃ i a, a ≠ 0 ∧ P.Lead Q i a

/-- A common forest with a normalized integer response. -/
def Feeds (R : Piece) := ∀ t, ∃ d a, sourceOne t d ∧ R.Response t d a

/-- N is the actual order of each side. A level consumes at least
    4-D stem vertices across the two inputs, as in the capped recipes. -/
inductive Built (D c : Nat) : Nat → Nat → Piece → Piece → Prop where
  | base {P Q : Piece} {N : Nat} :
      P.nodes.length = N → Q.nodes.length = N → 4 ≤ N →
      (P.Visible Q ∨ 4+c ≤ N) → Built D c 0 N P Q
  | turn {n N : Nat} {P Q : Piece} : Built D c n N P Q → Built D c n N Q P
  | extra {n N : Nat} {P Q R : Piece} : Built D c n N P Q → R.Feeds →
      Built D c n (N+R.nodes.length) (P.mix R 2) (Q.mix R 2)
  | lift {n N : Nat} {P Q : Piece} (z : Nat) : Built D c n N P Q → Built D c n (N+z) (P.stem z) (Q.stem z)
  | step {n N : Nat} {P Q : Piece} {M : Nat} {R S : Piece} {x y : Nat} : Built D c n N P Q → Built D c n M R S → 4-D ≤ x+y →
      Built D c (n+1) (joinSize N M x y)
        ((P.stem x).rectangle (Q.stem x) (R.stem y) (S.stem y) 2)
        ((P.stem x).rectangle (Q.stem x) (S.stem y) (R.stem y) 2)

theorem stages {D : Nat} (lo : 2 ≤ D) (hi : D ≤ 5) (n : Nat) :
    ∃ d, (∃ P Q, Duo D n (stageOrder D n) d false P Q ∧
            Built D (surcharge D) n (stageOrder D n) P Q) ∧
         (∃ P Q, Duo D n (spectralSize D n) d true P Q (initialWidth D n) ∧
            Built D (surcharge D) n (spectralSize D n) P Q) := by
  induction n with
  | zero =>
    obtain ⟨P,Q,h⟩ := beginQuiet lo
    rw [show spectralSize D 0=4+surcharge D by simp [spectralSize,stageOrder]]
    exact ⟨3,⟨_,_,beginOrdinary lo,.base rfl rfl (Nat.le_refl 4)
      (.inl ⟨_,_,by decide,firstLead⟩)⟩,
      P,Q,h,.base h.sizeL h.sizeR (by omega) (.inr (Nat.le_refl _))⟩
  | succ n ih =>
    obtain ⟨d,⟨_,_,b,l⟩,_,_,a,r⟩ := ih
    obtain ⟨x,y,s,u,v,f,h,g⟩ := minimalPorts lo hi n
    rw [←(nextSizes g n).2,←(nextSizes g n).1]
    exact ⟨_,⟨_,_,b.next b lo lo s f h,.step l l (by omega)⟩,
      _,_,a.next b lo u v f h,.step r l (by omega)⟩

theorem allMoments (D r : Nat) (lo : 2≤D) (hi : D≤5) (hr : 1≤r) :
 SilentPair D r (spectralSize D r) := by
 obtain ⟨n,rfl⟩ : ∃ n, r=n+1 := ⟨r-1,by omega⟩
 obtain ⟨_,⟨_,_,b,_⟩,_,_,a,_⟩ := stages lo hi n
 obtain ⟨x,y,s,u,v,f,h,g⟩ := minimalPorts lo hi n
 rw [←(nextSizes g n).2]
 exact finishQuiet a b lo u v f h

theorem orderScales (D r : Nat) (lo : 2≤D) :
 4*2^r*2^r≤stageOrder D r ∧ stageOrder D r+2≤6*4^r ∧ 2^r≤4^r := by
 induction r with
 | zero => simp [stageOrder]
 | succ r ih =>
   rw [stageOrder,Nat.pow_succ,Nat.pow_succ]
   rw [show 4*(2^r*2)*(2^r*2)=4*2^r*2^r*4 by rw [show (4:Nat)=2*2 from rfl]; ac_rfl]
   omega

theorem spectralUpper (D r : Nat) (lo : 2≤D) : spectralSize D r<price (r+1) := by
 have s := orderScales D r lo
 have t := formula (r+1)
 rw [Nat.pow_succ] at t
 unfold spectralSize surcharge
 have := Nat.two_pow_pos r
 split <;> try split
 all_goals omega

/-- Relative overhead below 1/m once 4·2^r exceeds 11m. -/
theorem relativeCost (D r m : Nat) (lo : 2≤D) (h : 11*m<4*2^r) :
 m*spectralSize D r<(m+1)*stageOrder D r := by
 have u := (orderScales D r lo).1
 have v := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos r)
 have hD : surcharge D ≤ 11 := by
   unfold surcharge
   split <;> try split
   all_goals omega
 have w := Nat.mul_le_mul_right (2^r) (Nat.mul_le_mul_right m hD)
 unfold spectralSize
 rw [Nat.mul_add,Nat.succ_mul,←Nat.mul_assoc m (surcharge D),Nat.mul_comm m (surcharge D)]
 omega

/-- Exact separation round even with the entire sequence of
    adjacency moments. A uniform distance step still suffices. -/
theorem spectralWitness (D r : Nat) (lo : 2≤D) (hi : D≤5) (hr : 1≤r) :
 ∃ (V W : Type) (T : Tree V) (U : Tree W),
 T.nodes.length=spectralSize D r ∧ U.nodes.length=spectralSize D r ∧
 (∀ x, T.deg x≤D+1) ∧ (∀ y, U.deg y≤D+1) ∧
 T.Alike U r ∧ T.Same U r ∧ ¬T.Same U (r+1) ∧ ¬T.Isomorphic U ∧
 ∀ k, T.trace k=U.trace k := by
 obtain ⟨V,W,T,U,t,u,p,q,c,e,b,w⟩ := allMoments D r lo hi hr
 exact ⟨V,W,T,U,t,u,p,q,c,e,fun z => b (uniformBound (t ▸ spectralUpper D r lo) z),b,w⟩

theorem spectralLower {V W : Type} {T : Tree V} {U : Tree W} {r : Nat}
 (hr : 1≤r) (c : T.Same U r) (ne : ¬T.Isomorphic U) (e : ∀ k, T.trace k=U.trace k) :
 price r+2≤T.nodes.length :=
 Nat.le_of_not_gt (fun l => ne (nextMoment hr (by omega) c (e _)))

/-- A direct statement in terms of the unrestricted distance minimum. -/
theorem sevenExtra (r : Nat) (hr : 1 ≤ r) :
    ∃ (V W : Type) (T : Tree V) (U : Tree W),
      T.nodes.length = price r + 7*2^r ∧ U.nodes.length = price r + 7*2^r ∧
      (∀ x, T.deg x ≤ 6) ∧ (∀ y, U.deg y ≤ 6) ∧
      T.Alike U r ∧ T.Same U r ∧ ¬T.Same U (r+1) ∧ ¬T.Isomorphic U ∧
      ∀ k, T.trace k = U.trace k := by
  have w := spectralWitness 5 r (by decide) (by decide) hr
  rw [spectralSize, ordersSix] at w
  exact w

#print axioms sevenExtra
#print axioms spectralLower
#print axioms relativeCost
end Distance.Piece
