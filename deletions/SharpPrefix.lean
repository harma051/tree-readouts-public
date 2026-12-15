import Unrestricted
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}

open Piece

theorem spanClosed (r : Nat) : span r+4=8*2^r := by
 induction r with
 | zero => rfl
 | succ r ih => rw [span,Nat.pow_succ];omega

theorem spanStage (r : Nat) : stageLength 4 r=span r := by
 have := lengthFormula 4 r
 have := spanClosed r
 omega

theorem firstWindow {r : Nat} (hr : 1≤r) (c : T.Same U r) (ne : ¬T.Isomorphic U)
 (small : T.nodes.length<price r+2^r) :
 GF.Found (span r) (T.nodes.length-price r) T.trace U.trace := by
 match r with
 | 0 => omega
 | 1 =>
   have g := throughNext hr c ne (by change _<price 1+2 at small;omega)
   have u : GF.Window (span 1) (T.nodes.length-price 1) 12 :=
     ⟨Nat.le_refl _,Nat.le_add_right _ _,rfl⟩
   have scale : GF.Scale 12 12 48 := by
     intro k t
     have := spanClosed k
     have u : 2^k=(2:Nat)^1 := by omega
     have e : k=1 := by
       rcases Nat.lt_trichotomy k 1 with h|h|h
       · have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr h;omega
       · exact h
       · have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr h;omega
     subst k;exact .inl rfl
   rcases g with h|h
   · exact GF.found (v:=48) u h.2 (by decide) scale
   · exact GF.flipFound (GF.found (v:=48) u h.2 (by decide) scale)
 | _+2 => exact firstInRange c ne small

theorem delayWitness (r e : Nat) (hr : 1≤r) (he : e<2^r) (t : Nat) (low : 2*t≤e) :
 DelayedAt 4 r (price r+2*t) (span r+2*t) := by
 match r with
 | 0 => omega
 | 1 =>
   have p := baselineLength 4 1 (by decide) (by decide) hr
   rw [ordersFive,spanStage] at p
   change e<2 at he
   rwa [show t=0 by omega]
 | n+2 =>
   have p := twoDelays (D:=4) (by decide) (by decide) n 0 t
   rw [ordersFive,spanStage] at p
   exact p

def Breaks (T : Tree V) (U : Tree W) (j : Nat) :=
 (∀ k<j, T.trace k=U.trace k) ∧ T.trace j≠U.trace j


/-- The length can vary. At that first length the absolute gap
    divided by the length depends only on the round. -/
theorem firstLaw {r : Nat} (hr : 1≤r) (c : T.Same U r) (ne : ¬T.Isomorphic U)
 (small : T.nodes.length<price r+2^r) :
 ∃ j, T.Breaks U j ∧ span r≤j ∧ j≤span r+(T.nodes.length-price r) ∧ j%2=0 ∧
   let a := (2:Int)^(2^r-1:Nat)
   (T.trace j-U.trace j=↑j*a*a ∨ U.trace j-T.trace j=↑j*a*a) := by
 obtain ⟨j,⟨l,h,t⟩,g,e,f⟩ := firstWindow hr c ne small
 refine ⟨j,⟨e,f⟩,l,h,t,?_⟩
 rcases g r rfl with w|w
 · exact .inl w
 · right;change _=↑j*GF.factorAt r*GF.factorAt r;omega

/-- With an order cap, the exact list of first discrepancies contains
    every other length starting at the minimum, with no gaps. -/
theorem allBreaks (r e j : Nat) (hr : 1≤r) (he : e<2^r) :
 (∃ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length≤price r+e ∧
   T.Same U r ∧ ¬T.Isomorphic U ∧ T.Breaks U j) ↔
 ∃ t, 2*t≤e ∧ j=span r+2*t := by
 constructor
 · rintro ⟨V,W,T,U,h,c,ne,a,b⟩
   obtain ⟨i,⟨l,u,m⟩,_,f,g⟩ := firstWindow hr c ne (by omega)
   have h' : j=i := by
     rcases Nat.lt_trichotomy i j with t|t|t
     · exact False.elim (g (a _ t))
     · exact t.symm
     · exact False.elim (b (f _ t))
   have := spanClosed r
   exact ⟨(i-span r)/2,by omega,by omega⟩
 · rintro ⟨t,p,rfl⟩
   obtain ⟨V,W,T,U,h,_,_,_,_,c,ne,f⟩ := delayWitness r e hr he t p
   have z := spanClosed r
   have := Nat.two_pow_pos r
   have k : (↑(span r+2*t : Nat):Int)≠0 := by omega
   have b : (2:Int)^(2^r-1:Nat)≠0 := by
     have : (0:Int)<(2:Int)^(2^r-1:Nat) := Int.pow_pos (by decide)
     omega
   refine ⟨V,W,T,U,by omega,c,ne,fun i l => Int.sub_eq_zero.mp (f.1 i l),?_⟩
   intro g
   apply Int.mul_ne_zero (Int.mul_ne_zero k b) b
   exact f.2.symm.trans (Int.sub_eq_zero.mpr g)

/-- Exact closed-walk prefix required over all trees up to the given order. -/
theorem sharpPrefix (r e L : Nat) (hr : 1≤r) (he : e<2^r) :
 (∀ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length≤price r+e →
    T.Same U r → (∀ i≤L, T.trace i=U.trace i) → T.Isomorphic U) ↔
 span r+2*(e/2)≤L := by
 constructor
 · intro good
   apply Nat.le_of_not_gt
   intro bad
   obtain ⟨_,_,T,U,p,c,ne,f,_⟩ :=
     (allBreaks r e _ hr he).mpr ⟨e/2,by omega,rfl⟩
   exact ne (good _ _ T U p c (fun i v => f _ (by omega)))
 · intro low V W T U h c eq
   apply Classical.byContradiction
   intro ne
   obtain ⟨j,_,_,f,b⟩ := firstWindow hr c ne (by omega)
   obtain ⟨t,p,k⟩ := (allBreaks r e j hr he).mp ⟨_,_,T,U,h,c,ne,f,b⟩
   exact b (eq j (by omega))

#print axioms spanClosed
#print axioms firstLaw
#print axioms allBreaks
#print axioms sharpPrefix
end
end Distance.Tree
