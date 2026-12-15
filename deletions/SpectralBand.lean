import SharpPrefix
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}

/-- Either initial coloring, on arbitrary unlabelled finite trees. -/
def tieAt (rich : Bool) (T : Tree V) (U : Tree W) (r : Nat) :=
 if rich then T.Alike U r else T.Same U r

theorem tieUniform {rich : Bool} {r} (h : tieAt rich T U r) : T.Same U r := by
 cases rich with
 | false => exact h
 | true =>
   obtain ⟨m,e⟩ := (show T.Alike U r from h)
   exact ⟨m,fun v => (e v).weaken⟩

theorem tieOfBoth (rich : Bool) {r} (p : T.Alike U r) (q : T.Same U r) :
 tieAt rich T U r := by cases rich;exact q;exact p

/-- Existence at a prescribed order, with no construction hypothesis. -/
def spectralOrder (rich : Bool) (r N : Nat) :=
 ∃ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length=N ∧ U.nodes.length=N ∧
   tieAt rich T U r ∧ ¬T.Isomorphic U ∧ ∀ k,T.trace k=U.trace k

theorem leastOrder (p : Nat → Prop) (m : Nat) (h : p m) :
 ∃ n, p n ∧ ∀ j,p j → n≤j := by
 induction m using Nat.strongRecOn with
 | ind m ih =>
   by_cases a : ∀ j,p j → m≤j
   · exact ⟨m,h,a⟩
   obtain ⟨j,t⟩ := Classical.not_forall.mp a
   obtain ⟨u,v⟩ := Classical.not_imp.mp t
   exact ih j (by omega) u

/-- The minimum exists. Its excess over the distance minimum is
    bounded above and below by absolute multiples of 2^r. -/
theorem spectralBand (rich : Bool) (r : Nat) (hr : 1≤r) :
 ∃ N, spectralOrder rich r N ∧ (∀ m, spectralOrder rich r m → N≤m) ∧
     price r+2^r≤N ∧ N≤price r+7*2^r := by
 obtain ⟨V,W,T,U,a,b,_,_,p,q,_,ne,e⟩ := Piece.sevenExtra r hr
 have top : spectralOrder rich r (price r+7*2^r) :=
   ⟨V,W,T,U,a,b,tieOfBoth rich p q,ne,e⟩
 obtain ⟨N,f,h⟩ := leastOrder _ _ top
 refine ⟨N,f,h,?_,h _ top⟩
 obtain ⟨_,_,_,_,size,_,c,g,k⟩ := f
 rw [←size]
 exact unrestricted hr (tieUniform c) g k

/-- Both starts have the same sharp cutoff. -/
theorem prefixBoth (rich : Bool) (r e L : Nat) (hr : 1≤r) (he : e<2^r) :
 (∀ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length≤price r+e →
    tieAt rich T U r → (∀ i≤L, T.trace i=U.trace i) → T.Isomorphic U) ↔
 span r+2*(e/2)≤L := by
 constructor
 · intro good
   apply Nat.le_of_not_gt
   intro bad
   obtain ⟨_,_,T,U,p,_,_,_,a,b,ne,f⟩ := delayWitness r e hr he (e/2) (by omega)
   exact ne (good _ _ T U (by omega) (tieOfBoth rich a b)
     (fun i v => Int.sub_eq_zero.mp (f.1 i (by omega))))
 · intro low V W T U h c eq
   exact (sharpPrefix r e L hr he).mpr low V W T U h (tieUniform c) eq

#print axioms spectralBand
#print axioms prefixBoth
end
end Distance.Tree
