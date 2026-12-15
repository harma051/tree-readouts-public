import RectTrace
import NextMoment

namespace Distance.Piece
open Tree

theorem fromTrace {V W : Type} {T : Tree V} {U : Tree W} {k : Nat} {a b : Int}
 (h : First (fun i => T.trace i-U.trace i) k ((↑k : Int)*a*b))
 (pos : 0<k) (x : 0<a) (y : 0<b) : ¬T.Isomorphic U := by
 intro iso
 have e := h.2
 dsimp only at e
 rw [iso.trace,Int.sub_self] at e
 exact Int.mul_ne_zero (Int.mul_ne_zero (by omega) (by omega)) (by omega) e.symm

/-- Add a parent in just one of the two groups on each side of
    the central edge. This costs two vertices and delays the trace
    by two steps while preserving the number of distance rounds. -/
theorem delayed (r : Nat) (hr : 1≤r) :
 ∃ (V W : Type) (T : Tree V) (U : Tree W),
   T.nodes.length=price r+2 ∧ U.nodes.length=price r+2 ∧
   T.Alike U r ∧ T.Same U r ∧ ¬T.Isomorphic U ∧
   (let k := cutoff r+cutoff r+2
    let c := (2:Int)^(2^r-1:Nat)
    First (fun i => T.trace i-U.trace i) k ((↑k : Int)*c*c)) := by
 obtain ⟨n,rfl⟩ : ∃ n, r=n+1 := ⟨r-1,by omega⟩
 obtain ⟨P,Q,a,e⟩ := family n
 have l := a.left.planted.forest a.left
 have t := a.right.planted.forest a.right
 have v := a.left.planted.forest a.right
 have w := a.right.planted.forest a.left
 have h := fitsIff l t v w (sideTall true a.high a.high) (sideTall true a.deep a.deep)
   (sideTall true a.high a.deep) (sideTall true a.deep a.high)
 have c := (h (n+1)).mpr (a.agree.plant.rectangle a.agree 1)
 have g := mixedTrace e.raise e a.left.planted a.right.planted a.left a.right l t v w
 rw [level,show cutoff (n+1)+2+cutoff (n+1)=cutoff (n+1)+cutoff (n+1)+2 by omega] at g
 refine ⟨_,_,tree l t,tree v w,?_,?_,c,?_,fromTrace g (by omega) (amountPos _) (amountPos _),g⟩
 · change ((P.plant.mix P 2).linked (Q.plant.mix Q 2)).nodes.length=_
   simp only [linked,mix,plant,List.length_append,List.length_map,List.length_cons,a.sizeL,a.sizeR,price]
   omega
 · change ((P.plant.mix Q 2).linked (Q.plant.mix P 2)).nodes.length=_
   simp only [linked,mix,plant,List.length_append,List.length_map,List.length_cons,a.sizeL,a.sizeR,price]
   omega
 · obtain ⟨m,f⟩ := c
   exact ⟨m,fun x => (f x).weaken⟩

end Distance.Piece
namespace Distance.Tree

/-- Exact range in the order variable for the sharp trace cutoff.
    The counterexample even starts from eccentricities. -/
theorem momentRange (r N : Nat) (hr : 1≤r) :
 (∀ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length≤N →
   T.Same U r → T.trace (cutoff r+cutoff r)=U.trace (cutoff r+cutoff r) →
   T.Isomorphic U) ↔ N≤price r+1 := by
 constructor
 · intro h
   apply Nat.le_of_not_gt
   intro big
   obtain ⟨V,W,T,U,t,_,_,s,b,f⟩ := Piece.delayed r hr
   exact b (h V W T U (by omega) s (Int.sub_eq_zero.mp (f.1 _ (by omega))))
 · exact fun small _ _ _ _ t e a => nextMoment hr (Nat.le_trans t small) e a

theorem prefixRange (r N : Nat) (hr : 1≤r) :
 (∀ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length≤N →
   T.Alike U r → (∀ i≤cutoff r+cutoff r+1, T.trace i=U.trace i) →
   T.Isomorphic U) ↔ N≤price r+1 := by
 constructor
 · intro h
   apply Nat.le_of_not_gt
   intro big
   obtain ⟨V,W,T,U,t,_,s,_,b,f⟩ := Piece.delayed r hr
   exact b (h V W T U (by omega) s (fun i l => Int.sub_eq_zero.mp (f.1 i (by omega))))
 · rintro small _ _ _ _ t ⟨m,e⟩ a
   exact nextMoment hr (Nat.le_trans t small) ⟨m,fun x => (e x).weaken⟩ (a _ (by omega))

#print axioms Piece.delayed
#print axioms momentRange
#print axioms prefixRange
end Distance.Tree
