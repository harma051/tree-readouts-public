import WalkTransport
import Diagonal
namespace Distance.Tree
variable {V W D E : Type} {T : Tree V} {U : Tree W} {R : Tree D} {S : Tree E}
 {r : Nat}

/-- Both the initialization cost and the first distinguishing
    spectral moment are forced by minimal order. -/
def ReturnLaw (T : Tree V) (U : Tree W) (r : Nat) :=
 (∀ L k, T.EqualAt U L k ↔ k≤r ∧ L<cutoff (r-k)) ∧
 (let j := cutoff r
  let c := (2:Int)^(2^r-1:Nat)
  T.TraceGap U j c)

theorem SamePair.law (p : T.SamePair U R S) : T.ReturnLaw U r ↔ R.ReturnLaw S r := by
 exact ⟨fun h => ⟨fun l k => p.prefix.symm.trans (h.1 l k),(p.gap _ _).mp h.2⟩,
   fun h => ⟨fun l k => p.prefix.trans (h.1 l k),(p.gap _ _).mpr h.2⟩⟩

theorem lawWitness (r : Nat) (hr : 1≤r) :
 ∃ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length=price r ∧
   T.Alike U r ∧ T.Same U r ∧ ¬T.Isomorphic U ∧ T.ReturnLaw U r := by
 obtain ⟨V,W,T,U,h,_,e,p,_,w,_,sites,tr,_,_,ne⟩ := Piece.instantPair r hr
 exact ⟨V,W,T,U,h,e,p,ne,w,.inl ⟨sites,tr.1⟩⟩

theorem firstLawFive : Examples.L.ReturnLaw Examples.R 1 := by
 obtain ⟨_,_,_,_,h,e,_,ne,p⟩ := lawWitness 1 (by decide)
 exact (onlyFive e ne h).law.mp p

theorem firstLawSeven : Examples.X.ReturnLaw Examples.Y 1 :=
 ⟨Examples.sevenTrade,.inr ⟨Examples.sevenSites,Examples.traceSeven⟩⟩

theorem forcedWalks (hr : 1≤r) (c : T.Same U r) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price r) : T.ReturnLaw U r := by
 match r with
 | 0 => omega
 | 1 =>
   rcases exactlyTwo c ne h with p|p
   · exact p.law.mpr firstLawFive
   · exact p.law.mpr firstLawSeven
 | n+2 =>
   obtain ⟨_,_,_,_,j,_,q,b,f⟩ := lawWitness (n+2) hr
   have p : T.SamePair U _ _ := uniqueMinimum c ne h q b j
   exact p.law.mpr f

theorem forcedMoment (hr : 1≤r) (c : T.Same U r) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price r) :
 let j := cutoff r
 let a := (2:Int)^(2^r-1:Nat)
 (∀ i<j+j, T.trace i=U.trace i) ∧
 (T.trace (j+j)-U.trace (j+j)).natAbs=(j+j)*a.natAbs*a.natAbs := by
 rcases (forcedWalks hr c ne h).2 with ⟨_,p,q⟩|⟨_,p,q⟩
 all_goals dsimp only at p q
 · exact ⟨fun i l => by have := p i l; omega,by rw [q,Int.natAbs_mul,Int.natAbs_mul]; rfl⟩
 · exact ⟨fun i l => by have := p i l; omega,by
     rw [←Int.natAbs_neg,Int.neg_sub,q,Int.natAbs_mul,Int.natAbs_mul]; rfl⟩

def squareTotal (T : Tree V) (i : Nat) := T.moment i (fun z => z*z)

theorem JointGap.balance {j c} (g : T.JointGap U j c) (i : Nat) (h : i≤j) :
 T.trace (i+i)-U.trace (i+i) = (↑i : Int)*(T.squareTotal i-U.squareTotal i) := by
 by_cases a : i=j
 · subst i
   unfold squareTotal
   rw [g.1.squares]
   have t := g.2.2
   dsimp only at t
   rw [t,Int.natCast_add,Int.add_mul,Int.add_mul,←Int.mul_assoc,←Int.mul_assoc,
       show (↑j : Int)*2=↑j+↑j by omega,Int.add_mul,Int.add_mul]
 have p : T.squareTotal i=U.squareTotal i := g.1.shorter i (by omega) _
 rw [p,Int.sub_self,Int.mul_zero]
 exact g.2.1 _ (by omega)

/-- At each length through the first local discrepancy, the global
    discrepancy at twice the length is a multiple of the local one. -/
theorem forcedBalance (hr : 1≤r) (c : T.Same U r) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price r) (i : Nat) (u : i≤cutoff r) :
 T.trace (i+i)-U.trace (i+i) = (↑i : Int)*(T.squareTotal i-U.squareTotal i) := by
 rcases (forcedWalks hr c ne h).2 with g|g
 · exact g.balance i u
 · rw [←Int.neg_sub, g.balance i u,←Int.mul_neg,Int.neg_sub]

#print axioms forcedWalks
#print axioms forcedBalance
end Distance.Tree
