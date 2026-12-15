import Descent
namespace Distance.Tree
open GF Classical
noncomputable section

theorem quietFloor {n M} (q : Quiet n M) : 2^(n+1)≤M := by
 obtain ⟨V,T,k,d,a,b,h,u,v,e⟩ := q
 apply Nat.le_of_not_gt
 intro small
 obtain ⟨i,_,_,_,p,_,_,hit,_⟩ := see (shifts n h (by omega) d u)
 exact p (by rw [←hit.2,atSub];exact Int.sub_eq_zero.mpr (congrFun e i))

-- A bound on the smaller forest cost doubles with each further round.
def Excludes (n c : Nat) := ∀ M, Quiet n M → c≤M

theorem amplify {n c : Nat} (h : Excludes n c) (room : 4*c≤price (n+1)) :
 Excludes (n+1) (2*c) := by
 intro E q
 apply Nat.le_of_not_gt
 intro low
 have := h _ (quietStep q (by omega))
 omega

theorem propagation {n c : Nat} (h : Excludes n c) (room : 4*c≤price (n+1)) (s : Nat) :
 Excludes (n+s) (c*2^s) ∧ 4*(c*2^s)≤price (n+s+1) := by
 induction s with
 | zero => simpa using And.intro h room
 | succ s ih =>
   rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2]
   exact ⟨amplify ih.1 ih.2,by rw [price];have a := ih.2;rw [Nat.add_assoc] at a;omega⟩

theorem spectralTransfer {n c N s : Nat} {rich : Bool}
 (h : Excludes n c) (room : 4*c≤price (n+1))
 (p : spectralOrder rich (n+s+2) N) :
 price (n+s+2)+2*(c*2^s)≤N := by
 obtain ⟨v,r⟩ := propagation h room s
 apply Nat.le_of_not_gt
 intro low
 have := v _ (spectralStep p (by omega))
 by_cases z : c*2^s=0
 · obtain ⟨_,_,_,_,size,_,tie,ne,e⟩ := p
   have g := unrestricted (by omega) (tieUniform tie) ne e
   rw [z,Nat.mul_zero,Nat.add_zero] at low
   exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans g (Nat.le_of_eq size))) low
 omega

/-- Any improvement on the construction at ANY round from four on
forces an interior pair of size 306 through 353, with a quantitative budget. -/
theorem localObstruction {s N : Nat} {rich : Bool}
 (p : spectralOrder rich (s+4) N)
 (low : N<price (s+4)+7*2^(s+4)) :
 ∃ M, 8≤M ∧ M<56 ∧ Quiet 2 M ∧ price (s+4)+2*(M*2^s)≤N := by
 have rule (c : Nat) (a : c≤56) (h : Excludes 2 c) :
     price (s+4)+2*(c*2^s)≤N := by
   have u : spectralOrder rich (2+s+2) N := by rwa [show 2+s+2=s+4 by omega]
   have g := spectralTransfer h (by change 4*c≤298;omega) u
   rwa [show 2+s+2=s+4 by omega] at g
 have q : ∃ M, Quiet 2 M ∧ M<56 := by
   apply Classical.byContradiction
   intro bad
   have h := rule 56 (by decide) (fun M f => Nat.le_of_not_gt (fun g => bad ⟨M,f,g⟩))
   rw [Nat.pow_add,show 2^4=16 by decide] at low
   omega
 obtain ⟨m,g,v⟩ := q
 obtain ⟨k,e,b⟩ := leastOrder (Quiet 2) m g
 have a := b m g
 exact ⟨k,quietFloor e,by omega,e,rule k (by omega) b⟩

/-- A single sufficient condition for the exact answer at every r ≥ 4. -/
theorem exactIf (h : ¬Quiet 2 55) (s : Nat) (rich : Bool) :
 let N := price (s+4)+7*2^(s+4)
 spectralOrder rich (s+4) N ∧ ∀ m, spectralOrder rich (s+4) m → N≤m := by
 obtain ⟨V,W,T,U,a,b,_,_,p,q,_,ne,e⟩ := Piece.sevenExtra (s+4) (by omega)
 refine ⟨⟨V,W,T,U,a,b,tieOfBoth rich p q,ne,e⟩,?_⟩
 intro m u
 apply Nat.le_of_not_gt
 intro low
 obtain ⟨M,_,v,⟨A,S,k,d,x,y,f,g,l,r⟩,_⟩ := localObstruction u low
 exact h ⟨A,S,k,d,x,y,f,g,by omega,r⟩

#print axioms quietFloor
#print axioms spectralTransfer
#print axioms localObstruction
#print axioms exactIf
end
end Distance.Tree
