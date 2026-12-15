import Cutoffs
namespace Distance

def cutoff (n : Nat) := 4*2^n-2

theorem increase (n : Nat) : cutoff n<cutoff (n+1) := by
 unfold cutoff; rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega

theorem level (n : Nat) : 4*2^(n+1)-4+2=cutoff (n+1) := by
 unfold cutoff; have := Nat.two_pow_pos (n+1); omega

namespace Piece
open Tree
variable {P Q : Piece} {L n : Nat}

def Scale (P Q : Piece) (n : Nat) :=
 ∀ s k, n=s+k → ∀ L, cutoff s≤L → L<cutoff (s+1) → P.Rule Q L k

theorem scales (n) : ∃ P Q, Pair n P Q ∧
 P.Lead Q (4*2^(n+1)-4) (amount n) ∧ P.Scale Q n := by
 induction n with
 | zero =>
   refine ⟨_,_,start,firstLead,?_⟩
   intro s k h L v _
   rw [show k=0 by omega]
   rw [show s=0 by omega] at v
   exact baseRule v
 | succ n ih =>
   obtain ⟨P,Q,p,e,w⟩ := ih
   have z := Nat.two_pow_pos (n+1)
   have a : amount (n+1)=amount n*amount n+amount n*amount n := by
     unfold amount
     rw [show 2^(n+1+1)-1=(2^(n+1)-1)+(2^(n+1)-1)+1 by rw [Nat.pow_succ _ (n+1)]; omega,
       Int.pow_succ,powers]
     omega
   refine ⟨_,_,p.more,?_,?_⟩
   · rw [a,show 4*2^(n+1+1)-4=4*2^(n+1)-4+2+(4*2^(n+1)-4+2) by rw [Nat.pow_succ _ (n+1)]; omega]
     exact e.more
   intro s k h L low high
   cases k with
   | zero =>
     rw [show s=n+1 by omega,←level] at low
     exact highRule e p.left p.right (amountPos n) low
   | succ k =>
     refine Rule.up (w s k (by omega) L low high) e p.left p.right ?_
     rw [level]
     have mono (i j : Nat) (u : i≤j) : cutoff i≤cutoff j := by
       induction j with
       | zero => rw [show i=0 by omega]; exact Nat.le_refl _
       | succ j t =>
         by_cases b : i=j+1
         · rw [b]; exact Nat.le_refl _
         exact Nat.le_trans (t (by omega)) (Nat.le_of_lt (increase j))
     exact Nat.lt_of_lt_of_le high (mono _ _ (by omega))
end Piece

namespace Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {x : V} {y : W} {L M n r : Nat}

theorem DC.trim (h : T.DC U L n x y) (u : M≤L) : T.DC U M n x y := by
 induction n generalizing x y with
 | zero => exact ⟨h.1,fun i a => h.2 i (by omega)⟩
 | succ n ih =>
   obtain ⟨e,m,g⟩ := h
   exact ⟨ih e,m,fun i => ⟨(g i).1,ih (g i).2⟩⟩

theorem Together.trim (h : T.Together U L n) (u : M≤L) : T.Together U M n := by
 obtain ⟨m,e⟩ := h
 exact ⟨m,fun i => (e i).trim u⟩

theorem tradeoff (basic : T.AtRound U 1 (r+1))
 (fast : ¬ T.Together U (cutoff r) 0)
 (steps : ∀ s k, r=s+k+1 → ∀ L, cutoff s≤L → L<cutoff (s+1) → T.AtRound U L (k+1))
 (L k) :
 T.Together U L k ↔ k≤r ∧ L<cutoff (r-k) := by
 constructor
 · intro e
   have p : k≤r := by
     by_cases u : 1≤L
     · have := (exactRound T U basic k).mp (e.trim u); omega
     have w : T.Together U 1 k := by
       obtain ⟨m,g⟩ := e
       exact ⟨m,fun x => (short T U (by decide : 1<2) _ _ _).mpr
         ((short T U (by omega : L<2) _ _ _).mp (g x))⟩
     have := (exactRound T U basic k).mp w; omega
   refine ⟨p,?_⟩
   apply Nat.lt_of_not_ge
   intro z
   cases k with
   | zero => exact fast (e.trim z)
   | succ k => exact (steps (r-(k+1)) k (by omega) _ (Nat.le_refl _) (increase _)).1 (e.trim z)
 · rintro ⟨p,h⟩
   by_cases a : k=r
   · subst k
     rw [Nat.sub_self,show cutoff 0=2 by rfl] at h
     exact (basic.2 _ rfl).trim (by omega)
   let s := r-k-1
   have u := increase s
   rw [show r-k=s+1 by unfold s; omega] at h
   exact ((steps s k (by unfold s; omega) (cutoff (s+1)-1) (by omega) (by omega)).2 k rfl).trim (by omega)

#print axioms tradeoff
end Tree
end Distance
