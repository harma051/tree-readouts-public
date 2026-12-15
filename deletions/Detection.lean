import ShapeStates
namespace Distance.GF
open Series Tree
noncomputable section

open Piece
variable {n K M : Nat} {l r : List (Shape n)}

theorem firstFour (d : Nat) (h : 3≤d) :
 Four 12 0 (eval d (Crown.A d)) (eval d (Crown.B d)) (eval d (Crown.C d)) (eval d (Crown.C d)) := by
 obtain ⟨m,rfl⟩ : ∃ m,d=m+3 := ⟨d-3,by omega⟩
 let k := m+2
 let u := starShape k 0
 let v := starShape k 1
 let w := starShape k 2
 have a : Crown.A (k+1)=bag ([u,w]++[u,w]) :=
   bagEq.mpr ((List.Perm.swap w u [w]).cons u)
 have c : Crown.C (k+1)=bag ([u,w]++[v,v]) :=
   bagEq.mpr (List.perm_middle (a:=w) (l₁:=[v,v]) (l₂:=[] ) |>.cons u)
 have b : Crown.B (k+1)=bag ([v,v]++[v,v]) := rfl
 have g : bag ([v,v]++[u,w])=bag ([u,w]++[v,v]) := bagEq.mpr List.perm_append_comm
 have y := crossed (stars m) (stars m) (by decide) (by decide) (K:=12) (M:=0) (by unfold Limit Window;decide) (productLaw basePower basePower _)
 have p : Four 12 0 (eval (k+1) (bag ([u,w]++[u,w]))) (eval (k+1) (bag ([v,v]++[v,v])))
     (eval (k+1) (bag ([u,w]++[v,v]))) (eval (k+1) (bag ([v,v]++[u,w]))) := by
   simp only [evalBag,forestAdd]
   exact y
 rw [g,←c,←a,←b] at p
 exact p

theorem see (h : Swap n K M l r) : Seen K M (forest n l) (forest n r) := by
 induction h using Swap.rec
   (motive_2:=fun d k m a b c e _ => Four k m (eval d a) (eval d b) (eval d c) (eval d e)) with
 | first s g p =>
   rcases p with ⟨a,b⟩|⟨a,b⟩ <;> rw [forestPerm a,forestPerm b,forestAdd,forestAdd,duo,duo]
   · exact seenPad _ (seenPair (Nat.zero_le _) (firstFour _ g))
   · exact seenPad _ (seenRev (seenPair (Nat.zero_le _) (firstFour _ g)))
 | pair s _ lim a b p =>
   rw [forestPerm a,forestPerm b,forestAdd,forestAdd,duo,duo]
   exact seenPad _ (seenPair lim p)
 | under s _ lim a b p =>
   rw [forestPerm a,forestPerm b,forestCons,forestCons,evalBag,evalBag,jc,jc (roof _)]
   exact seenPad _ (seenRaise lim p)
 | cross _ _ lim p q =>
   simp only [evalBag,forestAdd]
   exact crossing p q lim
 | wrap s _ lim p => simp only [evalBag,forestCons];exact wrapFour _ p lim
 | left _ p => exact fourLeft p
 | right _ p => exact fourRight p

theorem seeFour {a b c d : Shape n} (h : Square n K M a b c d) :
 Four K M (eval n a) (eval n b) (eval n c) (eval n d) := by
 induction h using Square.rec
   (motive_1:=fun d k m l r _ => Seen k m (forest d l) (forest d r)) with
 | first s g p => exact see (.first s g p)
 | pair s u lim a b _ => exact see (.pair s u lim a b)
 | under s u lim a b _ => exact see (.under s u lim a b)
 | cross _ _ lim p q =>
   simp only [evalBag,forestAdd]
   exact crossing p q lim
 | wrap s _ lim p => simp only [evalBag,forestCons];exact wrapFour _ p lim
 | left _ p => exact fourLeft p
 | right _ p => exact fourRight p

theorem seenGap {a b : State} (h : Seen K M a b) : Found K M a.f b.f := by
 obtain ⟨_,_,_,_,_,e,_,_,q,l,_,P⟩ := h
 exact found l.1 q e P

theorem extraEdge {a b : State} (s : State) (h : Seen K M a b) : Found K M (edge a s) (edge b s) := by
 obtain ⟨i,j,u,v,_,e,g,m,q,lim,_,P⟩ := h
 have r := prodH m s.r
 rw [ms] at r
 have k := lowerH (lossH (denU _) (denU _) (denH r)) (j:=j) (by omega)
 apply found lim.1 _ e P
 rw [show edge a s ⊟ edge b s=a.f ⊟ b.f ⊟ (loss (den (a.r ⊠ s.r)) ⊟ loss (den (b.r ⊠ s.r)))
     by funext i;simp only [atSub,atPlus,edge];omega]
 simpa using subH q k

#print axioms see
end
end Distance.GF
