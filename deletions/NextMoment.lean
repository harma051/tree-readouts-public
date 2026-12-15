import VertexTrace
import SharpMoments
namespace Distance.Piece
open Tree
variable {P Q : Piece} {i : Nat} {c : Int}

theorem Lead.vertexSites (e : P.Lead Q i c)
 (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (b : (P.mix Q 2).Sound) :
 (rooted (l.planted.forest r.planted)).TwoSites (rooted (b.planted.forest b.planted)) (i+2) c := by
 let j := i+2
 let D := forkRoot l r
 let E := atRootBlock (b.planted.forest b.planted)
 have s : E.snd.child.row=E.fst.child.row := by
   funext n
   rw [E.snd.decompose,E.fst.decompose]
   rfl
 obtain ⟨p,h,t⟩ := e.rootPair l r b
 have a : ∀ k<j, D.fst.child.row k=E.fst.child.row k :=
   fun k u => Int.sub_eq_zero.mp (h.1 k u)
 have both (k) (v : k≤j) :
     D.fst.child.row k-E.fst.child.row k+(D.snd.child.row k-E.fst.child.row k)=0 :=
   t.1 k (by unfold j at v; omega)
 have w : ∀ k<j, D.snd.child.row k=E.fst.child.row k := by
   intro k u
   have := both k (by omega)
   rw [a k u] at this
   omega
 let f : (P.parallel Q 2).V → (P.crossed Q 2).V
   | .inl none => .inl none
   | .inr none => .inr none
   | .inl (some (.inl x)) => .inl (some (.inl x))
   | .inl (some (.inr x)) => .inr (some (.inl x))
   | .inr (some (.inl y)) => .inl (some (.inr y))
   | .inr (some (.inr y)) => .inr (some (.inr y))
 let g : (P.crossed Q 2).V → (P.parallel Q 2).V
   | .inl none => .inl none
   | .inr none => .inr none
   | .inl (some (.inl x)) => .inl (some (.inl x))
   | .inr (some (.inl x)) => .inl (some (.inr x))
   | .inl (some (.inr y)) => .inr (some (.inl y))
   | .inr (some (.inr y)) => .inr (some (.inr y))
 let m : Match (P.parallel Q 2).V (P.crossed Q 2).V :=
   ⟨f,g,by rintro ((_ | (_|_))|(_ | (_|_))) <;> rfl,
     by rintro ((_ | (_|_))|(_ | (_|_))) <;> rfl⟩
 let T := rooted (l.planted.forest r.planted)
 let U := rooted (b.planted.forest b.planted)
 let L : (P.parallel Q 2).plant.V := some (.inl none)
 let R : (P.parallel Q 2).plant.V := some (.inr none)
 have rest : ∀ v, v≠L → v≠R → ∀ k<j+2, T.walks v v k=U.walks (m.opt.f v) (m.opt.f v) k := by
   rintro (_|(_ | (x|x))|(_ | (y|y))) u v k z
   · exact Int.sub_eq_zero.mp (p.1 k (by unfold j at z; omega))
   · exact False.elim (u rfl)
   · exact D.fst.child.fst.delay E.fst.child.fst a k z x
   · exact D.fst.child.snd.delay E.snd.child.fst (j:=j)
       (fun t h => (a t h).trans (congrFun s.symm t)) k z x
   · exact False.elim (v rfl)
   · exact D.snd.child.fst.delay E.fst.child.snd w k z y
   · exact D.snd.child.snd.delay E.snd.child.snd (j:=j)
       (fun t h => (w t h).trans (congrFun s.symm t)) k z y
 refine ⟨m.opt,L,R,?_,?_,congrFun s.symm j,h.2,?_,rest⟩
 · intro k; unfold L R at k; cases k
 · intro v k z
   by_cases left : v=L
   · subst v; exact a k z
   by_cases right : v=R
   · subst v; exact (w k z).trans (congrFun s.symm k)
   exact rest v left right k (by unfold j; omega)
 · change D.snd.child.row j-E.snd.child.row j= -c
   have w := both j (Nat.le_refl _)
   have a : D.fst.child.row j-E.fst.child.row j=c := h.2
   rw [s]; omega

theorem raisedWitness (n : Nat) :
 ∃ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length=price (n+1)+1 ∧
   T.Alike U (n+1) ∧ T.Same U (n+1) ∧ ¬T.Isomorphic U ∧ T.JointGap U (cutoff (n+1)) (amount n) := by
 obtain ⟨P,Q,a,e⟩ := family n
 have l := a.left.forest a.left
 have r := a.right.forest a.right
 have b := a.left.forest a.right
 have t := (a.high.mixed a.deep 2).planted
 have u := rootConvert l.planted r.planted b.planted b.planted
   (a.high.mixed a.high 2).planted (a.deep.mixed a.deep 2).planted t t
 let T := rooted (l.planted.forest r.planted)
 let U := rooted (b.planted.forest b.planted)
 have g : T.JointGap U (cutoff (n+1)) (amount n) := by
   rw [←level]
   exact ⟨e.vertexSites l r b,e.vertexGap a.left a.right l r b⟩
 obtain ⟨m,w⟩ := a.more.agree.plant
 have v : T.Alike U (n+1) := ⟨m,fun x => (u _ _ _).mpr (w x)⟩
 refine ⟨_,_,T,U,?_,v,⟨m,fun x => ((u _ _ _).mpr (w x)).weaken⟩,?_,g⟩
 · change (P.parallel Q 2).plant.nodes.length=_
   simp only [plant,List.length_cons,List.length_map,a.more.sizeL]
 · intro iso
   have pos := amountPos n
   have j : (↑(cutoff (n+1)+cutoff (n+1)) : Int)≠0 := by rw [←level]; omega
   have z := g.2.2
   dsimp only at z
   rw [iso.trace,Int.sub_self] at z
   exact Int.mul_ne_zero (Int.mul_ne_zero j (by omega)) (by omega) z.symm

end Distance.Piece

namespace Distance.Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {r : Nat}

/-- The same signed pair of local defects and the same first spectral
    moment persist throughout the first two ambiguous orders. -/
theorem throughNext (hr : 1≤r) (c : T.Same U r) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length≤price r+1) :
 T.TraceGap U (cutoff r) ((2:Int)^(2^r-1:Nat)) := by
 by_cases g : T.nodes.length≤price r
 · exact (forcedWalks hr c ne (onBoundary hr g c ne)).2
 obtain ⟨n,rfl⟩ : ∃ n, r=n+1 := ⟨r-1,by omega⟩
 obtain ⟨_,_,_,_,a,_,p,b,w⟩ := Piece.raisedWitness n
 exact ((uniqueNext c ne (by omega) p b a).gap _ _).mpr (.inl w)

theorem nextBalance (hr : 1≤r) (c : T.Same U r) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length≤price r+1) (i : Nat) (u : i≤cutoff r) :
 T.trace (i+i)-U.trace (i+i) = (↑i : Int)*(T.squareTotal i-U.squareTotal i) := by
 rcases throughNext hr c ne h with g|g
 · exact g.balance i u
 · rw [←Int.neg_sub, g.balance i u,←Int.mul_neg,Int.neg_sub]

theorem nextMoment (hr : 1≤r) (h : T.nodes.length≤price r+1) (e : T.Same U r)
 (t : T.trace (cutoff r+cutoff r)=U.trace (cutoff r+cutoff r)) : T.Isomorphic U := by
 apply Classical.byContradiction
 intro ne
 have z : 0<cutoff r := by unfold cutoff; have := Nat.two_pow_pos r; omega
 have j : (↑(cutoff r+cutoff r) : Int)≠0 := by omega
 have c : (2:Int)^(2^r-1:Nat)≠0 := powTwoNZ _
 have g := Int.mul_ne_zero (Int.mul_ne_zero j c) c
 rcases throughNext hr e ne h with ⟨_,_,a⟩|⟨_,_,a⟩ <;>
   dsimp only at a <;> rw [t,Int.sub_self] at a <;> exact g a.symm

theorem nextBudget (r L : Nat) (hr : 1≤r) :
 (∀ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length≤price r+1 →
   T.Same U r → (∀ i≤L, T.trace i=U.trace i) → T.Isomorphic U) ↔
 cutoff r+cutoff r≤L := by
 constructor
 · exact fun h => (momentBudget r L hr).mp (fun V W T U l => h V W T U (by omega))
 · exact fun low _ _ _ _ h p q => nextMoment hr h p (q _ low)

#print axioms throughNext
#print axioms nextBalance
#print axioms nextMoment
#print axioms nextBudget
end Distance.Tree
