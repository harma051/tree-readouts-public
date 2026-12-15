import Unlabelled
namespace Distance.Piece
open Tree

/-- One pair realizes every cutoff simultaneously. With k distance
    updates the least separating return length is 4·2^(r-k)-2 for k≤r.
    The ordinary trace takes twice the length of the diagonal test at k=0. -/
theorem instantPair (r : Nat) (hr : 1≤r) :
 ∃ (V W : Type) (T : Tree V) (U : Tree W),
   T.nodes.length=price r ∧ U.nodes.length=price r ∧
   T.Alike U r ∧ T.Same U r ∧ ¬T.Same U (r+1) ∧
   (∀ L k, T.EqualAt U L k ↔ k≤r ∧ L<4*2^(r-k)-2) ∧
   (∀ L k, T.Together U L k ↔ k≤r ∧ L<4*2^(r-k)-2) ∧
   T.TwoSites U (4*2^r-2) ((2:Int)^(2^r-1:Nat)) ∧
   (let j := 4*2^r-2
    let c := (2:Int)^(2^r-1:Nat)
    First (fun k => T.trace k-U.trace k) (j+j) ((↑(j+j) : Int)*c*c) ∧
      U.trace (j+j)<T.trace (j+j)) ∧
   (∃ a, T.freq (4*2^r-2) a%2=1 ∧ U.freq (4*2^r-2) a%2=0) ∧
   ¬T.WalkSame U 0 ∧ ¬T.Isomorphic U := by
 cases r with
 | zero => omega
 | succ n =>
   obtain ⟨P,Q,a,u,rule⟩ := scales n
   have l := a.left.forest a.left
   have t := a.right.forest a.right
   have b := a.left.forest a.right
   have w := a.high.mixed a.deep 2
   have e := fitsIff l t b b (a.high.mixed a.high 2) (a.deep.mixed a.deep 2) w w
   have f := (e (n+1)).mpr (a.agree.arrange 1)
   have h := a.oneL.more a.noneR (by decide : 1≤1)
   have z := uniformConflict l t b b (a.high.mixed a.high 2) (a.deep.mixed a.deep 2) w w
     (n+1) h.1 h.2
   have v := u.doubleUp
   have sites := u.sites l t b
   have tr := u.traceGap a.left a.right l t b
   let j := 4*2^(n+1)-2
   have pos := amountPos n
   have g := (v.diag l t).2
   rw [show 4*2^(n+1)-4+2=j by unfold j; have := Nat.two_pow_pos (n+1); omega] at g sites tr
   have large : (tree b b).trace (j+j)<(tree l t).trace (j+j) := by
     have G := tr.2
     dsimp only at G
     have npos : (0:Int)< ↑(j+j) := by
       unfold j; have := Nat.two_pow_pos (n+1); omega
     have := Int.mul_pos (Int.mul_pos npos pos) pos
     omega
   obtain ⟨c,o⟩ := oddFreq l t j (by intro e; dsimp only at g; rw [e,Int.sub_self] at g; omega)
   have even := evenFreq b j c
   have split : ¬ (tree l t).WalkSame (tree b b) 0 := by
     intro g
     rw [initialMatch g] at o
     omega
   let T := tree l t
   let U := tree b b
   have basic : T.AtRound U 1 (n+1+1) := by
     have iffE (k) : T.Together U 1 k ↔ T.Alike U k :=
       exists_congr fun _ => forall_congr' fun _ => short T U (by decide : 1<2) k _ _
     constructor
     · intro d
       obtain ⟨m,v⟩ := (iffE _).mp d
       exact z ⟨m,fun x => (v x).weaken⟩
     · intro k d
       obtain rfl := Nat.succ.inj d
       exact (iffE _).mpr f
   have fast : ¬T.Together U (cutoff (n+1)) 0 := by
     rintro ⟨m,d⟩
     have eq : T.freq j c=U.freq j c :=
       counts (T:=T) (U:=U) m (fun x => T.walks x x j) (fun x => U.walks x x j)
         (fun x => (d x).2 j (Nat.le_refl _)) c
     rw [eq] at o
     exact absurd (o.symm.trans even : 1=0) (by decide)
   have ladder : ∀ s k, n+1=s+k+1 → ∀ L, cutoff s≤L → L<cutoff (s+1) → T.AtRound U L (k+1) ∧ ¬T.EqualAt U L (k+1) := by
     intro s k h L lo hi
     refine closeRule u l t b a.high a.deep (rule s k (by omega) L lo hi) ?_
     rw [level]
     have mono : ∀ x, cutoff (s+1)≤cutoff (s+x+1) := by
       intro x
       induction x with
       | zero => exact Nat.le_refl _
       | succ x ih => exact Nat.le_trans ih (Nat.le_of_lt (increase _))
     rw [h]
     exact Nat.lt_of_lt_of_le hi (mono k)
   have ht := tradeoff basic fast (fun s k h L lo hi => (ladder s k h L lo hi).1)
   have plain := plainTrade z ⟨c,o,even⟩ ladder ht
   refine ⟨_,_,tree l t,tree b b,(a.orders 1).1,(a.orders 1).2,f,?_,z,
     plain,ht,sites,⟨tr,large⟩,
     ⟨c,o,even⟩,split,fun i => split (invariant i 0)⟩
   obtain ⟨m,c⟩ := f
   exact ⟨m,fun x => (c x).weaken⟩

/-- The single-tree minimum can also be attained while diagonal walk
    counts separate the two vertices at initialization. -/
theorem instantOrbit (r : Nat) (hr : 1≤r) :
 ∃ (V : Type) (T : Tree V) (x y : V), 3*T.nodes.length=7*4^r+2 ∧
   T.EC T r x y ∧ T.Color T r x y ∧ ¬T.Color T (r+1) x y ∧
   First (fun i => T.walks x x i - T.walks y y i) (4*2^r-2) ((2:Int)^(2^r-1:Nat)) ∧
   T.walks x x≠T.walks y y ∧ ¬T.Orbit x y := by
 cases r with
 | zero => omega
 | succ n =>
   obtain ⟨P,Q,p,g⟩ := family n
   have f := centersSplit p
   have c := centersAgree p
   have d := g.diag p.left p.right
   rw [show 4*2^(n+1)-4+2=4*2^(n+1)-2 by have := Nat.two_pow_pos (n+1); omega] at d
   refine ⟨_,tree p.left p.right,.inl none,.inr none,?_,c,c.weaken,f,
     d,?_,fun e => f (e.equal _)⟩
   case refine_2 =>
     intro e
     have u := d.2
     dsimp only at u
     rw [e,Int.sub_self] at u
     have := amountPos n
     omega
   change 3*(P.linked Q).nodes.length=_
   simp only [linked,mix,plant,List.length_append,List.length_map,List.length_cons,p.sizeL,p.sizeR]
   have := formula n; rw [Nat.pow_succ]; omega

#print axioms instantPair
#print axioms instantOrbit
end Distance.Piece
