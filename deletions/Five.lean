import CenterDegree
namespace Distance.Piece
open Tree
variable {P Q : Piece} {j k n D : Nat}

/-- Reserve one incident edge at each root for its future parent. -/
structure Capacity (P : Piece) (k : Nat) (D : Nat := 4) : Prop where
 roots : P.nodes.countP (fun x => P.ht x == 0) = k
 bound : ∀ v, P.nodes.countP (fun x => P.d v x == 1) + (if P.ht v=0 then 1 else 0) ≤ D+1

theorem capacityLeaf : leaf.Capacity 1 := ⟨rfl,fun _ => by simp [leaf]⟩

theorem plusTwo (P : Piece) (i : Nat) :
 P.nodes.countP (fun x => i + P.ht x + 2 == 1)=0 := by
 apply List.countP_eq_zero.mpr
 intro a _
 simp

theorem Capacity.mix (p : P.Capacity j D) (q : Q.Capacity k D) : (P.mix Q 2).Capacity (j+k) D := by
 constructor
 · simp only [Piece.mix,List.countP_append,List.countP_map,Function.comp_def,Sum.elim_inl,
     Sum.elim_inr,p.roots,q.roots]
 · rintro (v|v)
   · simp only [Piece.mix,List.countP_append,List.countP_map,Function.comp_def,Sum.elim_inl,
       plusTwo,Nat.add_zero]
     exact p.bound v
   · simp only [Piece.mix,List.countP_append,List.countP_map,Function.comp_def,Sum.elim_inr,
       plusTwo,Nat.zero_add]
     exact q.bound v

theorem Capacity.planted (p : P.Capacity j D) (small : j≤D) : P.plant.Capacity 1 D := by
 constructor
 · simp [plant,Function.comp_def]
 · rintro (_|v)
   · simp [plant,Function.comp_def,p.roots]
     omega
   · simp [plant,Function.comp_def,List.countP_cons,List.countP_map]
     simpa using p.bound v

theorem plusOne (p : P.Capacity 1 D) (i : Nat) :
 P.nodes.countP (fun x => i + P.ht x + 1 == 1) = if i=0 then 1 else 0 := by
 by_cases a : i=0
 · simp [a,p.roots]
 rw [if_neg a,List.countP_eq_zero]
 intro x _
 simp [a]

theorem cappedLe (small : j≤D) (l : P.Sound) (r : Q.Sound) (p : P.Capacity j D) (q : Q.Capacity j D)
 (v : (P.linked Q).V) : (tree l r).deg v≤D+1 := by
 have a := p.planted small
 have b := q.planted small
 change (((P.linked Q).nodes.map ((P.linked Q).d v)).count 1)≤D+1
 rcases v with v|v
 · simp only [linked,mix,List.count_eq_countP,List.countP_map,List.countP_append,
      Function.comp_def,plusOne b]
   exact a.bound v
 · simp only [linked,mix,List.count_eq_countP,List.countP_map,List.countP_append,
      Function.comp_def,plusOne a]
   rw [Nat.add_comm]
   exact b.bound v

theorem capped (l : P.Sound) (r : Q.Sound) (p : P.Capacity D D) (q : Q.Capacity D D)
 (v : (P.linked Q).V) : (tree l r).deg v≤D+1 :=
 cappedLe (Nat.le_refl _) l r p q v

theorem boundedPairs (n : Nat) :
 ∃ P Q, Pair n P Q ∧ P.Capacity 2 ∧ Q.Capacity 2 := by
 induction n with
 | zero =>
   have a := capacityLeaf
   have b := a.planted (by decide)
   exact ⟨_,_,start,((a.mix a).planted (by decide)).mix a,b.mix b⟩
 | succ n ih =>
   obtain ⟨P,Q,p,u,v⟩ := ih
   have a := (u.mix u).planted (by decide)
   have b := (v.mix v).planted (by decide)
   have c := (u.mix v).planted (by decide)
   exact ⟨_,_,p.more,a.mix b,c.mix c⟩

theorem attainFive (n : Nat) :
 ∃ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length=price (n+1) ∧
   U.nodes.length=price (n+1) ∧ T.Same U (n+1) ∧ ¬T.Isomorphic U ∧
   (∀ x, T.deg x≤5) ∧ (∀ y, U.deg y≤5) := by
 obtain ⟨P,Q,a,i,j⟩ := boundedPairs n
 have l := a.left.forest a.left
 have t := a.right.forest a.right
 have b := a.left.forest a.right
 have w := a.high.mixed a.deep 2
 have e := fitsIff l t b b (a.high.mixed a.high 2) (a.deep.mixed a.deep 2) w w
 obtain ⟨m,z⟩ := (e (n+1)).mpr (a.agree.arrange 1)
 have h := a.oneL.more a.noneR (by decide : 1≤1)
 have g := mt (e (n+2)).mp (conflict h.1 h.2)
 exact ⟨_,_,tree l t,tree b b,(a.orders 1).1,(a.orders 1).2,⟨m,fun x => (z x).weaken⟩,
   fun p => g (Tree.preserved p _),capped l t (i.mix i) (j.mix j),capped b b (i.mix j) (i.mix j)⟩

end Distance.Piece
namespace Distance.Tree

/-- Exactly which degree bounds permit the unrestricted minimum order? -/
theorem exactDegree (r D : Nat) (hr : 2≤r) :
 (∃ (V W : Type) (T : Tree V) (U : Tree W),
   T.nodes.length=price r ∧ U.nodes.length=price r ∧ T.Same U r ∧ ¬T.Isomorphic U ∧
   (∀ x, T.deg x≤D) ∧ (∀ y, U.deg y≤D)) ↔ 5≤D := by
 obtain ⟨n,rfl⟩ : ∃ n, r=n+2 := ⟨r-2,by omega⟩
 constructor
 · rintro ⟨V,W,T,U,a,_,c,ne,left,_⟩
   obtain ⟨v,_⟩ : ∃ v, v∈T.nodes := by
     cases l : T.nodes with
     | nil => simp [l,price] at a
     | cons => exact ⟨_,List.mem_cons_self⟩
   obtain ⟨x,t,_⟩ := T.hasTop v
   exact Nat.le_trans (minimumDegree c ne a t) (left x)
 · intro h
   obtain ⟨V,W,T,U,a,b,c,g,p,q⟩ := Piece.attainFive (n+1)
   exact ⟨V,W,T,U,a,b,c,g,fun x => Nat.le_trans (p x) h,fun y => Nat.le_trans (q y) h⟩

#print axioms Piece.attainFive
#print axioms exactDegree
end Distance.Tree
