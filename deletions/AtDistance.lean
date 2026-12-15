import CentralRoot
namespace Distance.Piece
open Tree
variable {P Q : Piece} {x : P.plant.V} {y : Q.plant.V} {n j : Nat}

theorem Arms.even (a : Arms n j P Q x y) :
 let T := rooted (a.left.planted.forest a.right.planted)
 T.EC T (n+1) (some (.inl x)) (some (.inr y)) ∧
 ¬T.Color T (n+2) (some (.inl x)) (some (.inr y)) := by
 have l := a.high.planted
 have r := a.deep.planted
 have p := a.left.planted
 have q := a.right.planted
 let both := P.plant.mix Q.plant 2
 refine ⟨(rootConvert p q p q l r l r _ _ _).mpr
   ((both.fitsSelf n).up.2 _ _ (a.together 2)),?_⟩
 rintro ⟨_,m,u⟩
 have yes := (markedPlant both _ _).mpr
    ((markedLeft P.plant Q.plant (by decide : 1≤2) _ _).mpr a.yes)
 obtain ⟨z,h,g,v⟩ := yes
 have t := rootRead p q p q l r l r n z _ (u z).2
   (show 0<both.plant.ht z by omega) v
 apply a.no
 apply (markedRight P.plant Q.plant (by decide : 1≤2) _ _).mp
 apply (markedPlant both _ _).mp
 refine ⟨m.f z,(u z).1.symm.trans h,?_,t⟩
 have f := (u z).2.radius
 rw [rootEcc p q l r,rootEcc p q l r] at f
 change (P.plant.box Q.plant).ht (m.f z)=Q.plant.ht y+1+1
 change (P.plant.box Q.plant).ht z=P.plant.ht x+1+1 at g
 have := a.here
 have := a.there
 omega

/-- Insert exactly D-1 internal path vertices between the former centers. -/
theorem separated (n D : Nat) (pos : 0<D) :
 ∃ (V : Type) (T : Tree V) (x y : V),
 T.nodes.length=2*price n+1+D ∧ T.d x y=D ∧ T.EC T (n+1) x y ∧
 ¬T.Color T (n+2) x y := by
 rcases (show (∃ j, D=j+j+1) ∨ ∃ j, D=j+j+2 by
   by_cases t : D%2=1
   · exact .inl ⟨D/2,by omega⟩
   · exact .inr ⟨D/2-1,by omega⟩) with ⟨j,rfl⟩|⟨j,rfl⟩
 · obtain ⟨P,Q,x,y,a⟩ := arms n j
   refine ⟨_,tree a.left a.right,.inl x,.inr y,?_,?_,a.odd⟩
   · change (P.linked Q).nodes.length=_
     simp only [linked,mix,plant,List.length_append,List.length_map,List.length_cons,a.sizeL,a.sizeR]
     omega
   · change P.plant.ht x+Q.plant.ht y+1=_
     rw [a.here,a.there]
 · obtain ⟨P,Q,x,y,a⟩ := arms n j
   refine ⟨_,rooted (a.left.planted.forest a.right.planted),some (.inl x),some (.inr y),?_,?_,a.even⟩
   · change (P.plant.box Q.plant).nodes.length=_
     simp only [box,mix,plant,List.length_append,List.length_map,List.length_cons,a.sizeL,a.sizeR]
     omega
   · change P.plant.ht x+Q.plant.ht y+2=_
     rw [a.here,a.there]

end Distance.Piece
namespace Distance.Tree

/-- A distance-sensitive minimum. The witness still agrees even with
    eccentricities and splits in the very next uniform round. -/
theorem exactSpacing (r D N : Nat) (hr : 2≤r) (hd : 0<D) :
 (∃ (V : Type) (T : Tree V) (x y : V), T.nodes.length≤N ∧ T.d x y=D ∧
   T.Color T r x y ∧ ¬T.Orbit x y) ↔ 7*4^r+3*D≤3*N+1 := by
 obtain ⟨n,rfl⟩ : ∃ n, r=n+2 := ⟨r-2,by omega⟩
 have eq := formula (n+1)
 rw [Nat.pow_succ]
 constructor
 · rintro ⟨V,T,x,y,h,d,e,f⟩
   have := spaceColor e f
   omega
 · intro h
   obtain ⟨V,T,x,y,t,d,e,f⟩ := Piece.separated (n+1) D hd
   exact ⟨V,T,x,y,by omega,d,e.weaken,fun g => f (g.equal _)⟩

theorem exactSpacingEC (r D N : Nat) (hr : 1≤r) (hd : 0<D) :
 (∃ (V : Type) (T : Tree V) (x y : V), T.nodes.length≤N ∧ T.d x y=D ∧
   T.EC T r x y ∧ ¬T.Orbit x y) ↔ 7*4^r+3*D≤3*N+1 := by
 obtain ⟨n,rfl⟩ : ∃ n, r=n+1 := ⟨r-1,by omega⟩
 have eq := formula n
 rw [Nat.pow_succ]
 constructor
 · rintro ⟨V,T,x,y,h,d,e,f⟩
   have := spaceEC e f
   omega
 · intro h
   obtain ⟨V,T,x,y,t,d,e,f⟩ := Piece.separated n D hd
   exact ⟨V,T,x,y,by omega,d,e,fun g => f (g.equal _)⟩

#print axioms Distance.Piece.separated
#print axioms exactSpacing
#print axioms exactSpacingEC
end Distance.Tree
