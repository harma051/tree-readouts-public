import Spacing
namespace Distance.Piece
open Tree
variable {P Q : Piece} {n j k : Nat}

def markedChild (P : Piece) (n : Nat) (x : P.V) :=
 ∃ z, P.d x z=1 ∧ P.ht z=P.ht x+1 ∧ P.red n z

theorem markedPlant (P : Piece) (n x) :
 P.plant.markedChild n (some x) ↔ P.markedChild n x := by
 constructor
 · rintro ⟨(_|z),a,b,c⟩
   · simp [plant] at b
   · exact ⟨z,a,Nat.succ.inj b,(P.redPlant n z).mp c⟩
 · rintro ⟨z,a,b,c⟩
   exact ⟨some z,a,congrArg Nat.succ b,(P.redPlant n z).mpr c⟩

theorem markedLeft (P Q : Piece) (u : 1≤k) (n x) :
 (P.mix Q k).markedChild n (.inl x) ↔ P.markedChild n x := by
 constructor
 · rintro ⟨z|z,a,b,c⟩
   · exact ⟨z,a,b,(redLeft P Q u _ _).mp c⟩
   · change P.ht x+Q.ht z+k=1 at a
     change Q.ht z=P.ht x+1 at b
     omega
 · rintro ⟨z,a,b,c⟩
   exact ⟨.inl z,a,b,(redLeft P Q u _ _).mpr c⟩

theorem markedRight (P Q : Piece) (u : 1≤k) (n x) :
 (P.mix Q k).markedChild n (.inr x) ↔ Q.markedChild n x := by
 constructor
 · rintro ⟨z|z,a,b,c⟩
   · change Q.ht x+P.ht z+k=1 at a
     change P.ht z=Q.ht x+1 at b
     omega
   · exact ⟨z,a,b,(redRight P Q u _ _).mp c⟩
 · rintro ⟨z,a,b,c⟩
   exact ⟨.inr z,a,b,(redRight P Q u _ _).mpr c⟩

/-- j extra vertices on the inner side of each designated endpoint. -/
structure Arms (n j : Nat) (P Q : Piece) (x : P.plant.V) (y : Q.plant.V) : Prop where
 left : P.Sound
 right : Q.Sound
 high : P.Tall (n+1+j)
 deep : Q.Tall (n+1+j)
 sizeL : P.nodes.length=price n+j
 sizeR : Q.nodes.length=price n+j
 agree : P.Fits Q n
 here : P.plant.ht x=j
 there : Q.plant.ht y=j
 tie : P.plant.C Q.plant (n+1) x y
 yes : P.plant.markedChild (n+1) x
 no : ¬Q.plant.markedChild (n+1) y

theorem arms (n j) : ∃ P Q x y, Arms n j P Q x y := by
 induction j with
 | zero =>
   obtain ⟨P,Q,a⟩ := pairs n
   refine ⟨P,Q,none,none,a.left,a.right,a.high,a.deep,a.sizeL,a.sizeR,a.agree,
     rfl,rfl,a.agree.up.1,?_,?_⟩
   · obtain ⟨x,⟨h,g⟩,_⟩ := a.oneL
     exact ⟨some x,congrArg Nat.succ h,congrArg Nat.succ h,(P.redPlant _ _).mpr g⟩
   · rintro ⟨(_|y),u,v,w⟩
     · contradiction
     · exact a.noneR y ⟨Nat.succ.inj v,(Q.redPlant _ _).mp w⟩
 | succ j ih =>
   obtain ⟨P,Q,x,y,a⟩ := ih
   refine ⟨P.plant,Q.plant,some x,some y,a.left.planted,a.right.planted,
     a.high.planted,a.deep.planted,?_,?_,a.agree.plant,congrArg Nat.succ a.here,
     congrArg Nat.succ a.there,a.agree.plant.up.2 x y a.tie,
     (markedPlant _ _ _).mpr a.yes,mt (markedPlant _ _ _).mp a.no⟩
   · simp [plant,a.sizeL,Nat.add_assoc]
   · simp [plant,a.sizeR,Nat.add_assoc]

variable {x : P.plant.V} {y : Q.plant.V}

theorem Arms.together (a : Arms n j P Q x y) (k) :
 (P.plant.mix Q.plant k).C (P.plant.mix Q.plant k) (n+1) (.inl x) (.inr y) :=
 (a.tie.keep a.agree.sym.plant k).trans (swap Q.plant P.plant k _ (.inl y))

theorem Arms.odd (a : Arms n j P Q x y) :
 (tree a.left a.right).EC (tree a.left a.right) (n+1) (.inl x) (.inr y) ∧
 ¬(tree a.left a.right).Color (tree a.left a.right) (n+2) (.inl x) (.inr y) := by
 refine ⟨(convert _ _ _ _ a.high a.deep a.high a.deep _ _ _).mpr (a.together 1),?_⟩
 rintro ⟨_,m,u⟩
 obtain ⟨z,h,g,r⟩ := (markedLeft P.plant Q.plant (by decide : 1≤1) _ _).mpr a.yes
 have t := readRed a.left a.right a.left a.right a.high a.deep a.high a.deep n
   z _ (u z).2 r
 apply a.no
 apply (markedRight P.plant Q.plant (by decide : 1≤1) _ _).mp
 refine ⟨m.f z,(u z).1.symm.trans h,?_,t⟩
 have f := (u z).2.radius
 rw [ecc _ _ a.high a.deep,ecc _ _ a.high a.deep] at f
 change (P.linked Q).ht (m.f z)=Q.plant.ht y+1
 change (P.linked Q).ht z=P.plant.ht x+1 at g
 have := a.here
 have := a.there
 omega

end Distance.Piece
