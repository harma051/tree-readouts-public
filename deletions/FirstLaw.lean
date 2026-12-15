import OddRows
namespace Distance.Examples
open Tree Piece

theorem stringPath (n : Nat) :
 ∃ (P : Piece) (v : P.V), P.Sound ∧ P.ht v=n ∧ P.nodes.length=n+1 := by
 induction n with
 | zero => exact ⟨leaf,(),singleton,rfl,rfl⟩
 | succ n ih =>
   obtain ⟨P,v,a,b,c⟩ := ih
   exact ⟨P.plant,some v,a.planted,congrArg Nat.succ b,by simp [plant,c]⟩

/-- Extend both selected vertices of the ten-vertex exception by equal paths.
    The six vertices outside the path between the new endpoints still balance. -/
theorem oddExample (j : Nat) :
 ∃ (V : Type) (T : Tree V) (x y : V), T.nodes.length=2*j+10 ∧ T.d x y=2*j+3 ∧
   T.Color T 1 x y ∧ ¬T.Color T 2 x y := by
 cases j with
 | zero =>
   obtain ⟨V,T,x,y,h,d,p,q,_⟩ := shortException
   exact ⟨V,T,x,y,h,d,p,q⟩
 | succ n =>
   obtain ⟨P,v,p,a,b⟩ := stringPath n
   let L := (stick.mix P 2).plant
   let R := (leaf.mix P 2).plant.mix tail 2
   let T := tree (edgeOK.forest p).planted ((singleton.forest p).planted.forest tailOK)
   let x : (L.linked R).V := .inl (some (some (.inr v)))
   let y : (L.linked R).V := .inr (some (.inl (some (.inr v))))
   let l : List (L.linked R).V :=
     [.inl (some (some (.inl none))),.inl (some (some (.inl (some ())))),
      .inr (some (.inl (some (.inl ())))),.inr (some (.inr none)),
      .inr (some (.inr (some none))),.inr (some (.inr (some (some ()))))]
   have s : T.nodes.length=2*(n+1)+10 := by
     change (L.linked R).nodes.length=_
     simp [L,R,linked,mix,plant,leaf,stick,tail,b]; omega
   have d : T.d x y=2*(n+1)+3 := by
     change (L.linked R).d x y=_
     simp [x,y,L,R,linked,mix,plant,a]; omega
   have e : l.map (T.coords x y)=six (n+1) := by
     change l.map (fun z => ((L.linked R).d x z,(L.linked R).d y z))=_
     simp [l,x,y,L,R,linked,mix,plant,leaf,stick,tail,a,six]
   have g := sixRows s d (by simp [l,L,R,linked,mix,plant,leaf,stick,tail]) e
   exact ⟨_,T,x,y,s,d,sixTie g,sixSplit g d⟩

end Distance.Examples
namespace Distance.Tree

/-- One uniform round has a parity exception at every odd distance above one. -/
def firstMinimum (D : Nat) : Nat := if D=1 ∨ D%2=0 then D+9 else D+7

theorem firstWitness (D : Nat) (pos : 0<D) :
 ∃ (V : Type) (T : Tree V) (x y : V), T.nodes.length=firstMinimum D ∧ T.d x y=D ∧
   T.Color T 1 x y ∧ ¬T.Color T 2 x y := by
 unfold firstMinimum
 split
 · obtain ⟨V,T,x,y,h,d,e,f⟩ := Piece.separated 0 D pos
   change T.nodes.length=2*4+1+D at h
   exact ⟨V,T,x,y,by omega,d,e.weaken,f⟩
 · obtain ⟨j,rfl⟩ : ∃ j, D=2*j+3 := ⟨D/2-1,by omega⟩
   obtain ⟨V,T,x,y,h,d,e,f⟩ := Examples.oddExample j
   exact ⟨V,T,x,y,by omega,d,e,f⟩

theorem exactFirst (D N : Nat) (hd : 0<D) :
 (∃ (V : Type) (T : Tree V) (x y : V), T.nodes.length≤N ∧ T.d x y=D ∧
   T.Color T 1 x y ∧ ¬T.Orbit x y) ↔ firstMinimum D≤N := by
 constructor
 · rintro ⟨V,T,x,y,n,d,p,q⟩
   have h := firstSpace p q
   have g := (exactUniformOrbit 1 N (by decide)).mp ⟨V,T,x,y,n,p,q⟩
   change 30≤3*N at g
   rw [d] at h
   unfold firstMinimum
   split <;> split at h <;> omega
 · intro h
   obtain ⟨V,T,x,y,t,d,e,f⟩ := firstWitness D hd
   exact ⟨V,T,x,y,by omega,d,e,fun g => f (g.equal _)⟩

#print axioms firstWitness
#print axioms exactFirst
end Distance.Tree
