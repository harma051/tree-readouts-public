import Mix
namespace Distance.Piece

variable {P Q : Piece} {k : Nat}

def Tall (P : Piece) (k : Nat) := (∀ x, P.ht x≤k) ∧ ∃ x, P.ht x=k

theorem Tall.planted (p : P.Tall k) : P.plant.Tall (k+1) := by
 obtain ⟨a,x,h⟩ := p
 refine ⟨?_,some x,by simp [plant,h]⟩
 rintro (_|x)
 · exact Nat.zero_le _
 · exact Nat.succ_le_succ (a _)

theorem Tall.mixed (p : P.Tall k) (q : Q.Tall k) (j) : (P.mix Q j).Tall k := by
 obtain ⟨a,x,h⟩ := p
 exact ⟨fun v => by cases v with
   | inl y => exact a y
   | inr y => exact q.1 y,.inl x,h⟩

def linked (P Q : Piece) := P.plant.mix Q.plant 1

theorem internal (p : P.Sound) (x y : P.plant.V) (ne : x≠y) : P.plant.Next x y := by
 rcases p.planted.step x y ne with h|⟨a,b⟩
 · exact h
 · have := tight P x y a; omega

theorem path (p : P.Sound) (q : Q.Sound) (x y : (P.linked Q).V) (ne : x≠y) :
 (P.linked Q).Next x y := by
 rcases x with x|x <;> rcases y with y|y
 · obtain ⟨z,a,b⟩ := internal p x y (fun e => ne (congrArg Sum.inl e))
   exact ⟨.inl z,a,b⟩
 · rcases p.planted.up x with h|⟨z,a,b⟩
   · exact ⟨.inr none,by simp [linked,mix,h,tight Q none y rfl]; rfl⟩
   · exact ⟨.inl z,a,by simp only [linked,mix]; omega⟩
 · rcases q.planted.up x with h|⟨z,a,b⟩
   · exact ⟨.inl none,by simp [linked,mix,h,tight P none y rfl]; rfl⟩
   · exact ⟨.inr z,a,by simp only [linked,mix]; omega⟩
 · obtain ⟨z,a,b⟩ := internal q x y (fun e => ne (congrArg Sum.inr e))
   exact ⟨.inr z,a,b⟩

def tree (p : P.Sound) (q : Q.Sound) : Tree (P.linked Q).V :=
 let s := p.planted.basicMix q.planted (k:=1) (by decide) (fun _ => tight P) (fun _ => tight Q)
 ⟨_,s.once,s.all,_,s.zero,s.sym,s.tri,path p q,s.split⟩

theorem inside (p : P.Sound) (x z : P.plant.V) :
 P.plant.d x z≤P.plant.ht x+P.plant.ht z := by
 rcases x with _|x <;> rcases z with _|z <;> simp only [plant] <;> try omega
 have := p.bound x z; omega

theorem reach (s : P.Sound) (t : Q.Sound) (p : P.Tall k) (q : Q.Tall k) (x : (P.linked Q).V) :
 ∃ y, (P.linked Q).d x y=(P.linked Q).ht x+(k+2) ∧
 ∀ z, (P.linked Q).d x z≤(P.linked Q).ht x+(k+2) := by
 obtain ⟨a,u,h⟩ := p.planted
 obtain ⟨b,v,g⟩ := q.planted
 rcases x with x|x
 · refine ⟨.inr v,by simp [linked,mix,g,Nat.add_assoc],?_⟩
   rintro (z|z)
   · have := a z
     have := inside s x z
     simp only [linked,mix,Sum.elim_inl]; omega
   · have := b z
     simp only [linked,mix,Sum.elim_inl]; omega
 · refine ⟨.inl u,by simp [linked,mix,h,Nat.add_assoc],?_⟩
   rintro (z|z)
   · have := a z
     simp only [linked,mix,Sum.elim_inr]; omega
   · have := b z
     have := inside t x z
     simp only [linked,mix,Sum.elim_inr]; omega

theorem ecc (p : P.Sound) (q : Q.Sound) (a : P.Tall k) (b : Q.Tall k) (x) :
 (tree p q).ecc x=(P.linked Q).ht x+(k+2) := by
 obtain ⟨y,h,u⟩ := reach p q a b x
 obtain ⟨z,g,v⟩ := (tree p q).far x
 exact Nat.le_antisymm (g ▸ u z) (h ▸ v y)

end Distance.Piece
