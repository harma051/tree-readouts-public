import FourReturns
namespace Distance.GF
open Series Tree
noncomputable section

open Classical Piece
variable {A : Type} {n : Nat}

def pile (l : List State) : State := l.foldr join empty

theorem je (a : State) : join a empty=a := by
 cases a; unfold join empty;congr 1 <;> funext i <;> simp [nil,plus]

theorem ej (a : State) : join empty a=a := by
 cases a; unfold join empty;congr 1 <;> funext i <;> simp [nil,plus]

theorem jc (a b : State) : join a b=join b a := by
 unfold join;congr 1 <;> funext i <;> exact Int.add_comm _ _

theorem ja (a b c : State) : join (join a b) c=join a (join b c) := by
 unfold join;congr 1 <;> funext i <;> exact Int.add_assoc _ _ _

theorem permPile {l r : List State} (p : l.Perm r) : pile l=pile r := by
 induction p with
 | nil => rfl
 | cons a _ h => exact congrArg (join a) h
 | swap a b l => exact (ja b a (pile l)).symm.trans (by rw [jc b a,ja];rfl)
 | trans _ _ h g => exact h.trans g

def readBag (f : A → State) (b : A → Nat) :=
 if e : ∃ l, bag l=b then pile (e.choose.map f) else empty

theorem readList (f : A → State) (l : List A) : readBag f (bag l)=pile (l.map f) := by
 have e : ∃ s, bag s=bag l := ⟨l,rfl⟩
 rw [readBag,dif_pos e]
 exact permPile ((bagEq.mp e.choose_spec).map _)

def eval : (n : Nat) → Shape n → State
 | 0,_ => empty
 | n+1,b => roof (readBag (eval n) b)

def forest (n : Nat) (l : List (Shape n)) := pile (l.map (eval n))

theorem evalBag (l : List (Shape n)) : eval (n+1) (bag l)=roof (forest n l) := by
 rw [eval,readList];rfl

theorem forestPerm {l r : List (Shape n)} (p : l.Perm r) : forest n l=forest n r :=
 permPile (p.map _)

theorem forestCons (x : Shape n) (l) : forest n (x::l)=join (eval n x) (forest n l) := rfl
theorem single (x : Shape n) : forest n [x]=eval n x := je _
theorem duo (x y : Shape n) : forest n [x,y]=join (eval n x) (eval n y) := by
 rw [forestCons,single]

theorem forestAdd (l r : List (Shape n)) :
 forest n (l++r)=join (forest n l) (forest n r) := by
 induction l with
 | nil => exact (ej _).symm
 | cons x l h => rw [List.cons_append,forestCons,forestCons,h,ja]

theorem leafR (n : Nat) : (eval (n+1) (leafShape (n+1))).r=one := by
 rw [leafShape,evalBag]
 change inv (den nil)=one
 have g : den nil=one := by rw [den,nm];funext i;simp [sub,nil]
 rw [g]
 have h := mulInv one (by rfl)
 rwa [mo] at h

theorem stars (m : Nat) :
 let d := m+2
 let A := forest d [starShape d 0,starShape d 2]
 let B := forest d [starShape d 1,starShape d 1]
 Hit (A.r ⊟ B.r) 4 2 := by
 let a := den nil
 let b := den (one ⊞ one)
 let c := den one
 have h : Hit (a ⊞ b ⊟ (c ⊞ c)) 4 0 := by
   rw [show a ⊞ b ⊟ (c ⊞ c)=nil by unfold a b c den;gf_ring]
   exact zeroH _
 have j : Hit (a ⊠ b ⊟ c ⊠ c) 4 (0-1) := by
   rw [show a ⊠ b ⊟ c ⊠ c=nil ⊟ z ⊠ (z ⊠ one) by unfold a b c den;gf_ring]
   exact subH (zeroH _) (shiftH (shiftH (show Hit one 0 1 from ⟨by intro i v;omega,rfl⟩)))
 have x (k) : eval (m+2) (starShape (m+2) k)=
     roof (forest (m+1) (List.replicate k (leafShape (m+1)))) := evalBag _
 dsimp only
 rw [duo,duo,x,x,x]
 change Hit ((inv (den nil) ⊞ inv (den (forest (m+1) [leafShape (m+1),leafShape (m+1)]).r)) ⊟
   (inv (den (forest (m+1) [leafShape (m+1)]).r) ⊞ inv (den (forest (m+1) [leafShape (m+1)]).r))) _ _
 rw [duo,single]
 simp only [join,leafR]
 exact sumH (denU _) (denU _) (denU _) (denU _) h j
end
end Distance.GF
