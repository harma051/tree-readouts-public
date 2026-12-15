import DelayStage
namespace Distance.Piece
open Tree

/-- D is the number of children available at an endpoint of the
    central edge, so the maximum degree is D+1. -/
def stageOrder (D : Nat) : Nat → Nat
 | 0 => 4
 | n+1 => 4*stageOrder D n+2+2*(4-D)

def stageLength (D : Nat) : Nat → Nat
 | 0 => 4
 | n+1 => 2*stageLength D n+4+2*(4-D)

theorem ordersFive (r : Nat) : stageOrder 4 r=price r := by
 induction r with
 | zero => rfl
 | succ r ih => rw [stageOrder,price,ih]

theorem ordersCapped (wide : Bool) (r : Nat) : stageOrder (slots wide) r=quota wide r := by
 induction r with
 | zero => rfl
 | succ r ih => rw [stageOrder,quota,ih]; cases wide <;> simp [slots] <;> omega

theorem lengthFormula (D r : Nat) :
 stageLength D r+4+2*(4-D)=(8+2*(4-D))*2^r := by
 induction r with
 | zero => simp [stageLength]
 | succ r ih =>
   rw [stageLength,Nat.pow_succ,←Nat.mul_assoc,←ih]
   omega

theorem allocate {D : Nat} (lo : 2≤D) (hi : D≤4) (u : Nat) :
 ∃ x y, ports x+ports y≤D ∧ x+y=4-D+u := by
 rcases (show D=2 ∨ D=3 ∨ D=4 by omega) with rfl|rfl|rfl
 · exact ⟨u+1,1,by simp [ports],by omega⟩
 · exact ⟨u+1,0,by simp [ports],by omega⟩
 · exact ⟨u,0,by unfold ports;split <;> decide,by omega⟩

theorem buildStage {D : Nat} (lo : 2≤D) (hi : D≤4) (n : Nat) :
 ∃ P Q, Stage D n (stageOrder D n) (stageLength D n) P Q := by
 induction n with
 | zero => exact ⟨_,_,baseStage lo⟩
 | succ n ih =>
   obtain ⟨_,_,p⟩ := ih
   obtain ⟨x,y,t,u⟩ := allocate lo hi 0
   have b := p.more lo t
   rw [cost,lengthAt,u,Nat.add_zero] at b
   exact ⟨_,_,b⟩

/-- Extra stem lengths a and b in the last two stages add 8a+2b
    vertices per tree but delay the first spectral moment by 4a+2b. -/
theorem twoDelays {D : Nat} (lo : 2≤D) (hi : D≤4) (n a b : Nat) :
 DelayedAt D (n+2) (stageOrder D (n+2)+8*a+2*b) (stageLength D (n+2)+4*a+2*b) := by
 obtain ⟨_,_,e⟩ := buildStage lo hi n
 obtain ⟨x,y,s,f⟩ := allocate lo hi a
 obtain ⟨u,v,t,g⟩ := allocate lo hi b
 have p := (e.more lo s).close lo t
 have z : cost (cost (stageOrder D n) x y) u v=stageOrder D (n+2)+8*a+2*b := by
   rw [cost,cost,f,g,stageOrder,stageOrder];omega
 have w : lengthAt (lengthAt (stageLength D n) x y) u v=stageLength D (n+2)+4*a+2*b := by
   rw [lengthAt,lengthAt,f,g,stageLength,stageLength];omega
 rwa [z,w] at p

/-- At ONE order and degree bound, realize k+1 distinct first trace
    discrepancies. In each pair both trees still tie for r rounds. -/
theorem manyLengths (D r k : Nat) (lo : 2≤D) (hi : D≤4) (hr : 2≤r) :
 ∀ i≤k, DelayedAt D r (stageOrder D r+8*k) (stageLength D r+4*k+4*i) := by
 intro i f
 obtain ⟨n,rfl⟩ : ∃ n, r=n+2 := ⟨r-2,by omega⟩
 have v := twoDelays lo hi n (k-i) (4*i)
 rw [show stageOrder D (n+2)+8*(k-i)+2*(4*i)=stageOrder D (n+2)+8*k by omega,
     show stageLength D (n+2)+4*(k-i)+2*(4*i)=stageLength D (n+2)+4*k+4*i by omega] at v
 exact v

theorem baselineLength (D r : Nat) (lo : 2≤D) (hi : D≤4) (hr : 1≤r) :
 DelayedAt D r (stageOrder D r) (stageLength D r) := by
 obtain ⟨n,rfl⟩ : ∃ n, r=n+1 := ⟨r-1,by omega⟩
 obtain ⟨_,_,p⟩ := buildStage lo hi n
 obtain ⟨x,y,t,u⟩ := allocate lo hi 0
 have b := p.close lo t
 rw [cost,lengthAt,u,Nat.add_zero] at b
 exact b

#print axioms ordersFive
#print axioms ordersCapped
#print axioms lengthFormula
#print axioms twoDelays
#print axioms manyLengths
#print axioms baselineLength
end Distance.Piece
