import Rectangle
namespace Distance
namespace Tree
/-- False allows two children, true allows three. -/
def slots (wide : Bool) := if wide then 3 else 2
def quota (wide : Bool) : Nat → Nat
 | 0 => 4
 | n+1 => 4*quota wide n + (if wide then 4 else 6)

theorem quotaFormula (wide : Bool) (n : Nat) :
 3*quota wide n+(if wide then 4 else 6)=(if wide then 16 else 18)*4^n := by
 induction n with
 | zero => cases wide <;> rfl
 | succ n ih => rw [quota,Nat.pow_succ,←Nat.mul_assoc,←ih]; omega
end Tree
namespace Piece
open Tree
variable {P Q : Piece} {n k : Nat} {wide : Bool}

def arm (wide : Bool) (P : Piece) := if wide then P else P.plant
def side (wide : Bool) (P Q : Piece) := P.plant.mix (arm wide Q) 2

theorem sideSound (wide : Bool) (h : P.Sound) (q : Q.Sound) : (side wide P Q).Sound := by
 cases wide
 · exact h.planted.forest q.planted
 · exact h.planted.forest q

theorem sideTall (wide : Bool) (p : P.Tall k) (q : Q.Tall k) :
 (side wide P Q).Tall (k+1) := by
 cases wide
 · exact p.planted.mixed q.planted 2
 · obtain ⟨a,x,h⟩ := p.planted
   refine ⟨?_,.inl x,h⟩
   rintro (z|z)
   · exact a z
   · exact Nat.le_succ_of_le (q.1 z)

theorem sideCap (p : P.Capacity 2 (slots wide)) (q : Q.Capacity 2 (slots wide)) :
 (side wide P Q).Capacity (slots wide) (slots wide) := by
 cases wide
 · exact (p.planted (by decide)).mix (q.planted (by decide))
 · exact (p.planted (by decide)).mix q

theorem armFits (wide : Bool) (a : P.Fits Q n) : (arm wide P).Fits (arm wide Q) n := by
 cases wide
 · exact a.plant
 · exact a

theorem armDiff (wide : Bool) (a : ¬(P.tops n).Perm (Q.tops n)) :
 ¬((arm wide P).tops (n+1)).Perm ((arm wide Q).tops (n+1)) := by
 cases wide
 · exact distinctPlant a
 · exact distinctNext a

def straight (wide : Bool) (P Q : Piece) (k) :=
 P.plant.rectangle Q.plant (arm wide P) (arm wide Q) k
def switched (wide : Bool) (P Q : Piece) (k) :=
 P.plant.rectangle Q.plant (arm wide Q) (arm wide P) k

structure Narrow (wide : Bool) (n : Nat) (P Q : Piece) : Prop where
 left : P.Sound
 right : Q.Sound
 high : P.Tall (2*n+1)
 deep : Q.Tall (2*n+1)
 capL : P.Capacity 2 (slots wide)
 capR : Q.Capacity 2 (slots wide)
 sizeL : P.nodes.length=quota wide n
 sizeR : Q.nodes.length=quota wide n
 agree : P.Fits Q n
 diff : ¬(P.tops (2*n+1)).Perm (Q.tops (2*n+1))

theorem startDiff : ¬(startL.tops 1).Perm (startR.tops 1) := by
 rw [startL,startR,mixTops _ _ (by decide : 1≤2),mixTops _ _ (by decide : 1≤2),
   plantTops,plantTops,mixTops _ _ (by decide : 1≤2)]
 intro p
 have h := p.mem_iff.mp List.mem_cons_self
 simp only [List.mem_append,List.mem_singleton,or_self] at h
 have z := (bagEq.mp h).length_eq
 change 2=1 at z; contradiction

theorem smallStart (wide : Bool) : Narrow wide 0 startL startR := by
 have a : leaf.Capacity 1 (slots wide) := ⟨rfl,fun _ => by simp [leaf]⟩
 have b := a.planted (by cases wide <;> decide)
 exact ⟨start.left,start.right,start.high,start.deep,
   ((a.mix a).planted (by cases wide <;> decide)).mix a,b.mix b,rfl,rfl,start.agree,startDiff⟩

theorem Narrow.sizes (a : Narrow wide n P Q) (k) :
 (straight wide P Q k).nodes.length=quota wide (n+1) ∧
 (switched wide P Q k).nodes.length=quota wide (n+1) := by
 simp only [straight,switched,rectangle,box,mix,plant,List.length_append,
   List.length_map,List.length_cons,a.sizeL,a.sizeR,quota]
 have h : (arm wide P).nodes.length=quota wide n + (if wide then 0 else 1) := by
   cases wide <;> simp [arm,plant,a.sizeL]
 have g : (arm wide Q).nodes.length=quota wide n + (if wide then 0 else 1) := by
   cases wide <;> simp [arm,plant,a.sizeR]
 rw [h,g]; split <;> omega

theorem Narrow.next (a : Narrow wide n P Q) :
 Narrow wide (n+1) (straight wide P Q 2) (switched wide P Q 2) := by
 have p := (sideSound wide a.left a.left).planted
 have q := (sideSound wide a.right a.right).planted
 have r := (sideSound wide a.left a.right).planted
 have s := (sideSound wide a.right a.left).planted
 have t : 2*(n+1)+1=2*n+1+1+1 := by omega
 refine ⟨p.forest q,r.forest s,?_,?_,?_,?_,(a.sizes 2).1,(a.sizes 2).2,
   a.agree.plant.rectangle (armFits wide a.agree) 2,?_⟩
 · rw [t]
   exact (sideTall wide a.high a.high).planted.mixed (sideTall wide a.deep a.deep).planted 2
 · rw [t]
   exact (sideTall wide a.high a.deep).planted.mixed (sideTall wide a.deep a.high).planted 2
 · exact ((sideCap a.capL a.capL).planted (Nat.le_refl _)).mix
     ((sideCap a.capR a.capR).planted (Nat.le_refl _))
 · exact ((sideCap a.capL a.capR).planted (Nat.le_refl _)).mix
     ((sideCap a.capR a.capL).planted (Nat.le_refl _))
 · rw [t]
   exact rectangleDistinct (distinctPlant a.diff) (armDiff wide a.diff) (by decide : 1≤2)

theorem narrowExists (wide : Bool) (n : Nat) : ∃ P Q, Narrow wide n P Q := by
 induction n with
 | zero => exact ⟨_,_,smallStart wide⟩
 | succ n ih =>
   obtain ⟨_,_,a⟩ := ih
   exact ⟨_,_,a.next⟩

#print axioms narrowExists
end Piece
end Distance
