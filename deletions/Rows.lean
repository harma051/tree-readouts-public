import ShortWalks
namespace Deletion.Play
open Tree

variable {a b c d : Tree}

def pack (a b c d : Tree) (i j : Int) (u : Val a) (v : Val b) (w : Val c) (z : Val d) :
 Val (fork a b c d) := (0,(i,u,v),(j,w,z))

def rows (a b c d) (i j : Int) :=
 pack a b c d i j (flat 0 a) (flat 0 b) (flat 0 c) (flat 0 d)

theorem tickZero (t) : tick t (flat 0 t) 0 = flat 0 t := by
 have h (t) : root t (flat 0 t)=0 := by cases t <;> rfl
 induction t with
 | nil => rfl
 | node a b l r => simp only [tick,flat,h,l,r,Int.add_zero]

theorem zipZero (t) : zipVal pickTwo t (flat 0 t) (flat 0 t)=flat 0 t := by
 induction t <;> simp_all [zipVal,flat,pickTwo]

theorem rootZero (t) : root t (flat 0 t)=0 := by cases t <;> rfl

theorem oneIn (t i) (h : i=0 ∨ i=1) :
 zipVal pickTwo t (flat 0 t) (tick t (flat 0 t) i)=flat 0 t := by
 cases t with
 | nil => rfl
 | node a b =>
   rcases h with rfl|rfl <;> simp only [tick,flat,rootZero,tickZero,zipVal,zipZero] <;> rfl

theorem adjacent (t i) (h : i=0 ∨ i=1) :
 zipVal pickTwo t (flat 0 t) (tick t (tick t (flat 0 t) i) 0)=flat 0 t := by
 cases t with
 | nil => rfl
 | node a b =>
   simp only [tick,flat,rootZero,Int.add_zero,tickZero,zipVal,oneIn _ i h]
   rfl

/-- On the round when the computation reaches a subtree's top two rows
    there is either one mark just below the root or none. -/
structure Ready (x) (v : Val x) (n : Int) : Prop where
 top : root x v=0
 count : root x (tick x v 0)=n
 clears : grow x v=flat 0 x
 mass : tally x v=n

theorem emptyDot (t) : dot t (flat 0 t) (flat 1 t)=0 := by rw [dotComm,zeroDot]

theorem rowsReady (a b c d i j) (h : i=0 ∨ i=1) (k : j=0 ∨ j=1)
 (m : i+j=0 ∨ i+j=1) : Ready (fork a b c d) (rows a b c d i j) (i+j) := by
 constructor
 · rfl
 · simp only [rows,pack,tick,nodeRoot,Int.zero_add]
 · simp only [rows,pack,grow,act,tick,zipVal,nodeRoot,rootZero,flat,Int.add_zero,
     Int.zero_add,adjacent _ i h,adjacent _ j k,plainRoot]
   have l (t) : root t (flat 0 t)=0 := rootZero _
   rcases h with rfl|rfl <;> rcases k with rfl|rfl <;>
     simp only [l,pickTwo] <;> simp_all
 · simp only [rows,pack,tally,flat,dot,emptyDot,Int.mul_one,Int.zero_add,Int.add_zero]

theorem growPack {u : Val a} {v : Val b} {w : Val c} {z : Val d}
 (r : root a u=0) (s : root b v=0) (t : root c w=0) (l : root d z=0) :
 grow (fork a b c d) (pack a b c d 0 0 u v w z) =
 pack a b c d (pickTwo 0 (root a (tick a u 0)+root b (tick b v 0)))
   (pickTwo 0 (root c (tick c w 0)+root d (tick d z 0)))
   (grow a u) (grow b v) (grow c w) (grow d z) := by
 simp only [pack,grow,act,tick,zipVal,nodeRoot,r,s,t,l,Int.add_zero,Int.zero_add]
 rfl

theorem growRows {u : Val a} {v : Val b} {w : Val c} {z : Val d} {i j k l}
 (e : Ready a u i) (f : Ready b v j) (g : Ready c w k) (h : Ready d z l) :
 grow (fork a b c d) (pack a b c d 0 0 u v w z) =
 rows a b c d (pickTwo 0 (i+j)) (pickTwo 0 (k+l)) := by
 rw [growPack e.top f.top g.top h.top,e.count,f.count,g.count,h.count,
   e.clears,f.clears,g.clears,h.clears]; rfl
end Deletion.Play
