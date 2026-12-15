import AnySize
namespace Deletion.Relay
open Tree Signal Hierarchy AnySize
variable {q m : Nat} {x y a b : Tree} {i j : Int}

def block (x y a : Tree) : List Bool → Tree
 | [] => a
 | c::s => node (block x y a s) (pick x y c)

theorem blockSize (e : vertices x=vertices y) (a s) :
 vertices (block x y a s) = vertices a + s.length*(vertices x+1) := by
 induction s with
 | nil => simp [block]
 | cons c s ih =>
   have k : vertices (pick x y c)=vertices x := by cases c; exact e.symm; rfl
   rw [block,vertices,k,ih,List.length_cons,Nat.succ_mul s.length]
   omega

theorem blockZero (g : Good q x y i) (p : atZero a=mul j lineV) (s) :
 atZero (block x y a s) = mul (j*(16*i)^s.length) lineV := by
 induction s with
 | nil => simpa [block] using p
 | cons c s ih =>
   have h : atZero (pick x y c)=mul i unitV := by cases c; exact g.right; exact g.left
   rw [block,zeroNode,ih,h,mulBil,show bil lineV unitV=mul 16 lineV by rfl,mulMul,
      List.length_cons,Int.pow_succ]
   simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem align (w : Matched q x y) (l : m≤q) (v : Matched m a b)
 {s t : List Bool} (e : s.length=t.length) :
 Matched m (block x y a s) (block x y b t) := by
 induction s generalizing t with
 | nil => cases t with
   | nil => exact v
   | cons => simp at e
 | cons c s ih =>
   cases t with
   | nil => simp at e
   | cons d t => exact (ih (by simpa using e : s.length=t.length)).both ((w.weaken l).pickBoth c d)

-- The tail can carry arbitrary earlier messages.
theorem send (g : Good q x y i) (p : atZero a=mul j lineV)
 {s t : List Bool} (len : s.length=t.length) :
 Agree q (block x y a s) (block x y a t) ∧
 i * readout (gap q (block x y a s) (block x y a t)) =
 j * i^s.length * ((digits s : Int)-digits t) * test (gap q x y) := by
 induction s generalizing t with
 | nil =>
   cases t with
   | nil => exact ⟨by intro f h _; simp [diff],by simp [readout,gap,coeffDiff,minus,digits]⟩
   | cons => simp at len
 | cons c s ih =>
   cases t with
   | nil => simp at len
   | cons d t =>
     have e : s.length=t.length := by simpa using len
     obtain ⟨u,v⟩ := ih e
     obtain ⟨r,w⟩ := nextAgree g c d
     have h : atZero (pick x y c)=mul i unitV := by cases c; exact g.right; exact g.left
     rw [block,block]
     refine ⟨chain (lhs u _) (rhs r _),?_⟩
     rw [twoChanges u r,readSum,h,blockZero g p,readLeft,readRight,Int.mul_add,v,w,digits,digits,
       List.length_cons,e,Int.pow_succ,mulPower]
     simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,show ((16:Nat):Int)=16 by rfl,
       Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
     omega

theorem quiet (p : Agree q x y) (h : m<q) :
 Agree m x y ∧ gap m x y=(0,0,0) := by
 have z : layer (diff (deck x) (deck y)) m = fun _ => 0 := by
   funext f
   exact (p (low m f) (fun _ => 0) (fun _ e => if_neg (by omega))).trans
     (Finite.minus (finite x) (finite y)).zero
 exact ⟨fun f g e => p f g (fun r t => e r (by omega)),by rw [gap,coeff,z];rfl⟩

theorem relay (g : Good q x y i) (h : m<q) (p : Agree m a b)
 {s t : List Bool} (e : s.length=t.length) :
 Agree m (block x y a s) (block x y b t) ∧
 readout (gap m (block x y a s) (block x y b t)) = i^s.length*readout (gap m a b) := by
 induction s generalizing t with
 | nil =>
   cases t with
   | nil => simp [block,p]
   | cons => simp at e
 | cons c s ih =>
   cases t with
   | nil => simp at e
   | cons d t =>
     obtain ⟨u,v⟩ := ih (by simpa using e : s.length=t.length)
     obtain ⟨r,w⟩ := quiet (nextAgree g c d).1 h
     have z : atZero (pick x y c)=mul i unitV := by cases c; exact g.right; exact g.left
     rw [block,block]
     refine ⟨chain (lhs u _) (rhs r _),?_⟩
     rw [twoChanges u r,readSum,z,readLeft,w,v,List.length_cons,Int.pow_succ]
     have zero (t) : readout (bil (0,0,0) t)=0 := by simp [readout,bil]
     rw [zero,Int.add_zero]
     ac_rfl

#print axioms send
#print axioms relay
end Deletion.Relay
