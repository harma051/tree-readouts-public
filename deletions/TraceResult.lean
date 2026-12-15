import TraceParts
namespace Distance
namespace Series
open Tree
variable {f g h k : Seq}

theorem combine (f g h k : Seq) (n) :
 conv f h n+conv g k n=conv (fun a => f a-g a) h n+conv (fun a => h a+k a) g n := by
 rw [diff]
 have u := lin h k g 1 n
 simp only [Int.one_mul] at u
 rw [u,comm h g,comm k g]; omega

theorem interior {i : Nat} {c d b : Int}
 (a : First (fun n => f n-g n) i d)
 (u : First h (i+2) c)
 (v : First (fun n => h n+k n) (i+2+(i+2)) b) :
 First (fun n => later (later (conv f h)) n+later (later (conv g k)) n)
   (i+2+(i+2)) (d*c) := by
 have e := lead _ _ a u
 have eq (n) (z : n<i+2+(i+2)) :
     conv f h n+conv g k n=conv (fun a => f a-g a) h n := by
   rw [combine,zeroL _ _ v.1 z,Int.add_zero]
 constructor
 · rintro (_|(_|n)) w
   · rfl
   · rfl
   · simp only [later]
     rw [eq n (by omega)]
     exact e.1 _ (by omega)
 · change conv f h (i+2+i)+conv g k (i+2+i)=_
   rw [eq _ (by omega),show i+2+i=i+(i+2) by omega]; exact e.2
end Series

namespace Piece
open Series Tree
variable {P Q : Piece}

/-- If the forest response first differs at length i, closing the two
    arrangements gives a trace discrepancy at exactly twice i+2. -/
theorem Lead.traceGap {i c} (e : P.Lead Q i c) (p : P.Sound) (q : Q.Sound)
 (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (m : (P.mix Q 2).Sound) :
 First (fun k => (tree l r).trace k-(tree m m).trace k)
   (i+2+(i+2)) ((↑(i+2+(i+2) : Nat) : Int)*c*c) := by
 have h : First (leftGap l r m) (i+2) c := e.compare l r m
 have u := e.central l r m
 have v : First (fun n => P.via (leftGap l r m) n+Q.via (rightGap l r m) n)
     (i+2+(i+2)) ((((i:Int)+1)*c)*c) := interior (e.weighted p q) h u
 constructor
 · intro n z
   dsimp only
   have g := u.1 n z
   have b := v.1 n z
   dsimp only at g b
   rw [parts p q,g,b]
   rfl
 · dsimp only
   have g := u.2
   have b := v.2
   dsimp only at g b
   rw [parts p q,g,b]
   have a : (↑(i+2+(i+2) : Nat) : Int)=((i:Int)+1)+((i:Int)+1)+1+1 := by omega
   rw [a]
   simp only [Int.add_mul,Int.one_mul]
   omega

#print axioms Lead.traceGap
end Piece
end Distance
