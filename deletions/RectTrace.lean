import RectColumns
namespace Distance.Series
open Tree
variable {f g h k : Seq}

theorem mixedInterior {i j : Nat} {c d b : Int}
 (a : First (fun n => f n-g n) i d)
 (u : First h (j+2) c)
 (v : First (fun n => h n+k n) (i+2+(j+2)) b) :
 First (fun n => later (later (conv f h)) n+later (later (conv g k)) n)
   (i+2+(j+2)) (d*c) := by
 have e := lead _ _ a u
 have eq (n) (z : n<i+2+(j+2)) :
     conv f h n+conv g k n=conv (fun a => f a-g a) h n := by
   rw [combine,zeroL _ _ v.1 z,Int.add_zero]
 constructor
 · rintro (_|(_|n)) w
   · rfl
   · rfl
   · simp only [later]
     rw [eq n (by omega)]
     exact e.1 _ (by omega)
 · change conv f h (i+2+j)+conv g k (i+2+j)=_
   rw [eq _ (by omega),show i+2+j=i+(j+2) by omega]; exact e.2

end Distance.Series
namespace Distance.Piece
open Tree Series
variable {P Q R S : Piece} {i j : Nat} {a b : Int}

theorem mixedParts (p : P.Sound) (q : Q.Sound) (s : R.Sound) (t : S.Sound)
 (l : (P.mix R 2).Sound) (r : (Q.mix S 2).Sound)
 (m : (P.mix S 2).Sound) (n : (Q.mix R 2).Sound) (k : Nat) :
 let A := (onLeft l r).row
 let B := (onRight l r).row
 let C := (onLeft m n).row
 let D := (onRight m n).row
 (tree l r).trace k-(tree m n).trace k =
 (A k-C k+(B k-D k))+
 (P.via (fun i => A i-C i) k+Q.via (fun i => B i-D i) k)+
 (R.via (fun i => A i-D i) k+S.via (fun i => B i-C i) k) := by
 have u := (onLeft l r).fst.contribution (onLeft m n).fst p k
 have v := (onRight l r).fst.contribution (onRight m n).fst q k
 have w := (onLeft l r).snd.contribution (onRight m n).snd s k
 have z := (onRight l r).snd.contribution (onLeft m n).snd t k
 rw [sections l r,sections m n]
 simp only [via,Block.row,Block.fst,Block.snd,onLeft,onRight] at u v w z ⊢
 omega

/-- An exchange in two independent pairs of forests produces an exact
    trace defect. The two response lengths add and the coefficients multiply. -/
theorem mixedTrace (e : P.Lead Q i a) (g : R.Lead S j b)
 (p : P.Sound) (q : Q.Sound) (s : R.Sound) (t : S.Sound)
 (l : (P.mix R 2).Sound) (r : (Q.mix S 2).Sound)
 (m : (P.mix S 2).Sound) (n : (Q.mix R 2).Sound) :
 First (fun k => (tree l r).trace k-(tree m n).trace k)
   (i+2+(j+2)) ((↑(i+2+(j+2) : Nat) : Int)*a*b) := by
 let A := (onLeft l r).row
 let B := (onRight l r).row
 let C := (onLeft m n).row
 let D := (onRight m n).row
 obtain ⟨u,v,w⟩ := readColumns (rectColumns e g l r m n)
 have z : First (fun k => A k-C k+(B k-D k)) (i+2+(j+2)) (a*b+a*b) := w
 have y : First (fun k => A k-D k+(B k-C k)) (j+2+(i+2)) (a*b+a*b) := by
   rw [Nat.add_comm (j+2),show (fun k => A k-D k+(B k-C k))=(fun k => A k-C k+(B k-D k))
       by funext k; omega]
   exact z
 have h : First (fun k => P.via (fun t => A t-C t) k+Q.via (fun t => B t-D t) k)
     (i+2+(j+2)) ((((i:Int)+1)*a)*b) := mixedInterior (e.weighted p q) u z
 have f : First (fun k => R.via (fun t => A t-D t) k+S.via (fun t => B t-C t) k)
     (j+2+(i+2)) ((((j:Int)+1)*b)*a) := mixedInterior (g.weighted s t) v y
 rw [Nat.add_comm (j+2)] at f
 constructor
 · intro k o
   have z1 := z.1 k o
   have h1 := h.1 k o
   have f1 := f.1 k o
   dsimp only [A,B,C,D] at z1 h1 f1 ⊢
   rw [mixedParts p q s t l r m n,z1,h1,f1]
   rfl
 · have z1 := z.2
   have h1 := h.2
   have f1 := f.2
   dsimp only [A,B,C,D] at z1 h1 f1 ⊢
   rw [mixedParts p q s t l r m n,z1,h1,f1]
   have h : (↑(i+2+(j+2) : Nat) : Int)=((i:Int)+1)+((j:Int)+1)+1+1 := by omega
   rw [h]
   simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
   omega

#print axioms mixedTrace
end Distance.Piece
