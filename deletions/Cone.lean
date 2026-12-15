import AtThree
namespace Deletion.Three

def scale (n : Int) (x : Triple) : Triple := (n*x.1,n*x.2.1,n*x.2.2)
def square (d e : Int) : Triple := (d*d,d*e,e*e)
def frame (d e a b c : Int) : Triple :=
 (a*d*d,a*d*e+b*d,a*e*e+2*b*e-c)
def arm (t r a b c : Int) : Triple :=
 (a*t*t-2*b*t-c,a*t*r-b*r,a*r*r)
def cross (v w x y : Triple) :=
 minus (bil (bil x y) (bil v w)) (bil (bil x w) (bil v y))

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
macro "poly3" : tactic => `(tactic|
 (simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.zero_mul,Int.mul_zero,
   Int.one_mul,Int.mul_one,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Prod.mk.injEq]
  try simp only [←Int.mul_assoc]
  repeat' first | rfl | constructor | omega))

theorem scalars (v w x y i j) :
 scale (i*j) (cross v w x y) = cross v w (scale i x) (scale j y) := by
 have h (l k a b) : bil (scale l a) (scale k b) = scale (l*k) (bil a b) := by
   rcases a with ⟨_,_,_⟩; rcases b with ⟨_,_,_⟩
   simp only [scale,bil,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
     Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
 have r (l a b) : bil (scale l a) b = scale l (bil a b) := by
   simpa [scale] using h l 1 a b
 have l (k a b) : bil a (scale k b) = scale k (bil a b) := by
   simpa [scale] using h 1 k a b
 unfold cross
 rw [h,r,r,l,h]
 simp only [scale,minus,Int.mul_sub]

theorem joined (d e f g a b c h i j : Int) :
 let t := 3*d*f-e*f-d*g
 let r := d*f
 bil (frame d e a b c) (frame f g h i j) =
 arm t r (a*h) (b*f*h+i*d*a) (c*f*f*h+j*d*d*a-2*b*i*r) := by
 dsimp only [bil,frame,arm]
 poly3

theorem side (d e f g a b c : Int) :
 bil (frame d e a b c) (square f g) =
 arm (3*d*f-e*f-d*g) (d*f) a (b*f) (c*f*f) := by
 dsimp only [bil,frame,arm,square]
 poly3

def raw (t r p m n : Int) : Triple :=
 (0 - 6*t*(3*t-2*r)*p - 6*(3*t-r)*m - 9*n,
  0 - 2*t*(3*t-r)*p - (6*t-r)*m - 3*n,
  0 - 2*t*t*p - 2*t*m - n)

theorem cancellation (t r a b c h i j : Int) :
 minus (bil (arm t r (a*h) (b*h+i*a) (c*h+j*a-2*b*i)) (square t r))
       (bil (arm t r a b c) (arm t r h i j)) =
 raw t r (b*i) (b*j+c*i) (c*j) := by
 dsimp only [bil,arm,square,minus,raw]
 poly3

def alpha (t r p m n : Int) :=
 6*t*(3*t-2*r)*p + 6*(3*t-r)*m + 9*n
def beta (t r p m n : Int) :=
 (2*r*t*(3*t-2*r)*p + r*(9*t-2*r)*m + 6*r*n)*t
def gamma (t r m n : Int) :=
 (4*r*r*t*m+4*r*r*n)*t*t

theorem reframe (t r p m n : Int) :
 let s := 3*t-2*r
 scale (s*s*t*t) (raw t r p m n) =
 frame (s*t) (t*t) (0-alpha t r p m n) (beta t r p m n) (gamma t r m n) := by
 dsimp only [scale,frame,alpha,beta,gamma,raw]
 poly3


theorem transform (d e f g a b c h i j : Int) :
 let t := 3*d*f-e*f-d*g
 let r := d*f
 let s := 3*t-2*r
 let p := (b*f)*(i*d)
 let m := b*f*(j*d*d)+c*f*f*(i*d)
 let n := c*f*f*(j*d*d)
 scale (s*s*t*t) (cross (square d e) (square f g) (frame d e a b c) (frame f g h i j)) =
 frame (s*t) (t*t) (0-alpha t r p m n) (beta t r p m n) (gamma t r m n) := by
 dsimp only
 have w : bil (square d e) (square f g)=square (3*d*f-e*f-d*g) (d*f) :=
   (quad d e f g).symm
 have z : bil (square d e) (frame f g h i j)=
     arm (3*d*f-e*f-d*g) (d*f) h (i*d) (j*d*d) := by
   rw [bilComm,side,Int.mul_comm f d,show 3*f*d-g*d-f*e=3*d*f-e*f-d*g by poly3]
 unfold cross
 rw [w,joined,side,z,show 2*b*i*(d*f)=2*(b*f)*(i*d) by ac_rfl,cancellation,reframe]

end Deletion.Three
