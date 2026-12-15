import Cone
namespace Deletion.Three
open Tree Hierarchy

def smallX := node (path 3) (node (node leaf (path 2)) nil)
def smallY := node leaf (node leaf (path 5))

theorem twins : full smallX = full smallY := by
 simp only [smallX,smallY,leaf,path,full,keep,blank,Card.mk.injEq]
 repeat' first | rfl | constructor | funext z
 all_goals
   simp only [Int.sub_mul,Int.mul_sub,Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.mul_assoc]
   omega

theorem initialGap : gap 1 smallX smallY = (0,30336,18756) := by
 have e : layer (diff (deck smallX) (deck smallY)) 1 = diff (cut1 smallX) (cut1 smallY) := by
   funext f
   change layer (deck smallX) 1 f - layer (deck smallY) 1 f = cut1 smallX f - cut1 smallY f
   rw [byOne,byOne,twins]; omega
 unfold gap coeff
 rw [e]; decide +kernel

structure Ready (q : Nat) (x y : Tree) : Prop where
 lower : Agree q x y
 data : ∃ d e a b c k : Int, 0<e ∧ e<d ∧ 0<b ∧ 0<c ∧ 0<k ∧
   atZero x = square d e ∧ atZero y = square d e ∧
   scale k (gap q x y) = frame d e a b c

theorem ready : Ready 1 smallX smallY := by
 constructor
 · intro f g h
   have aux (t) : deck t f - deck t g = f (full t) - g (full t) := by
     rw [←(finite t).sub,←emptySet t (fun x => f x - g x)]
     apply congrArg (deck t)
     funext x
     simp only [low]
     split
     · rfl
     · rw [h _ (by omega),Int.sub_self]
   have p := aux smallX
   rw [twins] at p
   have := aux smallY
   unfold diff; omega
 · refine ⟨6600,2961,0,200217600,368677267200,43560000,by decide,by decide,by decide,
     by decide,by decide,?_,?_,?_⟩
   · rw [zeroFull]; decide +kernel
   · rw [zeroFull]; decide +kernel
   · rw [initialGap]; decide +kernel

theorem signs {t r p m n : Int} (hr : 0<r) (ht : r<t)
 (hp : 0<p) (hm : 0<m) (hn : 0<n) :
 0<alpha t r p m n ∧ 0<beta t r p m n ∧ 0<gamma t r m n := by
 unfold alpha beta gamma
 repeat' first | omega | constructor | apply Int.add_pos | apply Int.mul_pos

theorem squares (d e f g : Int) : bil (square d e) (square f g) =
 square (3*d*f-e*f-d*g) (d*f) := (quad d e f g).symm

theorem scaleTwice (i j x) : scale (i*j) x = scale i (scale j x) := by
 simp only [scale,Int.mul_assoc]

/-- A directed change whose first difference remains visible at any parent. -/
structure Strong (q : Nat) (x y : Tree) : Prop where
 lower : Agree q x y
 data : ∃ d e a b c k : Int, 0<e ∧ e<d ∧ 0<b ∧ 0<c ∧ 0<k ∧ a<0 ∧
   atZero x = square d e ∧ atZero y = square d e ∧
   scale k (gap q x y) = frame d e a b c

theorem combine {q h : Nat} {x y u w}
 (p : Ready q x y) (l : Ready h u w) :
 Strong (q+h) (fork x u y w) (fork x w y u) ∧
 (gap (q+h) (fork x u y w) (fork x w y u)).1 ≠ 0 := by
 obtain ⟨d,e,a,b,c,k,he,hd,hb,hc,hk,hx,hy,hu⟩ := p.data
 obtain ⟨f,g,j,i,o,z,hg,hf,hi,ho,hz,hw,hv,hn⟩ := l.data
 obtain ⟨lo,ga⟩ := switchGap p.lower l.lower
 rw [hy,hv] at ga
 let t := 3*d*f-e*f-d*g
 let r := d*f
 let s := 3*t-2*r
 have hr : 0<r := Int.mul_pos (by omega) (by omega)
 have ht : r<t := by
   have l1 := Int.mul_pos (show 0<d-e by omega) (show 0<f by omega)
   have l2 := Int.mul_pos (show 0<d by omega) (show 0<f-g by omega)
   rw [Int.sub_mul] at l1
   rw [Int.mul_sub] at l2
   unfold t r; rw [Int.mul_assoc]; omega
 have hs : t<s := by unfold s; omega
 have hpos : 0<t := by omega
 have hss : 0<s := by omega
 have e0 : 3*t*t-r*t-t*r=s*t := by
   unfold s; rw [Int.sub_mul (3*t) (2*r) t,Int.mul_assoc 2,Int.mul_comm t r]; omega
 have eq1 : atZero (fork x u y w) = square (s*t) (t*t) := by
   simp only [fork,zeroNode,hx,hy,hw,hv,squares]
   rw [←e0]
 have eq2 : atZero (fork x w y u) = square (s*t) (t*t) := by
   simp only [fork,zeroNode,hx,hy,hw,hv,squares]
   rw [←e0]
 have e1 := transform d e f g a b c j i o
 dsimp only at e1
 rw [←hu,←hn,←scalars,←scaleTwice] at e1
 have e2 := congrArg (scale (s*s*t*t*(k*z))) ga
 have w0 := e2.trans e1
 have hd0 : 0<d := by omega
 have hf0 : 0<f := by omega
 obtain ⟨pos,mid,last⟩ := signs hr ht
   (show 0<b*f*(i*d) by repeat' first | apply Int.mul_pos | assumption)
   (show 0<b*f*(o*d*d)+c*f*f*(i*d) by repeat' first | apply Int.add_pos | apply Int.mul_pos | assumption)
   (show 0<c*f*f*(o*d*d) by repeat' first | apply Int.mul_pos | assumption)
 refine ⟨⟨lo,_,_,_,_,_,_,Int.mul_pos hpos hpos,?_,mid,last,?_,(show 0-alpha t r (b*f*(i*d)) (b*f*(o*d*d)+c*f*f*(i*d)) (c*f*f*(o*d*d)) < 0 by omega),eq1,eq2,w0⟩,?_⟩
 · exact Int.mul_lt_mul_of_pos_right hs hpos
 · repeat' first | apply Int.mul_pos | assumption
 · intro bad
   have eq := congrArg Prod.fst w0
   have neg := Int.mul_pos (Int.mul_pos pos (Int.mul_pos hss hpos)) (Int.mul_pos hss hpos)
   simp only [scale,frame,bad,Int.mul_zero,Int.zero_sub,Int.neg_mul] at eq
   exact (Int.ne_of_gt neg) (Int.neg_eq_zero.mp eq.symm)
end Deletion.Three
