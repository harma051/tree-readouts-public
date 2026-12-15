import Nine
namespace Deletion.Three
open Tree Hierarchy

variable {q : Nat} {x y : Tree}

theorem Strong.ready (p : Strong q x y) : Ready q x y := by
 obtain ⟨d,e,a,b,c,k,l,m,n,o,r,_,u,v,w⟩ := p.data
 exact ⟨p.lower,d,e,a,b,c,k,l,m,n,o,r,u,v,w⟩

theorem Strong.exact (p : Strong q x y) : FirstAt q x y := by
 obtain ⟨d,e,a,b,c,k,l,m,_,_,_,ha,_,_,w⟩ := p.data
 apply separate p.lower
 intro bad
 have h := congrArg Prod.fst w
 simp only [frame,scale,bad,Int.mul_zero] at h
 have hd : 0<d := by omega
 have neg := Int.mul_neg_of_neg_of_pos (Int.mul_neg_of_neg_of_pos ha hd) hd
 omega

theorem positive (u) : ∃ d e : Int, 0≤e ∧ e<d ∧ atZero u=square d e := by
 induction u with
 | nil => exact ⟨1,0,by decide,by decide,by rw [zeroFull]; rfl⟩
 | node x y l r =>
   obtain ⟨d,e,he,hd,hx⟩ := l
   obtain ⟨f,g,hg,hf,hy⟩ := r
   have h := Int.mul_pos (show 0<d by omega) (show 0<f by omega)
   rw [zeroNode,hx,hy,squares]
   refine ⟨_,_,by omega,?_,rfl⟩
   have a := Int.mul_pos (show 0<d-e by omega) (show 0<f by omega)
   have b := Int.mul_pos (show 0<d by omega) (show 0<f-g by omega)
   rw [Int.sub_mul] at a; rw [Int.mul_sub] at b
   rw [Int.mul_assoc 3]; omega

theorem reorient (t r a b c : Int) :
 scale (t*t) (arm t r a b c) =
 frame t r (a*t*t-2*b*t-c) (b*r*t+c*r) (c*r*r) := by
 dsimp only [scale,arm,frame]
 poly3

theorem propagate (k v w) : scale k (bil v w) = bil (scale k v) w := by
 rcases v with ⟨_,_,_⟩; rcases w with ⟨_,_,_⟩
 simp only [scale,bil,Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,
   Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

theorem Strong.graft (p : Strong q x y) (u) : Strong q (node x u) (node y u) := by
 obtain ⟨d,e,a,b,c,k,he,hd,hb,hc,hk,ha,hx,hy,v⟩ := p.data
 obtain ⟨f,g,hg,hf,w⟩ := positive u
 have h : 0<f := by omega
 have hr := Int.mul_pos (show 0<d by omega) h
 let t := 3*d*f-e*f-d*g
 have htr : d*f<t := by
   have r := Int.mul_pos (show 0<d-e by omega) h
   have l := Int.mul_pos (show 0<d by omega) (show 0<f-g by omega)
   rw [Int.sub_mul] at r; rw [Int.mul_sub] at l
   unfold t; rw [Int.mul_assoc 3]; omega
 have ht : 0<t := by omega
 have l : gap q (node x u) (node y u) = bil (gap q x y) (atZero u) :=
   coeffJoin (.minus (finite x) (finite y)) (finite u) p.lower (base _)
 have eq := reorient t (d*f) a (b*f) (c*f*f)
 have z := congrArg (scale (t*t*k)) l
 rw [scaleTwice (t*t) k (bil _ _),w,propagate,v,side] at z
 have z := z.trans eq
 refine ⟨lhs p.lower _,_,_,_,_,_,_,hr,htr,?_,?_,?_,?_,?_,?_,z⟩
 · repeat' first | assumption | apply Int.add_pos | apply Int.mul_pos | decide
 · repeat' first | assumption | apply Int.mul_pos
 · repeat' first | assumption | apply Int.mul_pos
 · have n := Int.mul_neg_of_neg_of_pos (Int.mul_neg_of_neg_of_pos ha ht) ht
   have m := Int.mul_pos (Int.mul_pos (show (0:Int)<2 by decide) (Int.mul_pos hb h)) ht
   have o := Int.mul_pos (Int.mul_pos hc h) h
   omega
 · rw [zeroNode,hx,w,squares]
 · rw [zeroNode,hy,w,squares]
end Deletion.Three
