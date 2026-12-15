import Midpoint
namespace Distance
variable {V W : Type}

theorem totalAdd (l : List V) (f g : V → Int) :
 total l (fun i => f i+g i)=total l f+total l g := by
 induction l with
 | nil => rfl
 | cons a l ih =>
   unfold total at *
   simp only [List.map_cons,List.sum_cons,ih]; omega

theorem reorder (l : List V) (r : List W) (f : V → W → Int) :
 total l (fun i => total r (f i))=total r (fun j => total l (fun i => f i j)) := by
 induction l with
 | nil =>
   exact (noOutput r _ (fun _ => rfl)).symm
 | cons a l ih =>
   change total r (f a)+total l (fun i => total r (f i))=
      total r (fun j => f a j+total l (fun i => f i j))
   rw [totalAdd,ih]

namespace Tree
variable (T : Tree V)

theorem unitColumn (x) (f : V → Int) :
 total T.nodes (fun i => T.walks x i 0*f i)=f x := by
 have aux (l : List V) (a : l.Nodup) (e : x∈l) :
    total l (fun i => T.walks x i 0*f i)=f x := by
   induction l with
   | nil => simp at e
   | cons v l ih =>
     obtain ⟨u,w⟩ := List.nodup_cons.mp a
     change T.walks x v 0*f v+total l _=f x
     rw [walks]
     by_cases b : x=v
     · subst v
       rw [if_pos ((T.zero x x).mpr rfl),Int.one_mul]
       suffices h : total l (fun i => T.walks x i 0*f i)=0 by rw [h,Int.add_zero]
       have aux' (s : List V) (k : x∉s) : total s (fun i => T.walks x i 0*f i)=0 := by
         induction s with
         | nil => rfl
         | cons y s h =>
           simp only [List.mem_cons,not_or] at k
           change T.walks x y 0*f y+total s _=0
           rw [walks,if_neg (mt (T.zero _ _).mp k.1),h k.2,Int.zero_mul,Int.add_zero]
       exact aux' _ u
     · rw [if_neg (mt (T.zero _ _).mp b),Int.zero_mul,Int.zero_add]
       exact ih w ((List.mem_cons.mp e).resolve_left b)
 exact aux _ T.once (T.all x)

theorem slide (x y : V) (m n) :
 total T.nodes (fun i => T.walks x i (m+1)*T.walks y i n)=
 total T.nodes (fun j => T.walks y j (n+1)*T.walks x j m) := by
 let F (i j : V) := T.adj i j*T.walks x j m*T.walks y i n
 refine Eq.trans (b:=total T.nodes (fun i => total T.nodes (F i))) ?_ ?_
 · apply congrArg (total T.nodes)
   funext i
   rw [walks,Int.mul_comm]
   symm
   exact factor T.nodes _ _ _ (fun j => Int.mul_comm _ _)
 rw [reorder]
 apply congrArg (total T.nodes)
 funext j
 rw [walks,Int.mul_comm]
 apply factor
 intro i
 unfold F adj
 rw [T.sym i j]
 simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem convolution (x y : V) (m n : Nat) :
 total T.nodes (fun i => T.walks x i m*T.walks y i n)=T.walks y x (n+m) := by
 induction m generalizing n with
 | zero => exact T.unitColumn x _
 | succ m ih =>
   rw [slide,show n+(m+1)=n+1+m by omega,←ih (n+1)]
   apply congrArg (total T.nodes)
   funext i
   exact Int.mul_comm _ _

theorem reverseWalk (x y : V) (n : Nat) : T.walks x y n=T.walks y x n := by
 have h := T.convolution x y n 0
 rw [Nat.zero_add] at h
 rw [←h,←T.unitColumn y (fun i => T.walks x i n)]
 apply congrArg (total T.nodes)
 funext i
 exact Int.mul_comm _ _

#print axioms reverseWalk
end Tree
end Distance
