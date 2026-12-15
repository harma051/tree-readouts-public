import Rows
namespace Deletion.Play
open Tree

def tower : Nat → Bool → Tree
 | 0,b => fork X (if b then Y else X) Y (if b then X else Y)
 | n+1,b => fork (tower n false) (tower n b) (tower n true) (tower n (!b))

def quiet (x : Tree) (v : Val x) := root x v=0 ∧ root x (tick x v 0)=0

def buffer (x) (v : Val x) := quiet x v ∧ root x (tick x (tick x v 0) 0)=0

theorem topOf {a b c d : Tree} {u : Val a} {v : Val b} {w : Val c} {z : Val d}
 (r : root a u=0) (s : root b v=0) (t : root c w=0) (l : root d z=0) :
 tick (fork a b c d) (pack a b c d 0 0 u v w z) 0 =
 pack a b c d 0 0 (tick a u 0) (tick b v 0) (tick c w 0) (tick d z 0) := by
 simp only [pack,tick,nodeRoot,r,s,t,l,Int.add_zero]

theorem quietPack (a b c d u v w z) : quiet (fork a b c d) (pack a b c d 0 0 u v w z) :=
 ⟨rfl,rfl⟩

theorem canopy (a b c d : Tree) (h : Int) (e : h=0 ∨ h=1)
 (i : root a (flat 1 a)=1) (j : root b (flat 1 b)=1)
 (k : root c (flat 1 c)=1) (l : root d (flat 1 d)=1) :
 leaves (fork a b c d) h =
 pack a b c d 0 0 (leaves a 1) (leaves b 1) (leaves c 1) (leaves d 1) := by
 rcases e with rfl|rfl <;> simp only [leaves,mapVal,flat,tick,nodeRoot,pack,i,j,k,l] <;> rfl

theorem live (n b) : root (tower n b) (flat 1 (tower n b))=1 := by cases n <;> rfl

theorem buffered (n b) : buffer (tower n b) (leaves (tower n b) 1) := by
 cases n with
 | zero => cases b <;> exact ⟨⟨rfl,rfl⟩,rfl⟩
 | succ n =>
   rw [tower,canopy _ _ _ _ 1 (Or.inr rfl) (live _ _) (live _ _) (live _ _) (live _ _)]
   refine ⟨quietPack _ _ _ _ _ _ _ _,?_⟩
   have l (i) : root (tower n i) (leaves (tower n i) 1)=0 := by
     cases n <;> rfl
   rw [topOf (l _) (l _) (l _) (l _)]
   rfl

theorem initialPack {a b c d : Tree}
 (r : buffer a (leaves a 1)) (s : buffer b (leaves b 1))
 (t : buffer c (leaves c 1)) (l : buffer d (leaves d 1))
 {h : Int} (e : leaves (fork a b c d) h =
 pack a b c d 0 0 (leaves a 1) (leaves b 1) (leaves c 1) (leaves d 1)) :
 first (fork a b c d) h = pack a b c d 0 0 (first a 1) (first b 1) (first c 1) (first d 1) := by
 unfold first
 rw [e]
 simp only [act]
 rw [topOf r.1.1 s.1.1 t.1.1 l.1.1,topOf r.1.2 s.1.2 t.1.2 l.1.2]
 rw [topOf r.2 s.2 t.2 l.2]
 rfl

theorem firstPack (n b h) (e : h=0 ∨ h=1) :
 first (tower (n+1) b) h =
 pack (tower n false) (tower n b) (tower n true) (tower n (!b)) 0 0 (first (tower n false) 1) (first (tower n b) 1)
   (first (tower n true) 1) (first (tower n (!b)) 1) := by
 exact initialPack (buffered n false) (buffered n b) (buffered n true) (buffered n (!b))
   (canopy _ _ _ _ _ e (live _ _) (live _ _) (live _ _) (live _ _))

end Deletion.Play
