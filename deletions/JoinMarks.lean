import Bounds
namespace Deletion.Play
open Tree

variable {a b : Tree} {h : Int}

theorem startJoin (e : leaves (node a b) h=(0,leaves a 1,leaves b 1))
 (u : buffer a (leaves a 1)) (v : buffer b (leaves b 1)) :
 first (node a b) h=(0,first a 1,first b 1) := by
 unfold first
 simp only [e,act,tick,u.1.1,u.1.2,u.2,v.1.1,v.1.2,v.2,Int.add_zero]
 rfl

theorem growJoin {u : Val a} {v : Val b} (p : quiet a u) (q : quiet b v) :
 grow (node a b) (0,u,v)=(0,grow a u,grow b v) := by
 simp only [grow,act,tick,p.1,p.2,q.1,q.2,Int.add_zero]
 rfl

theorem leavesJoin (l : root a (flat 1 a)=1) (r : root b (flat 1 b)=1)
 (p : h=0 ∨ h=1) :
 leaves (node a b) h=(0,leaves a 1,leaves b 1) := by
 rcases p with rfl|rfl <;> simp only [leaves,mapVal,tick,flat,l,r] <;> rfl

theorem towerQuiet (n b k) (e : k<n) : quiet (tower n b) (marks (tower n b) 1 k) := by
 cases n with
 | zero => omega
 | succ n => exact (below k n (by omega) b _ (Or.inr rfl)).2

def sleeve (a : Tree) := node a nil

theorem wrapped (n b) :
 leaves (sleeve (tower n b)) 1=(0,leaves (tower n b) 1,()) := by
 simp only [sleeve,leaves,mapVal,tick,flat,live]
 rfl

theorem thick (n b) :
 buffer (sleeve (tower n b)) (leaves (sleeve (tower n b)) 1) := by
 rw [wrapped]; have p := buffered n b
 simp only [sleeve,buffer,quiet,tick,nodeRoot,p.1.1,p.1.2]
 exact ⟨⟨trivial,rfl⟩,rfl⟩

theorem sleeveMarks (n b k) (e : k≤n) :
 marks (sleeve (tower n b)) 1 k=(0,marks (tower n b) 1 k,()) ∧
 quiet (sleeve (tower n b)) (marks (sleeve (tower n b)) 1 k) := by
 have eq : marks (sleeve (tower n b)) 1 k=(0,marks (tower n b) 1 k,()) := by
   induction k with
   | zero =>
     exact startJoin (wrapped n b) (buffered n b) (b:=nil) ⟨⟨rfl,rfl⟩,rfl⟩
   | succ k ih =>
     rw [marks,ih (by omega)]
     exact growJoin (towerQuiet n b k e) (b:=nil) (v:=()) ⟨rfl,rfl⟩
 have top : root (tower n b) (marks (tower n b) 1 k)=0 := by
   by_cases z : k=n
   · subst k; exact (reaches n b 1 (Or.inr rfl)).top
   exact (towerQuiet n b k (by omega)).1
 refine ⟨eq,?_⟩
 rw [eq]
 simp only [sleeve,quiet,tick,nodeRoot,top]
 exact ⟨trivial,rfl⟩

end Deletion.Play
