import JoinMarks
namespace Deletion.Play
open Tree AnySize Signal

theorem stemLive (k) : root (stem k) (flat 1 (stem k))=1 := by cases k <;> rfl

theorem stemBuffer (k) : buffer (stem (k+2)) (leaves (stem (k+2)) 1) := by
 cases k with
 | zero => exact ⟨⟨rfl,rfl⟩,rfl⟩
 | succ k =>
   simp only [stem,buffer,quiet,leaves,mapVal,tick,flat,nodeRoot,stemLive]
   exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem stemFirst (k) : first (stem k) 1=flat 0 (stem k) := by
 induction k with
 | zero => rfl
 | succ k ih =>
   cases k with
   | zero => rfl
   | succ k =>
     cases k with
     | zero => rfl
     | succ k =>
       have u : leaves (stem (k+2+1)) 1=(0,leaves (stem (k+2)) 1,()) := by
         change leaves (node (stem (k+2)) nil) 1=_
         simp only [leaves,mapVal,tick,flat,stemLive]; rfl
       have z := startJoin (a:=stem (k+2)) (b:=nil) u (stemBuffer k) ⟨⟨rfl,rfl⟩,rfl⟩
       rw [ih] at z; exact z

def pad (k) (t : Tree) := node t (stem (k+2))

theorem padSize (k t) : vertices (pad k t)=vertices t+6+k := by
 rw [pad,vertices,stemSize]; omega

theorem padMarks {t : Tree} (k n)
 (a : root t (flat 1 t)=1) (b : buffer t (leaves t 1))
 (q : ∀ i<n, quiet t (marks t 1 i)) :
 marks (pad k t) 0 n=(0,marks t 1 n,flat 0 (stem (k+2))) := by
 induction n with
 | zero =>
   have u := startJoin (leavesJoin a (stemLive (k+2)) (Or.inl rfl)) b (stemBuffer k)
   rw [stemFirst] at u; exact u
 | succ n ih =>
   rw [marks,ih (fun i e => q i (by omega))]
   have z : quiet (stem (k+2)) (flat 0 (stem (k+2))) :=
     ⟨rootZero _,by rw [tickZero,rootZero]⟩
   have f := growJoin (q n (by omega)) z
   have g : grow (stem (k+2)) (flat 0 (stem (k+2)))=flat 0 (stem (k+2)) := by
     simp only [grow,act,tickZero,zipZero]
   rw [g] at f; exact f

end Deletion.Play
