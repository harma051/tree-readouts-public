import Result
namespace HC
open T

theorem reorder {α β : Type} {f : α → β} {l : List α} {b : List β}
 (h : (l.map f).Perm b) : ∃ l', l.Perm l' ∧ l'.map f=b := by
 generalize e : l.map f = a at h
 induction h generalizing l with
 | nil => exact ⟨l,.refl _,e⟩
 | cons _ _ ih =>
   cases l with
   | nil => simp at e
   | cons a l =>
     simp only [List.map_cons,List.cons.injEq] at e
     obtain ⟨m,p,q⟩ := ih e.2
     exact ⟨a::m,.cons _ p,by simp [q,e.1]⟩
 | swap =>
   cases l with
   | nil => simp at e
   | cons a l =>
     cases l with
     | nil => simp at e
     | cons b l =>
       simp only [List.map_cons,List.cons.injEq] at e
       exact ⟨b::a::l,.swap _ _ _,by simp [e.1,e.2.1,e.2.2]⟩
 | trans _ _ ih ig =>
   obtain ⟨_,p,q⟩ := ih e
   obtain ⟨_,m,n⟩ := ig q
   exact ⟨_,p.trans m,n⟩

/-- Choose a simultaneous numbering, independent of walk length or opponent. -/
theorem indexing {d r : Nat} (hr : 2≤r) (cap : d≤(bank r).length) :
 ∃ order : List Bool → List Spot, ∀ x, x.length=d →
   (graph r d x).Perm (order x) ∧
   (order x).map profile = (graph r d (List.replicate d false)).map profile := by
 have aux (x : List Bool) : ∃ l, x.length=d →
     (graph r d x).Perm l ∧ l.map profile =
     (graph r d (List.replicate d false)).map profile := by
   by_cases h : x.length=d
   · obtain ⟨l,g⟩ := reorder (result hr cap x (List.replicate d false) h (by simp) (natural (fun _ => 1))).1
     exact ⟨l,fun _ => g⟩
   · exact ⟨[],fun he => (h he).elim⟩
 exact ⟨fun x => Classical.choose (aux x),fun x => Classical.choose_spec (aux x)⟩

def size : T → Nat
 | e => 0
 | n a b => 1 + size a + size b

theorem count (a w : T) : (spots a w).length = size a := by
 induction a generalizing w with
 | e => rfl
 | n a b ih ig => simp [spots,ih,ig,size]; omega

theorem sizePipe (k : Nat) (a : T) : size (pipe k a) = k + size a := by
 induction k with
 | zero => simp [pipe]
 | succ k ih => simp [pipe,size,ih]; omega

theorem sizeLimb (a : Bool) : size (limb a) = 11 := by cases a <;> rfl

theorem orderFormula {r} (hr : 2≤r) (x : Word) (us : List T) :
 (vertices r us x).length = us.length * (49+5*r) + (us.map size).sum := by
 unfold vertices
 rw [count]
 induction us with
 | nil => simp [tree,size]
 | cons u us ih =>
   simp only [tree,size,sizePipe,P,J,A,L,C,R,sizeLimb,List.length_cons,
      List.map_cons,List.sum_cons,Nat.succ_mul,ih]
   omega
#print axioms indexing
#print axioms orderFormula
end HC
