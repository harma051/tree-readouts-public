import Adaptive
namespace Deletion.Play
open Tree

variable {x y : Tree} {L : Links x y} {n : Nat}

theorem Safe.observe (h : Safe L) {α : Type} (p : α → Pos x) (q : α → Pos y)
 (e : ∀ i, L (p i) (q i)) (u v : Expr α) :
 root _ (runExpr x (one x ∘ p) u) = root _ (runExpr y (one y ∘ q) u) ∧
 dot _ (runExpr x (one x ∘ p) u) (runExpr x (one x ∘ p) v) =
 dot _ (runExpr y (one y ∘ q) u) (runExpr y (one y ∘ q) v) := by
 obtain ⟨m,s,b,r⟩ := h
 have z : b.p.f ∘ (one x ∘ p) = one y ∘ q := funext fun i => (r _ _ (e i)).2
 have f := b.observe (one x ∘ p) (fun i => (r _ _ (e i)).1) u v
 rw [z] at f; exact f

/-- An offer witnessing the next round necessarily agrees with all previous choices. -/
theorem Can.offer (h : Can (n+1) L) :
 ∃ (f : Pos x → Pos y) (g : Pos y → Pos x),
 (∀ p, g (f p)=p) ∧ (∀ q, f (g q)=q) ∧ (∀ p q, L p q → f p=q) ∧
 ∀ p, ∃ R : Links x y, (∀ a b, L a b → R a b) ∧ R p (f p) ∧ Can n R := by
 obtain ⟨_,f,g,b,c,u⟩ := succ.mp h
 refine ⟨f,g,b,c,?_,u⟩
 intro p q e
 obtain ⟨_,m,s,t⟩ := u p
 exact t.safe.functional s (m _ _ e)

/-- Start a unit signal at a single vertex and apply the adjacency
    operator n times. The external input is zero. -/
def pulse (i : Bool) : Expr Bool := .diff (.fill 1) (.block i (.fill 1))
def steps : Nat → Expr Bool
 | 0 => pulse false
 | n+1 => .move (steps n) 0

def walk (x : Tree) (p q : Pos x) (k : Nat) : Int :=
 let s := fun i : Bool => one x (if i then q else p)
 dot x (runExpr x s (steps k)) (runExpr x s (pulse true))

theorem Safe.walks (h : Safe L) {p r : Pos x} {q s : Pos y}
 (u : L p q) (v : L r s) : walk x p r = walk y q s := by
 funext k
 exact (h.observe (fun i : Bool => if i then r else p) (fun i => if i then s else q)
   (by intro i; cases i; exact u; exact v) (steps k) (pulse true)).2

/-- Equality of vertex colors. The update compares a multiset over ALL
    vertices, retaining both the entire walk sequence and the previous color. -/
def Color (x y : Tree) : Nat → Pos x → Pos y → Prop
 | 0,p,q => walk x p p=walk y q q
 | n+1,p,q => Color x y n p q ∧
   ∃ (f : Pos x → Pos y) (g : Pos y → Pos x),
   (∀ i, g (f i)=i) ∧ (∀ i, f (g i)=i) ∧ f p=q ∧
   ∀ v, walk x p v=walk y q (f v) ∧ Color x y n v (f v)

def SameColors (n : Nat) (x y : Tree) :=
 ∃ (f : Pos x → Pos y) (g : Pos y → Pos x),
 (∀ p, g (f p)=p) ∧ (∀ q, f (g q)=q) ∧ ∀ p, Color x y n p (f p)

theorem Can.color (h : Can n L) {p q} (e : L p q) : Color x y n p q := by
 induction n generalizing L p q with
 | zero => exact h.safe.walks e e
 | succ n ih =>
   obtain ⟨f,g,b,c,r,u⟩ := h.offer
   refine ⟨ih h.less e,f,g,b,c,r _ _ e,?_⟩
   intro v
   obtain ⟨_,m,s,t⟩ := u v
   exact ⟨t.safe.walks (m _ _ e) s,ih t s⟩

theorem colors (h : Online (n+1) x y) : SameColors n x y := by
 obtain ⟨f,g,b,c,_,u⟩ := Can.offer h
 refine ⟨f,g,b,c,?_⟩
 intro v
 obtain ⟨_,_,s,t⟩ := u v
 exact t.color s

#print axioms Safe.observe
#print axioms Can.offer
#print axioms colors
end Deletion.Play
