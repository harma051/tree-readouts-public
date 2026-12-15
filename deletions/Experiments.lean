import Intertwine
namespace Deletion
open Tree

def minusV : (t : Tree) → Val t → Val t → Val t
 | nil,_,_ => ()
 | node a b,x,y => (x.1-y.1,minusV a x.2.1 y.2.1,minusV b x.2.2 y.2.2)

theorem zeroDot (t) (x : Val t) : dot t x (flat 0 t)=0 := by
 induction t <;> simp_all [flat,dot]

theorem extDot (t) (x y : Val t) (h : ∀ w, dot t x w=dot t y w) : x=y := by
 induction t with
 | nil => rfl
 | node a b l r =>
   obtain ⟨i,x1,x2⟩ := x
   obtain ⟨j,y1,y2⟩ := y
   have e := h (1,flat 0 a,flat 0 b)
   simp [dot,zeroDot] at e
   have u := l x1 y1 (fun w => by simpa [dot,zeroDot] using h (0,w,flat 0 b))
   have v := r x2 y2 (fun w => by simpa [dot,zeroDot] using h (0,flat 0 a,w))
   rw [u,v,e]

theorem dotSeven (t) (x y : Val t) : dot t (seven t x) y = 7*dot t x y := by
 induction t <;> simp_all [dot,seven,Int.mul_assoc,Int.mul_add]

theorem dotMinus (t) (x y w : Val t) :
 dot t (minusV t x y) w = dot t x w-dot t y w := by
 induction t with
 | nil => rfl
 | node a b l r => simp only [dot,minusV,l,r,Int.sub_mul]; omega

theorem sevenFlat (i : Int) (t) : seven t (flat i t) = flat (7*i) t := by
 induction t <;> simp_all [seven,flat]

theorem sevenCut (t) (m : Mask t) (x) : cut t m (seven t x)=seven t (cut t m x) := by
 induction t with
 | nil => rfl
 | node a b l r => simp only [seven,cut,l,r]; split <;> rfl

variable {t u : Tree} {m : Mask t} {n : Mask u}

theorem Bridge.minus (b : Bridge t u m n) (x y) :
 b.p.M (minusV t x y)=minusV u (b.p.M x) (b.p.M y) := by
 apply extDot
 intro w
 rw [b.left.adjoint,dotMinus,dotMinus,b.left.adjoint,b.left.adjoint]

theorem Bridge.measure (b : Bridge t u m n) {x y v w}
 (p : b.p.M x=seven u v) (q : b.p.M y=seven u w) : dot t x y = dot u v w := by
 have e := b.left.adjoint x (b.p.M y)
 rw [b.left.square,p,q,dotSeven,dotComm t,dotSeven,dotSeven,dotComm u,dotSeven,
     dotComm t y,dotComm u w] at e
 omega

/-- Finite experiments over a common alphabet of selectable submasks. -/
inductive Expr (α : Type) where
 | fill (i : Int)
 | diff (x y : Expr α)
 | move (x : Expr α) (parent : Int)
 | block (label : α) (x : Expr α)
 | broadcast (x y : Expr α) (g : Int → Int)

variable {α : Type}
def runExpr (t : Tree) (s : α → Mask t) : Expr α → Val t
 | .fill i => flat i t
 | .diff x y => minusV t (runExpr t s x) (runExpr t s y)
 | .move x p => tick t (runExpr t s x) p
 | .block j x => cut t (s j) (runExpr t s x)
 | .broadcast x y g => flat (g (dot t (runExpr t s x) (runExpr t s y))) t

/-- Action of J - I - A, with J the all-ones matrix. -/
def complementStep (x : Expr α) : Expr α :=
 .diff (.diff (.broadcast (.fill 1) x id) x) (.move x 0)

theorem Bridge.eval (b : Bridge t u m n) (s : α → Mask t)
 (h : ∀ j, within t (s j) m) (e : Expr α) :
 b.p.M (runExpr t s e) = seven u (runExpr u (b.p.f ∘ s) e) := by
 induction e with
 | fill i => rw [runExpr,runExpr,b.p.const,sevenFlat]
 | diff x y l r =>
   rw [runExpr,runExpr,b.minus,l,r]
   apply extDot
   intro w; rw [dotMinus,dotSeven,dotSeven,dotSeven,dotMinus,Int.mul_sub]
 | move x p l =>
   rw [runExpr,runExpr,b.p.advance,l]
   exact ((identPort u n).advance _ _).symm
 | block j x l =>
   rw [runExpr,runExpr,(b.p.below _ (h j)).2.2,l,sevenCut]
   rfl
 | broadcast x y g l r =>
   rw [runExpr,runExpr,b.p.const,b.measure l r,sevenFlat]

theorem Bridge.observe (b : Bridge t u m n) (s : α → Mask t)
 (h : ∀ j, within t (s j) m) (e d : Expr α) :
 root t (runExpr t s e) = root u (runExpr u (b.p.f ∘ s) e) ∧
 dot t (runExpr t s e) (runExpr t s d) =
 dot u (runExpr u (b.p.f ∘ s) e) (runExpr u (b.p.f ∘ s) d) := by
 refine ⟨?_, b.measure (b.eval s h e) (b.eval s h d)⟩
 have p := b.p.atRoot (runExpr t s e)
 rw [b.eval s h e] at p
 have g := (identPort u n).atRoot (runExpr u (b.p.f ∘ s) e)
 change root u (seven u _) = _ at g
 omega


theorem inclusion (t) (i j : Mask t) :
 within t i j ↔ cut t i (cut t j (flat 7 t)) = cut t j (flat 7 t) := by
 induction t with
 | nil => exact ⟨fun _ => rfl,fun _ => trivial⟩
 | node a b l r =>
   obtain ⟨u,i,k⟩ := i
   obtain ⟨v,j,h⟩ := j
   cases u <;> cases v <;> simp [within,cut,flat,l,r,Val]

theorem Port.orderPreserving (p : Port t u m n) (i j : Mask t)
 (hi : within t i m) (hj : within t j m) (e : within t i j) :
 within u (p.f i) (p.f j) := by
 have l := (p.below _ hi).2.2
 have r := (p.below _ hj).2.2
 have k := congrArg p.M ((inclusion _ _ _).mp e)
 rw [l,r,p.const] at k
 apply (inclusion _ _ _).mpr
 have eq : flat (7*7) u=seven u (flat 7 u) := (sevenFlat _ _).symm
 rw [eq,sevenCut,sevenCut] at k
 apply extDot
 intro w
 have z := congrArg (fun v => dot u v w) k
 simp only [dotSeven] at z
 omega

theorem Bridge.subsets (b : Bridge t u m n) (i j : Mask t)
 (hi : within t i m) (hj : within t j m) :
 (within t i j ↔ within u (b.p.f i) (b.p.f j)) ∧
 removed t i = removed u (b.p.f i) ∧ characteristic t i = characteristic u (b.p.f i) := by
 have e := (b.p.below i hi).2.1
 refine ⟨⟨b.p.orderPreserving i j hi hj,?_⟩,?_,?_⟩
 · intro h
   have k := b.q.orderPreserving _ _ (b.p.below _ hi).1 (b.p.below _ hj).1 h
   rwa [b.left.back i hi,b.left.back j hj] at k
 · rw [sizeMatches,sizeMatches,e]
 · rw [correct,correct,e]

theorem experiments (q : Nat) (h : 2≤q) :
 multiplicity (family q false) q ≠ multiplicity (family q true) q ∧
 ∃ b : Pairing (family q false) (family q true) q,
 ∀ m, removed _ m < q → ∃ z : Bridge _ _ m (b.f m),
 ∀ (α : Type) (s : α → Mask (family q false)), (∀ j, within _ (s j) m) →
 ∀ e d : Expr α,
 root _ (runExpr _ s e) = root _ (runExpr _ (z.p.f ∘ s) e) ∧
 dot _ (runExpr _ s e) (runExpr _ s d) =
 dot _ (runExpr _ (z.p.f ∘ s) e) (runExpr _ (z.p.f ∘ s) d) := by
 obtain ⟨b,hb⟩ := simultaneous q (by omega)
 refine ⟨(deletionThreshold q h).2,b,?_⟩
 intro m hm
 obtain ⟨z⟩ := hb m hm
 exact ⟨z,fun _ s hs => z.observe s hs⟩

#print axioms Bridge.subsets
#print axioms experiments
end Deletion
