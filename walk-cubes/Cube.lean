import Switches
namespace HC
open T

def tree (r : Nat) (x : Word) : List T → T
 | [] => e
 | u::us => n (pipe r (P r u (x (cut (r+1) u)))) (tree r x us)

def vertices (r : Nat) (us : List T) (x : Word) := spots (tree r x us) e
def ham (r : Nat) (x y : Word) : List T → Nat
 | [] => 0
 | u::us => (if x (cut (r+1) u)=y (cut (r+1) u) then 0 else 1) + ham r x y us

variable {r : Nat} {x y : Word}

theorem along {k a b} (p : Nat) (h : Same k a b) : Same k (pipe p a) (pipe p b) := by
 induction p with
 | zero => exact h
 | succ p ih => exact ih.add (sid _ _)

theorem back {k a b} (p : Nat) (h : Same k a b) : Same k (stem p a) (stem p b) := by
 induction p generalizing a b with
 | zero => exact h
 | succ p ih => exact ih ((sid _ _).add h)

theorem stretch {a b z w m} (p : Nat) (hr : 2≤r) (h : Same (r+4) a b)
 (q : Same (r+4) z w)
 (g : Good (r+4) (score r x y) (spots a (stem p z)) (spots b (stem p w)) m) :
 Good (r+4) (score r x y) (spots (pipe p a) z) (spots (pipe p b) w) m := by
 induction p generalizing z w with
 | zero => exact g
 | succ p ih =>
   have hd := steady (x:=x) (y:=y) hr (along p h) (sid _ e) q
   have tl := ih ((sid _ _).add q) g
   simp only [pipe,spots,List.append_nil]
   simpa only [Nat.zero_add,List.cons_append,List.nil_append] using hd.append tl

theorem trees (r : Nat) (x y : Word) (us : List T) : Same (r+4) (tree r x us) (tree r y us) := by
 induction us with
 | nil => exact sid _ _
 | cons u us ih => exact (along r ((sid _ _).add (jSame _ _ _))).add ih

theorem spine {us : List T} {z w} (hr : 2≤r) (tags : ∀ u ∈ us, Tag r u)
 (q : Same (r+4) z w) :
 Good (r+4) (score r x y) (spots (tree r x us) z) (spots (tree r y us) w)
   (4 * ham r x y us) := by
 induction us generalizing z w with
 | nil => exact emptyGood
 | cons u us ih =>
   have pp := (sid (r+4) u).add (jSame r (x (cut (r+1) u)) (y (cut (r+1) u)))
   have p := along r pp
   have rest := trees r x y us
   have hd := steady (x:=x) (y:=y) hr p rest q
   have joint := jointGood (x:=x) (y:=y) hr (tags u (by simp)) (back r (rest.add q))
   have step := stretch r hr pp (rest.add q) joint
   have tl := ih (fun a h => tags a (by simp [h])) (p.add q)
   rw [ham,Nat.mul_add]
   exact (Nat.zero_add _ ▸ hd.append (step.append tl) : Good _ _ _ _ _)

/-- Every matching pays at least four final gaps per differing tag.
A matching with that cost and no earlier gaps exists. -/
theorem cube {us : List T} (hr : 2≤r) (tags : ∀ u ∈ us, Tag r u) (x y : Word) :
 let a := vertices r us x
 let b := vertices r us y
 (a.map profile).Perm (b.map profile) ∧
 (∀ k<r+4, Match (Cost true k) a b 0) ∧
 Match (Cost true (r+4)) a b (4 * ham r x y us) ∧
 (∀ c m, Match (Cost c (r+4)) a b m → 4 * ham r x y us ≤ m) := by
 have g := spine (x:=x) (y:=y) hr tags (sid _ e)
 refine ⟨g.walks,g.earlier,g.now,?_⟩
 intro c m p
 have l := lower hr x y p
 unfold vertices at l
 rw [g.bill] at l
 omega
end HC
