import Limits
import AnySize
namespace Deletion.Three
open Tree Hierarchy Plan

/-- Both boundary values vanish at 2. -/
def dark (c : Card) := c.d 2 = 0 ∧ c.e 2 = 0

private theorem active {x y} (m : Mask (node x y))
    (h : ¬ dark (card (node x y) m)) :
    ¬ dark (card x m.2.1) ∧ ¬ dark (card y m.2.2) := by
  constructor <;> intro u <;> apply h <;> rw [card] <;>
    split <;> simp [dark, keep, erase, u.1, u.2]

private theorem seedZero (s) : (full (make Plan.seed s)).d 2 = 0 := by
  cases s <;> decide +kernel

private theorem pay {p t : Plan} (a b) (m : Mask (node (make p a) (make t b)))
    (h : ¬ dark (card _ m))
    (l : 2 ≤ level p → weight p + 20 ≤ 30 * removed (make p a) m.2.1)
    (r : 2 ≤ level t → weight t + 20 ≤ 30 * removed (make t b) m.2.2) :
    weight p + weight t + 10 ≤ 30 * removed _ m := by
  rw [removed]
  have aux (u : Plan) (k : level u < 2) : u = Plan.seed := by
    cases u with
    | seed => rfl
    | branch v w =>
      rw [level] at k
      have := positiveLevel v
      have := positiveLevel w
      omega
  by_cases i : 2 ≤ level p
  · specialize l i
    by_cases j : 2 ≤ level t
    · specialize r j
      omega
    · obtain rfl := aux t (by omega)
      rw [weight]
      omega
  obtain rfl := aux p (by omega)
  rw [weight]
  by_cases j : 2 ≤ level t
  · specialize r j
    omega
  obtain rfl := aux t (by omega)
  rw [weight]
  apply Classical.byContradiction
  intro bad
  have x := (emptyMask m.2.1 (by omega)).1
  have y := (emptyMask m.2.2 (by omega)).1
  apply h
  rw [card]
  split <;> simp [dark, keep, erase, x, y, seedZero]


private theorem cardCost (p : Plan) (s) (m : Mask (make p s))
    (h : ¬ dark (card _ m)) (k : 2 ≤ level p) :
    weight p + 20 ≤ 30 * removed _ m := by
  induction p generalizing s with
  | seed => simp [level] at k
  | branch u v l r =>
    simp only [make, fork] at m h ⊢
    obtain ⟨a,b⟩ := active m h
    have x := pay false s m.2.1 a (l _ _ (active _ a).1) (r _ _ (active _ a).2)
    have y := pay true (!s) m.2.2 b (l _ _ (active _ b).1) (r _ _ (active _ b).2)
    rw [weight, removed]
    omega

private theorem liftDark (t n) (m : Mask (wrap n t)) (h : ¬ dark (card _ m)) :
    ∃ i : Mask t, ¬ dark (card _ i) ∧ removed _ i ≤ removed _ m := by
  induction n generalizing t with
  | zero => exact ⟨m,h,Nat.le_refl _⟩
  | succ n ih =>
    simp only [wrap] at m h ⊢
    obtain ⟨i,a,b⟩ := ih (node t nil) m h
    refine ⟨i.2.1,(active i a).1,?_⟩
    rw [removed] at b
    omega

/-- Every bracketing, either side, and any length of added stem.
    Even the whole collection of values at 2 is zero in this range. -/
theorem zeroCards (p : Plan) (k : 2 ≤ level p) (s n)
    (m : Mask (wrap n (make p s))) (small : 3 * removed _ m < level p * level p + 2) :
    characteristic _ m 2 = 0 := by
  rw [correct]
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,a,b⟩ := liftDark _ _ m (fun h => bad h.1)
  have := cardCost p s i a k
  have c := quadratic p
  rw [Nat.mul_assoc] at c
  omega


/-- The first unequal polynomial deck is at q. Every card through q,
    and even those strictly below (q²+2)/3, vanishes at 2. -/
theorem blindFamily (q N : Nat) (hq : 3 ≤ q) (sz : weight (balanced q) ≤ N+1) :
    ∃ x y, vertices x = N ∧ vertices y = N ∧ FirstAt q x y ∧
      ∀ t, t = x ∨ t = y → ∀ m : Mask t,
        removed t m ≤ q ∨ 3 * removed t m < q*q+2 → characteristic t m 2 = 0 := by
  let n := N - vertices (make (balanced q) false)
  have u := size (balanced q) false
  have v := size (balanced q) true
  have g := grow (plant q (by omega)) n
  have e := (balance q (by omega)).1
  refine ⟨_,_,?_,?_,g.exact,?_⟩
  · rw [wrapSize]; unfold n; omega
  · rw [wrapSize]; unfold n; omega
  intro t ht m b
  have c := Nat.mul_le_mul_right q hq
  have small : 3 * removed _ m < level (balanced q) * level (balanced q) + 2 := by
    rw [e]; omega
  rcases ht with rfl|rfl <;> exact zeroCards _ (by omega) _ _ m small

/-- The 39-vertex boundary case has equal sums of squares at 2,
    although the second decks differ. -/
theorem blind39 :
    ∃ x y, vertices x = 39 ∧ vertices y = 39 ∧ FirstAt 2 x y ∧
      AnySize.score 2 x = AnySize.score 2 y := by
  let p := branch Plan.seed Plan.seed
  refine ⟨make p false, make p true, rfl, rfl, (strong p (by decide)).exact, ?_⟩
  have z := (Signal.switchGap ready.lower ready.lower).2
  have c : layer (diff (deck smallX) (deck smallY)) 1 = diff (cut1 smallX) (cut1 smallY) := by
    funext f
    change layer (deck smallX) 1 f - layer (deck smallY) 1 f = cut1 smallX f - cut1 smallY f
    rw [byOne,byOne,twins]; omega
  have y : Signal.atZero smallY = (0,0,(full smallY).e 2 * (full smallY).e 2) := by
    rw [Signal.zeroFull]
    simp [Deletion.mom, atom, show (full smallY).d 2 = 0 by decide +kernel]
  have w : (Signal.gap 1 smallX smallY).1 = 0 := by
    unfold Signal.gap Deletion.coeff
    rw [c]
    decide +kernel
  rw [y] at z
  have e : (Signal.gap 2 (make p false) (make p true)).1 = 0 := by
    simp only [p, make, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show 2 = 1+1 from rfl, z]
    generalize Signal.gap 1 smallX smallY = t at w ⊢
    rcases t with ⟨a,b,f⟩
    change a = 0 at w
    simp [Deletion.bil, minus, w]
  unfold Signal.gap at e
  rw [Deletion.coeffDiff] at e
  apply Int.sub_eq_zero.mp
  exact e

#print axioms blindFamily
#print axioms blind39
end Deletion.Three
