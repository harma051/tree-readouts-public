import Plan
namespace HC
open T
def present : T → Nat | e => 0 | n _ _ => 1
inductive Near : Nat → T → T → Nat → Prop where
 | nil {x y} : Near 0 x y 0
 | tip {x y} : Near 1 x y (if present x=present y then 0 else 1)
 | empty {k} : Near (k+2) e e 0
 | node {k a b x y i j} : Near (k+1) a x i → Near (k+1) b y j →
     Near (k+2) (n a b) (n x y) (i+j)

theorem link {k a b x y i j} (p : Near k a x i) (q : Near k b y j) :
 Near (k+1) (n a b) (n x y) (i+j) := by
 cases k with
 | zero => cases p; cases q; exact Near.tip
 | succ => exact .node p q

theorem nearE (k : Nat) : Near k e e 0 := by
 match k with
 | 0 => exact .nil
 | 1 => exact .tip
 | _+2 => exact .empty

theorem nearId (k : Nat) (x : T) : Near k x x 0 := by
 induction k generalizing x with
 | zero => exact .nil
 | succ k ih =>
   cases x with
   | e => exact nearE _
   | n a b => exact link (ih a) (ih b)

theorem Near.down {k a b i} (h : Near k a b i) {j} (le : j<k) : Near j a b 0 := by
 induction h generalizing j with
 | nil => omega
 | tip => have h0 : j=0 := by omega
          rw [h0]; exact .nil
 | empty => exact nearE _
 | node _ _ ih ig =>
   cases j with
   | zero => exact .nil
   | succ j => exact link (ih (by omega)) (ig (by omega))

theorem Near.small {k a b} (h : Near k a b 0) {j} (le : j≤k) : Near j a b 0 := by
 rcases Nat.eq_or_lt_of_le le with rfl|l
 · exact h
 · exact h.down l

theorem Near.eq {k a b} (h : Near k a b 0) : cut k a=cut k b := by
 generalize eq : 0 = i at h
 induction h with
 | nil => rfl
 | @tip x y => cases x <;> cases y <;> simp_all [cut,present]
 | empty => rfl
 | node _ _ ih ig => rw [cut,cut,ih (by omega),ig (by omega)]

theorem zip3 {A : Type} {R : A → A → Nat → Prop} {a b c d f g i j k}
 (x : R a d i) (y : R b f j) (z : R c g k) :
 Match R [a,b,c] [d,f,g] (i+j+k) := by
 rw [Nat.add_assoc]
 exact ⟨_,.refl _,.cons x (.cons y (.cons z .nil))⟩

theorem wave {k a b c d f g i j l}
 (x : Near k a d i) (y : Near k b f j) (z : Near k c g l) :
 Plan true k (some ⟨a,b,c⟩) (some ⟨d,f,g⟩) (i+j+l) := by
 induction k generalizing a b c d f g i j l with
 | zero => cases x; cases y; cases z; rfl
 | succ k ih =>
   have aux {a b c d f g i j l}
     (x : Near (k+1) a d i) (y : Near (k+1) b f j) (z : Near (k+1) c g l) :
     Plan true k (go a b c) (go d f g) i := by
     cases k with
     | zero => cases x; cases a <;> cases d <;> rfl
     | succ k =>
       have w : Near (k+1) (n b c) (n f g) 0 :=
         link (y.down (by omega)) (z.down (by omega))
       cases x with
       | empty => exact diagonal _ _ none
       | node h t => exact ih h t w
   exact ⟨fun _ => rfl,zip3 (aux x y z) (aux y x z) (aux z x y)⟩
end HC
