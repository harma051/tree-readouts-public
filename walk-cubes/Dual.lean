import Decode
namespace HC
abbrev Word := Nat → Bool

def Hit (r : Nat) (x : Word) (s : Spot) : Prop :=
 ∃ u a v, Tag r u ∧
   let z := mid r u a (a ^^ x (cut (r+1) u)) v
   eqB (r+4) s z ∧ pop (r+4) (some s)%2 = pop (r+4) (some z)%2

open Classical in
noncomputable def flag (r : Nat) (x : Word) (s : Spot) : Int := if Hit r x s then 1 else 0
noncomputable def score (r : Nat) (x y : Word) (s : Spot) := flag r x s - flag r y s

theorem hitMid {r u} (hr : 2≤r) (g : Tag r u) (a b v x) :
 Hit r x (mid r u a b v) ↔ b = (a ^^ x (cut (r+1) u)) := by
 constructor
 · rintro ⟨_,_,_,_,q,_⟩
   obtain ⟨h,i,j⟩ := decode hr q
   rw [j,←i,←h]
 · rintro rfl
   exact ⟨u,a,v,g,.refl _,rfl⟩

theorem price {r u} (hr : 2≤r) (g : Tag r u) (a v w) (x y : Word) :
 score r x y (mid r u a (a ^^ x (cut (r+1) u)) v) -
 score r x y (mid r u a (a ^^ y (cut (r+1) u)) w) =
 ↑(fee (x (cut (r+1) u)) (y (cut (r+1) u))) := by
 simp only [score,flag,hitMid hr g,fee]
 cases a <;> cases x (cut (r+1) u) <;> cases y (cut (r+1) u) <;> decide

theorem dual {r} (hr : 2≤r) (x y : Word) {s z m c}
 (p : Plan c (r+4) (some s) (some z) m) :
 score r x y s - score r x y z ≤ (m : Int) := by
 have h := (parity p).1
 by_cases hm : m=0
 · subst m
   have e := zeroBall p _ (Nat.le_refl _)
   have both (w) : Hit r w s ↔ Hit r w z := by
     constructor
     · rintro ⟨u,a,v,g,i,j⟩
       exact ⟨u,a,v,g,List.Perm.trans (List.Perm.symm e) i,by dsimp at *; omega⟩
     · rintro ⟨u,a,v,g,i,j⟩
       exact ⟨u,a,v,g,List.Perm.trans e i,by dsimp at *; omega⟩
   have he (w) : flag r w s = flag r w z := by
     unfold flag
     by_cases ha : Hit r w s
     · rw [if_pos ha,if_pos ((both w).mp ha)]
     · rw [if_neg ha,if_neg (mt (both w).mpr ha)]
   rw [score,score,he x,he y]; omega
 have both (w f) (hs : Hit r w s) (hz : Hit r f z) : 2 ≤ m := by
   obtain ⟨u,a,v,g,_,j⟩ := hs
   obtain ⟨b,d,k,o,_,l⟩ := hz
   have := midParity hr g o a (a ^^ w (cut (r+1) u)) d (d ^^ f (cut (r+1) b)) v k
   omega
 unfold score flag
 split <;> split <;> split <;> split <;> first | omega | have := both x y (by assumption) (by assumption); omega

def Cost (c : Bool) (k : Nat) (s z : Spot) := Plan c k (some s) (some z)
def total (f : Spot → Int) (l : List Spot) := (l.map f).sum

theorem totalPerm {a b : List Spot} (f) (p : a.Perm b) : total f a = total f b := by
 induction p with
 | nil => rfl
 | cons a _ ih => simp [total] at *; omega
 | swap => simp [total]; omega
 | trans _ _ a b => exact a.trans b

theorem lower {r} (hr : 2≤r) (x y) {a b m c}
 (p : Match (Cost c (r+4)) a b m) :
 total (score r x y) a - total (score r x y) b ≤ (m:Int) := by
 obtain ⟨_,q,z⟩ := p
 rw [totalPerm _ q]
 clear q
 induction z with
 | nil => simp [total]
 | cons first _ ih =>
   have := dual hr x y first
   simp only [total,List.map_cons,List.sum_cons] at *
   omega
end HC
