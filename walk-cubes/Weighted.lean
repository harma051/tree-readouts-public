import Tags
namespace HC

/-- The scalar laws needed for transport. For real prices p, set
unit n = n * p 0. Prices are indexed by steps remaining. -/
structure Schedule (D : Type) [Zero D] [Add D] [LE D] where
 p : Nat → D
 unit : Nat → D
 empty : unit 0 = 0
 single : unit 1 = p 0
 combine : ∀ a b, unit (a+b) = unit a + unit b
 monotone : ∀ {a b}, a≤b → unit a ≤ unit b
 free : ∀ a : D, 0+a = a
 refl : ∀ a : D, a≤a
 trans : ∀ {a b c : D}, a≤b → b≤c → a≤c
 add : ∀ {a b c d : D}, a≤b → c≤d → a+c ≤ b+d
 nonneg : ∀ k, 0 ≤ p k

def natural (p : Nat → Nat) : Schedule Nat where
 p := p
 unit n := p 0*n
 empty := by simp
 single := by simp
 combine := Nat.mul_add _
 monotone := Nat.mul_le_mul_left _
 free := Nat.zero_add
 refl := Nat.le_refl
 trans := Nat.le_trans
 add := Nat.add_le_add
 nonneg _ := Nat.zero_le _

variable {D : Type} [Zero D] [Add D] [LE D] (s : Schedule D)

def Priced : Nat → O → O → D → Prop
 | 0,x,y,m => m = if real x = real y then 0 else s.p 0
 | k+1,x,y,m => ∃ q, Match (Priced k) (kids x) (kids y) q ∧
     m = (if real x = real y then 0 else s.p (k+1)) + q

def Paid (k : Nat) (a b : Spot) := Priced s k (some a) (some b)
def Optimal (k : Nat) (a b : List Spot) (m : D) :=
 Match (Paid s k) a b m ∧ ∀ j, Match (Paid s k) a b j → m≤j

theorem liftMatch {α : Type} {F : α → α → Nat → Prop} {G : α → α → D → Prop} {a b m}
 (h : ∀ {x y i}, F x y i → G x y (s.unit i)) (q : Match F a b m) :
 Match G a b (s.unit m) := by
 obtain ⟨_,t,z⟩ := q
 refine ⟨_,t,?_⟩
 clear t
 induction z with
 | nil => rw [s.empty]; exact .nil
 | cons a _ ih => rw [s.combine]; exact .cons (h a) ih

theorem dropMatch {α : Type} {F : α → α → D → Prop} {G : α → α → Nat → Prop} {a b m}
 (h : ∀ {x y i}, F x y i → ∃ j, G x y j ∧ s.unit j ≤ i) (q : Match F a b m) :
 ∃ j, Match G a b j ∧ s.unit j ≤ m := by
 obtain ⟨v,t,z⟩ := q
 suffices ∃ j, Zip G a v j ∧ s.unit j ≤ m from by
   obtain ⟨_,z',l⟩ := this
   exact ⟨_,⟨_,t,z'⟩,l⟩
 clear t
 induction z with
 | nil => exact ⟨0,.nil,by rw [s.empty]; exact s.refl _⟩
 | cons a _ ih =>
   obtain ⟨_,p,hp⟩ := h a
   obtain ⟨_,r,hr⟩ := ih
   exact ⟨_,.cons p r,by rw [s.combine]; exact s.add hp hr⟩

theorem charge {k x y i} (h : Plan true k x y i) :
 Priced s k x y (s.unit i) := by
 induction k generalizing x y i with
 | zero => simp only [Plan] at h; rw [Priced,h]; split <;> simp [s.empty,s.single]
 | succ k ih =>
   obtain ⟨u,q⟩ := h
   exact ⟨_,liftMatch s (@ih) q,by rw [if_pos (u rfl),s.free]⟩

theorem floorCost {k x y i} (h : Priced s k x y i) :
 ∃ j, Plan false k x y j ∧ s.unit j ≤ i := by
 induction k generalizing x y i with
 | zero =>
   rw [Priced] at h
   refine ⟨_,by rw [Plan],?_⟩
   rw [h]; split <;> simp only [s.empty,s.single] <;> exact s.refl _
 | succ k ih =>
   obtain ⟨q,z,rfl⟩ := h
   obtain ⟨_,m,l⟩ := dropMatch s (@ih) z
   refine ⟨_,⟨by simp,m⟩,?_⟩
   rw [←s.free (s.unit _)]
   exact s.add (by split; exact s.refl _; exact s.nonneg _) l

theorem optimum {r us} (hr : 2≤r) (tags : ∀ u ∈ us, Tag r u) (x y : Word) :
 let a := vertices r us x
 let b := vertices r us y
 (∀ k<r+4, Optimal s k a b 0) ∧
 Optimal s (r+4) a b (s.unit (4 * ham r x y us)) := by
 obtain ⟨_,early,now,lo⟩ := cube hr tags x y
 refine ⟨fun k l => ⟨?_,?_⟩,⟨?_,?_⟩⟩
 · rw [←s.empty]
   exact liftMatch s (fun q => charge s q) (early k l)
 · intro j q
   obtain ⟨i,_,t⟩ := dropMatch s (G:=Cost false k) (fun a => floorCost s a) q
   rw [←s.empty]
   exact s.trans (s.monotone (Nat.zero_le i)) t
 · exact liftMatch s (fun q => charge s q) now
 · intro j q
   obtain ⟨i,z,t⟩ := dropMatch s (G:=Cost false (r+4)) (fun a => floorCost s a) q
   exact s.trans (s.monotone (lo false i z)) t
end HC
