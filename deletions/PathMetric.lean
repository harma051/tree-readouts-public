import Positions
import Geometry
namespace Deletion.Play
open Tree

def ht : (t : Tree) → Pos t → Nat
 | nil,p => nomatch p
 | node _ _,none => 0
 | node a _,some (.inl p) => ht a p + 1
 | node _ b,some (.inr p) => ht b p + 1

def dist : (t : Tree) → Pos t → Pos t → Nat
 | nil,p,_ => nomatch p
 | node _ _,none,none => 0
 | node a _,none,some (.inl q) => ht a q + 1
 | node _ b,none,some (.inr q) => ht b q + 1
 | node a _,some (.inl p),none => ht a p + 1
 | node _ b,some (.inr p),none => ht b p + 1
 | node a _,some (.inl p),some (.inl q) => dist a p q
 | node _ b,some (.inr p),some (.inr q) => dist b p q
 | node a b,some (.inl p),some (.inr q) => ht a p + ht b q + 2
 | node a b,some (.inr p),some (.inl q) => ht b p + ht a q + 2

theorem symmetric (t p q) : dist t p q=dist t q p := by
 induction t with
 | nil => exact nomatch p
 | node a b l r =>
   rcases p with _|(_|_) <;> rcases q with _|(_|_) <;>
     simp only [dist] <;> first | apply l | apply r | omega

theorem distZero (t p q) : dist t p q=0 ↔ p=q := by
 induction t with
 | nil => exact nomatch p
 | node a b l r =>
   rcases p with _|(_|_) <;> rcases q with _|(_|_) <;> simp [dist,Pos,l,r]

theorem aboveRoot (t) (p : Pos t) :
 ∃ z : Pos t, ht t z=0 ∧ ∀ q, dist t z q=ht t q := by
 cases t with
 | nil => exact nomatch p
 | node a b => exact ⟨none,rfl,by rintro (_|(_|_)) <;> rfl⟩

theorem fromRoot {t p} (e : ht t p=0) (q) : dist t p q=ht t q := by
 obtain ⟨z,_,h⟩ := aboveRoot t p
 obtain rfl := (distZero t z p).mp ((h _).trans e)
 exact h _

theorem heightBound (t p q) :
 dist t p q≤ht t p+ht t q ∧ ht t p≤dist t p q+ht t q := by
 induction t with
 | nil => exact nomatch p
 | node a b l r =>
   rcases p with _|(p|p) <;> rcases q with _|(q|q) <;> simp only [dist,ht]
   all_goals first | omega | (have := l p q; omega) | (have := r p q; omega)

theorem triangle (t p q s) : dist t p s ≤ dist t p q+dist t q s := by
 induction t with
 | nil => exact nomatch p
 | node a b l r =>
   rcases p with _|(p|p) <;> rcases q with _|(q|q) <;> rcases s with _|(s|s) <;>
     simp only [dist] <;> try first | apply l | apply r | omega
   all_goals try have := heightBound _ p s
   all_goals try have := heightBound _ p q
   all_goals try have := heightBound _ s q; rw [symmetric _ s q] at this
   all_goals omega

theorem goes (t p q) (e : p≠q) : ∃ s, dist t p s=1 ∧ dist t s q+1=dist t p q := by
 induction t with
 | nil => exact nomatch p
 | node a b l r =>
   have down {t} (f : ∀ (p q : Pos t), p≠q → ∃ s, dist t p s=1 ∧ dist t s q+1=dist t p q)
     (p) (h : ht t p≠0) : ∃ v, dist t p v=1 ∧ ht t v+1=ht t p := by
     obtain ⟨z,u,k⟩ := aboveRoot t p
     obtain ⟨v,w,g⟩ := f p z (by intro j; rw [j,u] at h; contradiction)
     rw [symmetric _ v z,symmetric _ p z,k,k] at g
     exact ⟨v,w,g⟩
   rcases p with _|(p|p) <;> rcases q with _|(q|q)
   · exact False.elim (e rfl)
   · obtain ⟨z,h,k⟩ := aboveRoot a q
     exact ⟨some (.inl z),by simp [dist,h,k]⟩
   · obtain ⟨z,h,k⟩ := aboveRoot b q
     exact ⟨some (.inr z),by simp [dist,h,k]⟩
   · by_cases h : ht a p=0
     · exact ⟨none,by simp [dist,h]⟩
     obtain ⟨z,u,k⟩ := down l p h
     exact ⟨some (.inl z),u,by simp only [dist]; omega⟩
   · obtain ⟨z,u,k⟩ := l p q (by intro w; subst q; contradiction)
     exact ⟨some (.inl z),u,k⟩
   · by_cases h : ht a p=0
     · exact ⟨none,by simp only [dist]; omega⟩
     obtain ⟨z,u,k⟩ := down l p h
     exact ⟨some (.inl z),u,by simp only [dist]; omega⟩
   · by_cases h : ht b p=0
     · exact ⟨none,by simp [dist,h]⟩
     obtain ⟨z,u,k⟩ := down r p h
     exact ⟨some (.inr z),u,by simp only [dist]; omega⟩
   · by_cases h : ht b p=0
     · exact ⟨none,by simp only [dist]; omega⟩
     obtain ⟨z,u,k⟩ := down r p h
     exact ⟨some (.inr z),u,by simp only [dist]; omega⟩
   · obtain ⟨z,u,k⟩ := r p q (by intro w; subst q; contradiction)
     exact ⟨some (.inr z),u,k⟩

def ForkLaw (t) := ∀ x y u v, dist t x u=1 → dist t x v=1 → u≠v →
 dist t u y=dist t x y+1 ∨ dist t v y=dist t x y+1

theorem splitHeight {t} (h : ForkLaw t) {x u v} (l : dist t x u=1) (r : dist t x v=1) (e : u≠v) :
 ht t u=ht t x+1 ∨ ht t v=ht t x+1 := by
 obtain ⟨z,_,p⟩ := aboveRoot t x
 have a := h _ z _ _ l r e
 rw [symmetric t u z,symmetric t x z,symmetric t v z,p,p,p] at a; exact a

theorem treeLaw (t) : ForkLaw t := by
 induction t with
 | nil => intro x; exact nomatch x
 | node a b l r =>
   intro x y u v p q h
   rcases x with _|(x|x) <;> rcases u with _|(u|u) <;> rcases v with _|(v|v) <;>
     simp [dist,Pos] at p q h <;> try omega
   all_goals first
   | exact False.elim (h ((distZero _ u v).mp ((fromRoot p _).trans q)))
   | skip
   all_goals rcases y with _|(y|y) <;> simp only [dist]
   all_goals first
   | omega
   | exact l _ _ _ _ p q h
   | exact r _ _ _ _ p q h
   | (have := splitHeight l p q h; omega)
   | (have := splitHeight r p q h; omega)
   | (rw [fromRoot p y]; omega)
   | (rw [fromRoot q y]; omega)
   | (rw [fromRoot p v] at q; omega)
   | (rw [fromRoot q u] at p; omega)

end Deletion.Play
