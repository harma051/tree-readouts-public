import Ball
namespace HC
open T
abbrev O := Option Spot
def kids : O → List O
 | none => [none,none,none]
 | some s => fan s
def real : O → Nat
 | none => 0
 | some _ => 1
def pop : Nat → O → Nat
 | 0,x => real x
 | k+1,x => ((kids x).map (pop k)).sum

inductive Zip {A D : Type} [Zero D] [Add D] (R : A → A → D → Prop) : List A → List A → D → Prop where
 | nil : Zip R [] [] 0
 | cons {x y i xs ys m} : R x y i → Zip R xs ys m → Zip R (x::xs) (y::ys) (i+m)

def Match {A D : Type} [Zero D] [Add D] (R : A → A → D → Prop) (xs ys : List A) (m : D) :=
 ∃ zs, List.Perm ys zs ∧ Zip R xs zs m

/-- Depth-k plan with m final discrepancies. Clean prohibits earlier gaps.
Three slots, with absent children padded out by blanks. -/
def Plan (clean : Bool) : Nat → O → O → Nat → Prop
 | 0,x,y,m => m = if real x = real y then 0 else 1
 | k+1,x,y,m => (clean = true → real x = real y) ∧
     Match (Plan clean k) (kids x) (kids y) m

theorem diagonal (c : Bool) (k : Nat) (x : O) : Plan c k x x 0 := by
 induction k generalizing x with
 | zero => simp [Plan]
 | succ k ih =>
   refine ⟨fun _ => rfl, kids x,.refl _,?_⟩
   generalize kids x = xs
   induction xs with
   | nil => exact .nil
   | cons a xs is => exact Zip.cons (ih a) is

theorem sumPerm {xs ys : List Nat} (p : xs.Perm ys) : xs.sum=ys.sum := by
 induction p with
 | nil => rfl
 | cons a _ ih => simp [ih]
 | swap => simp; omega
 | trans _ _ a b => exact a.trans b

theorem parity {c k x y m} (p : Plan c k x y m) :
 (pop k x + pop k y)%2 = m%2 ∧ pop k x ≤ pop k y + m ∧ pop k y ≤ pop k x + m := by
 induction k generalizing x y m with
 | zero => cases x <;> cases y <;> simp [Plan,pop,real] at * <;> omega
 | succ k ih =>
   obtain ⟨_,zs,perm,z⟩ := p
   simp only [pop,sumPerm (perm.map (pop k))]
   clear perm
   generalize kids x = xs at *
   induction z with
   | nil => simp
   | cons pair rest h =>
     have := ih pair
     simp only [List.map_cons,List.sum_cons]
     omega

@[simp] theorem blank (k : Nat) : pop k none = 0 := by
 induction k with
 | zero => rfl
 | succ k ih => simp [pop,kids,ih]

def live (x : O) := ∀ s, x=some s → s.l≠e ∨ s.r≠e ∨ s.u≠e
theorem goLive (x a b : T) : live (go x a b) := by
 cases x <;> simp [go,live]
theorem fanLive {s : Spot} {x} (h : x ∈ fan s) : live x := by
 simp only [fan,List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl <;> apply goLive

theorem positive (k : Nat) (s : Spot) (h : live (some s)) : 0 < pop k (some s) := by
 induction k generalizing s with
 | zero => exact Nat.zero_lt_one
 | succ k ih =>
   have aux (a b c : T) (ne : a≠e) : 0<pop k (go a b c) := by
     have z := goLive a b c
     cases a with
     | e => contradiction
     | n u v => exact ih _ z
   simp only [pop,kids,fan,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
   rcases h s rfl with u|u|u
   · have := aux _ s.r s.u u; omega
   · have := aux _ s.l s.u u; omega
   · have := aux _ s.l s.r u; omega

theorem zeroRoot {c k x y} (p : Plan c k x y 0) (u : live x) (v : live y) :
 real x = real y := by
 have := parity p
 cases x <;> cases y
 · rfl
 · have := positive k _ v; simp only [blank] at *; omega
 · have := positive k _ u; simp only [blank] at *; omega
 · rfl

theorem zipMap {A B : Type} {R : A → A → Nat → Prop} {xs ys}
 (f : A → B) (z : Zip R xs ys 0)
 (h : ∀ x ∈ xs, ∀ y ∈ ys, R x y 0 → f x=f y) : xs.map f = ys.map f := by
 generalize eq : 0 = n at z
 induction z with
 | nil => rfl
 | @cons a b i x y j p q ih =>
   obtain rfl : i=0 := by omega
   obtain rfl : j=0 := by omega
   rw [List.map_cons,List.map_cons,h a (by simp) b (by simp) p, ih]
   · intros x hx y hy; apply h x (by simp [hx]) y (by simp [hy])
   · rfl

theorem zeroBall {c k s z} (p : Plan c k (some s) (some z) 0)
 (m : Nat) (le : m ≤ k) : eqB m s z := by
 induction k generalizing s z m with
 | zero =>
   obtain rfl : m=0 := by omega
   exact .refl _
 | succ k ih =>
   obtain ⟨_,ys,perm,q⟩ := p
   change (fan z).Perm ys at perm
   change Zip _ (fan s) ys 0 at q
   suffices step : ∀ j ≤ k+1, ∀ x ∈ fan s, ∀ y ∈ fan z, Plan c k x y 0 →
         cut j (front x) = cut j (front y) by
     unfold eqB
     rw [←fanBall,←fanBall,zipMap _ q (fun x hx y hy => step m le x hx y (perm.symm.subset hy))]
     exact (perm.map _).symm
   intro j
   induction j with
   | zero => intros; rfl
   | succ j prev =>
     intro le x hx y hy plan
     have now : eqB j s z := by
       unfold eqB
       rw [←fanBall,←fanBall,zipMap _ q (fun a ha b hb => prev (by omega) a ha b (perm.symm.subset hb))]
       exact (perm.map _).symm
     have rr := zeroRoot plan (fanLive hx) (fanLive hy)
     cases x <;> cases y <;> try contradiction
     · rfl
     rename_i u v
     have back : cut j u.u=cut j v.u := by
       obtain ⟨a,b,l,h⟩ := recover j hx
       obtain ⟨d,f,r,g⟩ := recover j hy
       have ne := triple (l.symm.trans (List.Perm.trans now r)) (prev (by omega) _ hx _ hy plan)
       rw [h _ rfl,g _ rfl]
       cases j with
       | zero => rfl
       | succ j =>
         simp only [cut]
         rcases ji ne with ⟨e1,e2⟩|⟨e1,e2⟩
         · rw [shrink e1 (Nat.le_succ j),shrink e2 (Nat.le_succ j)]
         · rw [shrink e1 (Nat.le_succ j),shrink e2 (Nat.le_succ j),flip]
     exact lastTwo (ih plan j (by omega)) back
end HC
