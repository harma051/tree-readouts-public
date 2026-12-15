import Reconstruction
namespace Distance
noncomputable section
open Classical
variable {V W : Type}

theorem permSum {l r : List Int} (e : l.Perm r) : l.sum=r.sum := by
 induction e with
 | nil => rfl
 | cons _ _ ih => simp only [List.sum_cons,ih]
 | swap => simp only [List.sum_cons]; omega
 | trans _ _ u v => exact u.trans v

theorem sums (l : List V) (f : V → Int) (h : ∀ i, 0≤f i) :
 0≤(l.map f).sum ∧ (0<(l.map f).sum ↔ ∃ i∈l, 0<f i) := by
 induction l with
 | nil => simp
 | cons a l ih =>
   rw [List.map_cons,List.sum_cons]
   have := h a
   rw [show (∃ i∈a::l, 0<f i) ↔ 0<f a ∨ ∃ i∈l, 0<f i by simp,←ih.2]
   omega

namespace Tree
variable (T : Tree V) (U : Tree W)

def adj (p q : V) : Int := if T.d p q=1 then 1 else 0

/-- Column of the k-th power of adjacency starting from a unit signal at p. -/
def walks (p : V) : V → Nat → Int
 | q,0 => if T.d p q=0 then 1 else 0
 | q,k+1 => (T.nodes.map (fun v => T.adj q v * walks p v k)).sum

theorem reach (k : Nat) (p q) :
 0≤T.walks p q k ∧ (0<T.walks p q k → T.d p q≤k) ∧ (T.d p q=k → 0<T.walks p q k) := by
 induction k generalizing q with
 | zero => rw [walks]; split <;> omega
 | succ k ih =>
   have e (v) : 0≤T.adj q v*T.walks p v k := by
     have := (ih v).1
     unfold adj; split <;> simp_all only [Int.one_mul,Int.zero_mul] <;> omega
   have r := sums T.nodes _ e
   rw [walks]
   refine ⟨r.1,?_,?_⟩
   · intro h
     obtain ⟨v,_,u⟩ := r.2.mp h
     have := (ih v).2.1
     have t := T.tri p v q
     rw [T.sym v q] at t
     unfold adj at u; split at u <;> simp only [Int.zero_mul,Int.one_mul] at u <;> omega
   · intro h
     obtain ⟨v,a,b⟩ := T.step q p (by intro w; have := (T.zero p q).mpr w.symm; omega)
     rw [T.sym q p,T.sym v p] at b
     apply r.2.mpr
     exact ⟨v,T.all v,by rw [adj,if_pos a,Int.one_mul]; exact (ih v).2.2 (by omega)⟩

def WC : Nat → V → W → Prop
 | 0,x,y => T.walks x x=U.walks y y
 | n+1,x,y => WC n x y ∧ ∃ m : Match V W, m.f x=y ∧ ∀ z,
      T.walks x z=U.walks y (m.f z) ∧ WC n z (m.f z)

def WalkSame (n : Nat) := ∃ m : Match V W, ∀ x, T.WC U n x (m.f x)

variable {T U} {n : Nat} {x p : V} {y q : W}

theorem lengthEq (e : T.walks x p=U.walks y q) : T.d x p=U.d y q := by
 have a := (T.reach _ x p).2.2 rfl
 have b := (U.reach _ y q).2.2 rfl
 rw [e] at a
 rw [←e] at b
 exact Nat.le_antisymm ((T.reach _ _ _).2.1 b) ((U.reach _ _ _).2.1 a)

theorem distanceOf (e : T.WC U n x y) : T.Color U n x y := by
 induction n generalizing x y with
 | zero => trivial
 | succ n ih =>
   obtain ⟨a,m,_,b⟩ := e
   exact ⟨ih a,m,fun z => ⟨lengthEq (b z).1,ih (b z).2⟩⟩

theorem forget (c : T.WalkSame U n) : T.Same U n := by
 obtain ⟨m,e⟩ := c
 exact ⟨m,fun x => distanceOf (e x)⟩

theorem upper (h : T.nodes.length≤2^n) (c : T.WalkSame U (n+2)) : T.Isomorphic U :=
 reconstruct h (forget c)

theorem invariantAt (m : Match V W) (f : ∀ x z, T.d x z=1 ↔ U.d (m.f x) (m.f z)=1)
 (n) : ∀ x, T.WC U n x (m.f x) := by
 have w (i j) : T.walks i j=U.walks (m.f i) (m.f j) := by
   funext k
   induction k generalizing j with
   | zero =>
     have a : m.f i=m.f j ↔ i=j := by
       refine ⟨fun h => ?_,fun h => congrArg _ h⟩
       have := congrArg m.g h
       rwa [m.left,m.left] at this
     simp only [walks,T.zero,U.zero,a]
   | succ k ih =>
     rw [walks,walks]
     apply permSum
     have s := m.maps T.once U.once (fun x => iff_of_true (T.all _) (U.all _))
     apply List.Perm.trans _ (s.map _)
     rw [List.map_map]
     apply List.Perm.of_eq
     apply List.map_congr_left
     intro v _
     simp only [Function.comp_apply,ih,adj,f]
 induction n with
 | zero => exact fun x => w x x
 | succ n ih => exact fun x => ⟨ih x,m,rfl,fun z => ⟨w x z,ih z⟩⟩

theorem invariant (e : T.Isomorphic U) (n) : T.WalkSame U n := by
 obtain ⟨m,f⟩ := e
 exact ⟨m,invariantAt m f n⟩

#print axioms upper
#print axioms invariant
end Tree
end
end Distance
