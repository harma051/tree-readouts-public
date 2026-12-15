import Weighted
namespace HC

def encode (r : Nat) : List T → List Bool → Word
 | a::as, b::bs => fun i => if i=cut (r+1) a then b else encode r as bs i
 | _,_ => fun _ => false

def hamming : List Bool → List Bool → Nat
 | a::as,b::bs => (if a=b then 0 else 1) + hamming as bs
 | _,_ => 0

theorem hamAgree {r us} {x y v w : Word} (s : ∀ u ∈ us, x (cut (r+1) u) = v (cut (r+1) u))
 (t : ∀ u ∈ us, y (cut (r+1) u) = w (cut (r+1) u)) :
 ham r x y us = ham r v w us := by
 induction us with
 | nil => rfl
 | cons u us ih =>
   rw [ham,ham,s u (by simp),t u (by simp),ih (fun a h => s a (by simp [h])) (fun a h => t a (by simp [h]))]

theorem actual {r us} (h : Unique (r+1) us) {x y : List Bool}
 (hx : x.length=us.length) (hy : y.length=us.length) :
 ham r (encode r us x) (encode r us y) us = hamming x y := by
 induction us generalizing x y with
 | nil => cases x <;> cases y <;> simp_all [ham,hamming]
 | cons u us ih =>
   cases x <;> cases y <;> simp only [List.length_cons,List.length_nil,Nat.succ.injEq] at hx hy <;> try contradiction
   rename_i a x b y
   have g := List.pairwise_cons.mp h
   rw [ham,hamming,←ih g.2 hx hy]
   have aux (a : Bool) (x : List Bool) (v) (p : v ∈ us) :
      encode r (u::us) (a::x) (cut (r+1) v) = encode r us x (cut (r+1) v) := by
     simp only [encode,if_neg (Ne.symm (g.1 v p))]
   rw [hamAgree (aux a x) (aux b y)]
   simp [encode]

def graph (r d : Nat) (x : List Bool) :=
 let us := (bank r).take d
 vertices r us (encode r us x)

/-- Any sufficiently large tag bank, any two words, any nonnegative
layer prices in any scalar system satisfying Schedule. The same permutation preserves both infinite sequences. -/
theorem result {D : Type} [Zero D] [Add D] [LE D] {d r : Nat} (hr : 2≤r) (capacity : d≤(bank r).length)
 (x y : List Bool) (hx : x.length=d) (hy : y.length=d) (p : Schedule D) :
 let a := graph r d x
 let b := graph r d y
 (a.map profile).Perm (b.map profile) ∧
 (∀ k<r+4, Optimal p k a b 0) ∧
 Optimal p (r+4) a b (p.unit (4 * hamming x y)) := by
 obtain ⟨l,h,v⟩ := selectTags capacity
 rw [←actual h (hx.trans l.symm) (hy.trans l.symm)]
 exact ⟨(cube hr v _ _).1,optimum p hr v _ _⟩
#print axioms available
#print axioms triangular
#print axioms cube
#print axioms result
end HC
