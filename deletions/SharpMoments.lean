import ForcedWalks
namespace Distance.Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {r : Nat}

theorem onBoundary (hr : 1≤r) (h : T.nodes.length≤price r)
 (e : T.Same U r) (ne : ¬T.Isomorphic U) : T.nodes.length=price r := by
 cases r with
 | zero => omega
 | succ n => exact Nat.le_antisymm h (Nat.le_of_not_gt (fun g => ne (uniformBound g e)))

theorem powTwoNZ (n) : (2:Int)^n≠0 := by
 induction n with
 | zero => decide
 | succ n ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih (by decide)

/-- A single total closed-walk count completes r uniform distance rounds
    through the first ambiguous order. No shorter count can do this. -/
theorem oneMoment (hr : 1≤r) (h : T.nodes.length≤price r) (e : T.Same U r)
 (t : T.trace (cutoff r+cutoff r)=U.trace (cutoff r+cutoff r)) : T.Isomorphic U := by
 apply Classical.byContradiction
 intro ne
 have z : 0<cutoff r := by unfold cutoff; have := Nat.two_pow_pos r; omega
 have j : (↑(cutoff r+cutoff r) : Int)≠0 := by omega
 have c : (2:Int)^(2^r-1:Nat)≠0 := powTwoNZ _
 have g := Int.mul_ne_zero (Int.mul_ne_zero j c) c
 rcases (forcedWalks hr e ne (onBoundary hr h e ne)).2 with ⟨_,_,a⟩|⟨_,_,a⟩ <;>
   dsimp only at a <;> rw [t,Int.sub_self] at a <;> exact g a.symm

theorem momentBudget (r L : Nat) (hr : 1≤r) :
 (∀ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length≤price r →
   T.Same U r → (∀ i≤L, T.trace i=U.trace i) → T.Isomorphic U) ↔
 cutoff r+cutoff r≤L := by
 constructor
 · intro all
   apply Nat.le_of_not_gt
   intro small
   obtain ⟨V,W,T,U,h,_,p,b,_⟩ := lawWitness r hr
   exact b (all V W T U (Nat.le_of_eq h) p
     (fun i f => (forcedMoment hr p b h).1 i (Nat.lt_of_le_of_lt f small)))
 · exact fun low _ _ _ _ h p q => oneMoment hr h p (q _ low)

/-- This test compares two separate runs on the same trees. The first
    is uniform for r rounds. The second uses a diagonal prefix and k
    distance rounds. The least sufficient prefix is exact. -/
theorem localBudget (r k L : Nat) (hr : 1≤r) (hk : k≤r) :
 (∀ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length≤price r →
   T.Same U r → T.EqualAt U L k → T.Isomorphic U) ↔ cutoff (r-k)≤L := by
 constructor
 · intro all
   apply Nat.le_of_not_gt
   intro small
   obtain ⟨V,W,T,U,h,_,p,b,f⟩ := lawWitness r hr
   exact b (all V W T U (Nat.le_of_eq h) p ((f.1 L k).mpr ⟨hk,small⟩))
 · intro low V W T U h p q
   apply Classical.byContradiction
   intro ne
   have f := forcedWalks hr p ne (onBoundary hr h p ne)
   exact Nat.not_lt_of_ge low ((f.1 L k).mp q).2

/-- At the full round budget a single degree-initialized run suffices. -/
def FromDegree (T : Tree V) (U : Tree W) : Nat → V → W → Prop
 | 0,x,y => T.deg x=U.deg y
 | k+1,x,y => FromDegree T U k x y ∧ ∃ m : Match V W, ∀ v,
    T.d x v=U.d y (m.f v) ∧ FromDegree T U k v (m.f v)

theorem twoReturns (T : Tree V) (x) : T.walks x x 2=↑(T.deg x) := by
 have one (v) : T.walks x v 1=T.adj v x := by
   rw [walks]
   simpa only [total,Int.mul_comm] using T.unitColumn x (T.adj v)
 rw [walks,deg]
 generalize T.nodes=l
 induction l with
 | nil => rfl
 | cons v l ih =>
   rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.count_cons,one]
   by_cases a : T.d x v=1 <;> simp [adj,T.sym v x,a,Int.add_comm]

theorem degreeRC {x : V} {y : W} (h : T.FromDegree U r x y) : T.RC U 2 r x y := by
 induction r generalizing x y with
 | zero =>
   intro i t
   by_cases s : i≤1
   · exact trivialPrefix (T:=T) (U:=U) (x:=x) (y:=y) i s
   change T.deg x=U.deg y at h
   rw [show i=2 by omega,twoReturns,twoReturns,h]
 | succ k ih =>
   obtain ⟨a,m,p⟩ := h
   exact ⟨ih a,m,fun v => ⟨(p v).1,ih (p v).2⟩⟩

theorem degreeSuffices (hr : 1≤r) (h : T.nodes.length≤price r)
 (m : Match V W) (e : ∀ v, T.FromDegree U r v (m.f v)) : T.Isomorphic U := by
 have q : T.EqualAt U 2 r := ⟨m,fun v => degreeRC (e v)⟩
 exact (localBudget r r 2 hr (Nat.le_refl _)).mpr (by rw [Nat.sub_self]; decide)
   V W T U h ⟨m,fun v => (degreeRC (e v)).strip⟩ q

#print axioms oneMoment
#print axioms momentBudget
#print axioms degreeSuffices
end Distance.Tree
