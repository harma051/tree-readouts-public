import SpectralCost
namespace Distance.Piece
open Tree

variable {P Q R S : Piece} {c D n N M x y : Nat}

theorem Visible.reverse (h : P.Visible Q) : Q.Visible P := by
  obtain ⟨i,a,v,f⟩ := h
  refine ⟨i,-a,by omega,?_⟩
  intro t
  obtain ⟨d,u,w,g,⟨k,hk⟩,p,q⟩ := f t
  refine ⟨d,w,u,g,⟨-k,?_⟩,q,p⟩
  rw [Int.mul_neg, ← Int.neg_add, Int.mul_neg]
  omega

theorem Visible.common (h : P.Visible Q) (s : R.Feeds) :
    (P.mix R 2).Visible (Q.mix R 2) := by
  obtain ⟨i,a,v,f⟩ := h
  refine ⟨i,a,v,?_⟩
  intro t
  obtain ⟨d,u,w,g,l,p,q⟩ := f t
  obtain ⟨e,r,o,b⟩ := s t
  have z := b.scale d
  rw [Int.mul_comm d e] at z
  refine ⟨_,_,_,o.prod g,?_,(p.scale e).sum z,(q.scale e).sum z⟩
  rw [show e*u+d*r-(e*w+d*r)=e*(u-w) by rw [Int.mul_sub]; omega]
  exact l.scale o

theorem Built.sizes (h : Built D c n N P Q) :
    P.nodes.length = N ∧ Q.nodes.length = N := by
  induction h with
  | base a b _ _ => exact ⟨a,b⟩
  | turn _ e => exact e.symm
  | extra _ _ e => simp [mix,e.1,e.2]
  | lift _ _ e => simp [stemSize,e.1,e.2]
  | step _ _ _ a b =>
    simp only [rectangle,box,plant,mix,List.length_append,List.length_cons,
      List.length_map,stemSize,a.1,a.2,b.1,b.2,joinSize]
    omega

/-- Below the budget, every possible arrangement has a nonzero lead. -/
theorem Built.bound (h : Built D c n N P Q) :
    stageOrder D n ≤ N ∧ (N < stageOrder D n + c*2^n → P.Visible Q) := by
  induction h with
  | base _ _ a b =>
    simp only [stageOrder,Nat.pow_zero,Nat.mul_one]
    exact ⟨a,fun f => b.resolve_right (Nat.not_le.mpr f)⟩
  | turn _ e => exact ⟨e.1, fun h => (e.2 h).reverse⟩
  | extra _ s e => exact ⟨by omega,fun k => (e.2 (by omega)).common s⟩
  | lift z _ e =>
    refine ⟨by omega,?_⟩
    intro k
    obtain ⟨i,a,v,f⟩ := e.2 (by omega)
    exact ⟨_,_,v,f.stem z⟩
  | @step n N P Q M R S x y _ _ w e g =>
    rw [stageOrder,Nat.pow_succ,← Nat.mul_assoc]
    unfold joinSize
    refine ⟨by omega,?_⟩
    intro k
    obtain ⟨i,a,v,f⟩ := e.2 (by omega)
    obtain ⟨j,b,u,l⟩ := g.2 (by omega)
    have := Int.mul_ne_zero v u
    exact ⟨_,_,by omega,(f.stem x).mixed (l.stem y)⟩


/-- The last regrouping is closed by an edge. For the lower bound we
    only require matching traces. Even allowing isomorphic outputs
    and dropping the distance condition cannot lower this cost. -/
theorem closingBound (a : Built D c n N P Q) (b : Built D c n M R S)
    (w : 4-D ≤ x+y) (p : P.Sound) (q : Q.Sound) (s : R.Sound) (t : S.Sound)
    (same : ∀ k,
      (tree ((stemSound p x).forest (stemSound s y))
            ((stemSound q x).forest (stemSound t y))).trace k =
      (tree ((stemSound p x).forest (stemSound t y))
            ((stemSound q x).forest (stemSound s y))).trace k) :
    stageOrder D (n+1) + c*2^(n+1) ≤ joinSize N M x y := by
  apply Nat.le_of_not_gt
  rw [stageOrder,Nat.pow_succ,← Nat.mul_assoc]
  unfold joinSize
  intro bad
  have u := a.bound
  have v := b.bound
  obtain ⟨i,h,m,l⟩ := u.2 (by omega)
  obtain ⟨j,e,g,r⟩ := v.2 (by omega)
  have z := (mixedTrace (l.stem x) (r.stem y)
    (stemSound p x) (stemSound q x) (stemSound s y) (stemSound t y)
    ((stemSound p x).forest (stemSound s y)) ((stemSound q x).forest (stemSound t y))
    ((stemSound p x).forest (stemSound t y)) ((stemSound q x).forest (stemSound s y))).2
  dsimp only at z
  rw [same,Int.sub_self] at z
  exact Int.mul_ne_zero (Int.mul_ne_zero (by omega) m) g z.symm

/-- Require the stronger conclusion on the very same trees, including
    the degree cap, both color ties and nonisomorphism. -/
def Achieved (D c n K : Nat) :=
  ∃ (P Q R S : Piece) (N M x y : Nat) (p : P.Sound) (q : Q.Sound) (s : R.Sound) (t : S.Sound),
    Built D c n N P Q ∧ Built D c n M R S ∧ 4-D ≤ x+y ∧ K = joinSize N M x y ∧
    SilentAt D (n+1) K
      (tree ((stemSound p x).forest (stemSound s y)) ((stemSound q x).forest (stemSound t y)))
      (tree ((stemSound p x).forest (stemSound t y)) ((stemSound q x).forest (stemSound s y)))

/-- Exact minimum within the stated class for r = n+1 rounds.
    The default surcharge is 7 for D=3,5, 8 for D=4 and 11 for D=2. -/
theorem exchangeOptimum (D n : Nat) (lo : 2 ≤ D) (hi : D ≤ 5) :
    Achieved D (surcharge D) n (spectralSize D (n+1)) ∧
    ∀ K, Achieved D (surcharge D) n K → spectralSize D (n+1) ≤ K := by
  constructor
  · obtain ⟨_,⟨_,_,b,l⟩,_,_,a,r⟩ := stages lo hi n
    obtain ⟨x,y,_,u,v,f,h,g⟩ := minimalPorts lo hi n
    rw [←(nextSizes g n).2]
    exact ⟨_,_,_,_,_,_,x,y,a.left,a.right,b.left,b.right,r,l,by omega,rfl,fixedQuiet a b lo u v f h⟩
  · rintro _ ⟨_,_,_,_,_,_,_,_,p,q,s,t,a,b,w,rfl,_,_,_,_,_,_,_,same⟩
    exact closingBound a b w p q s t same

#print axioms Built.sizes
#print axioms Built.bound
#print axioms closingBound
#print axioms exchangeOptimum
end Distance.Piece
