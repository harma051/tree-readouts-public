import TreeReadout
/- Binary trees with a score on every vertex. A nonempty tree has one root
and at most two child trees, with a fresh edge to each nonempty child.
No vertex sharing. Input labels are erased by ones before counting walks. -/
namespace WalkTree
open TreeReadout

inductive T where
  | empty
  | node (a : Nat) (l r : T)
open T

def root : T → Nat
  | empty => 0
  | node a _ _ => a

def ones : T → T
  | empty => empty
  | node _ l r => node 1 (ones l) (ones r)

def vals : T → Scores
  | empty => []
  | node a l r => [a] ++ vals l ++ vals r

def tick (p : Nat) : T → T
  | empty => empty
  | node a l r => node (p + root l + root r) (tick a l) (tick a r)

def walk (g : T) : Nat → T
  | 0 => ones g
  | k+1 => tick 0 (walk g k)

def scores (g : T) (n : Nat) := vals (walk g n)

/-- Pointwise scalar statistic on two states indexed by the same tree. -/
abbrev Stat := Nat → Nat → Nat
def agg (f : Stat) : T → T → Nat
  | node a l r, node b u v => f a b + agg f l u + agg f r v
  | _,_ => 0

theorem sumAppend (x y : Scores) : (x ++ y).sum = x.sum + y.sum := by
  induction x <;> simp_all [Nat.add_assoc]

def mark (z : Nat) (a _ : Nat) := if a = z then 1 else 0

theorem counts (z : Nat) (x : T) : (vals x).count z = agg (mark z) x x := by
  induction x <;> simp_all [vals,agg,mark,List.count_cons] <;> omega

theorem total (x : T) : agg (· * ·) (ones x) x = (vals x).sum := by
  induction x <;> simp_all [vals,agg,sumAppend,Nat.add_assoc,ones]

theorem tick_shape (p : Nat) (x : T) : ones (tick p x) = ones x := by
  induction x generalizing p <;> simp_all [tick,ones]

theorem walk_shape (x : T) (k : Nat) : ones (walk x k) = ones x := by
  induction k with
  | zero =>
    rw [walk]
    induction x <;> simp_all [ones]
  | succ k ih => rw [walk,tick_shape,ih]

/-- Edge reversal. The two terms involving the parent account for the boundary. -/
theorem flux (x y : T) (p q : Nat) (h : ones x = ones y) :
    agg (· * ·) (tick p x) y + q * root x =
      agg (· * ·) x (tick q y) + p * root y := by
  induction x generalizing y p q with
  | empty => cases y <;> simp_all [ones,agg,tick,root]
  | node a l r il ir =>
    cases y with
    | empty => simp [ones] at h
    | node b u v =>
      simp only [ones,T.node.injEq] at h
      have h1 := il u a b h.2.1
      have h2 := ir v a b h.2.2
      simp only [tick,agg,root,Nat.mul_add,Nat.add_mul,Nat.mul_comm] at h1 h2 ⊢
      omega

theorem split (x : T) (p q : Nat) :
    (scores x (p+q)).sum = agg (· * ·) (walk x p) (walk x q) := by
  induction p generalizing q with
  | zero =>
    simp only [Nat.zero_add,walk,scores]
    exact (by simpa only [walk_shape] using (total (walk x q)).symm)
  | succ p ih =>
    have eq := flux (walk x p) (walk x q) 0 0 (by rw [walk_shape,walk_shape])
    rw [show p+1+q = p+(q+1) by omega, ih,walk,walk]
    simpa using eq.symm

/-- A nonempty path listed from the port outwards. -/
inductive Wire where
  | tip (a : Nat)
  | more (a : Nat) (xs : Wire)
open Wire

def first : Wire → Nat
  | tip a | more a _ => a

def last : Wire → Nat
  | tip a => a
  | more _ xs => last xs

def shift (p q : Nat) : Wire → Wire
  | tip _ => tip (p+q)
  | more a xs => more (p + first xs) (shift a q xs)

def fresh : Wire → Wire
  | tip _ => tip 1
  | more _ xs => more 1 (fresh xs)

def chain : Wire → T
  | tip a => node a empty empty
  | more a xs => node a (chain xs) empty

/-- On the left, the outermost vertex is a spine vertex. -/
def wrap : Wire → T → T → T
  | tip a, x, rest => node a x rest
  | more a xs, x, rest => wrap xs (node a x empty) rest

theorem chain_root (w : Wire) : root (chain w) = first w := by cases w <;> rfl
theorem wrap_root (w : Wire) (x y : T) : root (wrap w x y) = last w := by
  induction w generalizing x <;> simp_all [wrap,root,last]

theorem chain_tick (w : Wire) (p : Nat) :
    tick p (chain w) = chain (shift p 0 w) := by
  induction w generalizing p with
  | tip => rfl
  | more a xs ih => rw [chain,tick,chain_root,ih,shift,chain,tick]; rfl

theorem wrap_tick (w : Wire) (x rest : T) (p : Nat) :
    tick p (wrap w x rest) =
      wrap (shift (root x) (p + root rest) w) (tick (first w) x) (tick (last w) rest) := by
  induction w generalizing x with
  | tip a =>
    simp only [wrap,tick,shift,first,last]
    congr 1; omega
  | more a xs ih =>
    simp only [wrap,ih,tick,root,shift,last,first,Nat.add_zero,Nat.zero_add,Nat.add_comm]

theorem chain_ones (w : Wire) : ones (chain w) = chain (fresh w) := by
  induction w <;> simp_all [ones,chain,fresh]

theorem wrap_ones (w : Wire) (x y : T) :
    ones (wrap w x y) = wrap (fresh w) (ones x) (ones y) := by
  induction w generalizing x <;> simp_all [wrap,ones,fresh]

def along (f : Stat) : Wire → Wire → Nat
  | tip a, tip b => f a b
  | more a xs, more b ys => f a b + along f xs ys
  | _,_ => 0

theorem shifted (w : Wire) (p q : Nat) : fresh (shift p q w) = fresh w := by
  induction w generalizing p <;> simp_all [shift,fresh]

theorem chain_agg (f : Stat) (w v : Wire) (h : fresh w = fresh v) :
    agg f (chain w) (chain v) = along f w v := by
  induction w generalizing v <;> cases v <;> simp_all [fresh,chain,agg,along]

theorem wrap_agg (f : Stat) (w v : Wire) (x y r s : T) (h : fresh w = fresh v) :
    agg f (wrap w x r) (wrap v y s) = along f w v + agg f x y + agg f r s := by
  induction w generalizing x y v with
  | tip a => cases v <;> simp_all [wrap,agg,along,fresh]
  | more a ws ih =>
    cases v with
    | tip b => simp [fresh] at h
    | more b vs =>
      simp only [fresh, Wire.more.injEq] at h
      simp only [wrap,ih vs _ _ h.2,agg,along]
      omega
end WalkTree
