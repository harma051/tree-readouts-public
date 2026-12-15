import WalkTree

namespace WalkTree
open T Wire TreeReadout

structure Side where
  p : Nat
  br : T
  leg : Wire

structure Lane where
  L : Side
  c : Nat
  R : Side

structure Block where
  a : Lane
  b : Lane

abbrev Board := List Block

def Side.up (x : Side) (c e : Nat) : Side :=
  ⟨c + root x.br + first x.leg, tick x.p x.br, shift x.p e x.leg⟩

def Lane.up (x : Lane) (e : Nat) : Lane :=
  ⟨x.L.up x.c e, x.L.p + x.R.p, x.R.up x.c 0⟩

def Lane.top (x : Lane) := last x.L.leg

def Side.right (x : Side) := node x.p x.br (chain x.leg)

def Lane.plug (x : Lane) (rest : T) :=
  wrap x.L.leg (node x.L.p x.L.br (node x.c x.R.right empty)) rest

theorem plug_root (x : Lane) (rest : T) : root (x.plug rest) = x.top :=
  wrap_root _ _ _

theorem plug_tick (x : Lane) (rest : T) (p : Nat) :
    tick p (x.plug rest) = (x.up (p + root rest)).plug (tick x.top rest) := by
  rw [Lane.plug,wrap_tick]
  simp only [Lane.up,Side.up,Lane.plug,Lane.top,Side.right,tick,chain_tick,chain_root,
    root.eq_2,root.eq_1,Nat.add_zero,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def Block.weave (x : Block) (s : Bool) : Block :=
  if s then x else ⟨{x.a with R := x.b.R}, {x.b with R := x.a.R}⟩

theorem twice (x : Block) (s : Bool) : (x.weave s).weave s = x := by cases s <;> rfl

def Block.put (x : Block) (s : Bool) (r : T) :=
  (x.weave s).a.plug ((x.weave s).b.plug r)

def Block.up (x : Block) (s : Bool) (p q : Nat) : Block :=
  let y := x.weave s
  Block.weave ⟨y.a.up (p + x.b.top), y.b.up (x.a.top + q)⟩ s

theorem put_tick (x : Block) (s : Bool) (rest : T) (p : Nat) :
    tick p (x.put s rest) =
      (x.up s p (root rest)).put s (tick x.b.top rest) := by
  unfold Block.put Block.up
  dsimp only
  rw [twice,plug_tick,plug_tick,plug_root]
  cases s <;> rfl

def top : Board → Nat
  | [] => 0
  | x::_ => x.a.top

def build (w : List Bool) : Board → T
  | [] => empty
  | x::xs => x.put (w.headD true) (build w.tail xs)

def advance (w : List Bool) (p : Nat) : Board → Board
  | [] => []
  | x::xs => x.up (w.headD true) p (top xs) :: advance w.tail x.b.top xs

theorem build_top (w : List Bool) (s : Board) : root (build w s) = top s := by
  cases s with
  | nil => rfl
  | cons x _ =>
    rw [build,Block.put,plug_root]
    cases w.headD true <;> rfl

theorem compile_tick (w : List Bool) (s : Board) (p : Nat) :
    tick p (build w s) = build w (advance w p s) := by
  induction s generalizing w p with
  | nil => rfl
  | cons x xs ih => rw [build,put_tick,build_top,ih,advance,build]

def Side.blank (x : Side) : Side := ⟨1,ones x.br,fresh x.leg⟩
def Lane.blank (x : Lane) : Lane := ⟨x.L.blank,1,x.R.blank⟩
def Block.blank (x : Block) : Block := ⟨x.a.blank,x.b.blank⟩

theorem plug_ones (x : Lane) (r : T) :
    ones (x.plug r) = x.blank.plug (ones r) := by
  simp only [Lane.plug, wrap_ones, ones, Side.right, chain_ones, Lane.blank, Side.blank]

theorem compile_ones (w : List Bool) (s : Board) :
    ones (build w s) = build w (s.map Block.blank) := by
  induction s generalizing w with
  | nil => rfl
  | cons x xs ih =>
    rw [build, List.map_cons, build, Block.put, plug_ones, plug_ones, ih]
    cases w.headD true <;> rfl

theorem blank_up (x : Side) (c e : Nat) : (x.up c e).blank = x.blank := by
  simp [Side.up,Side.blank,shifted,tick_shape]

theorem same_shape (w : List Bool) (s : Board) (p : Nat) :
    (advance w p s).map Block.blank = s.map Block.blank := by
  induction s generalizing w p with
  | nil => rfl
  | cons x xs ih =>
    rw [advance,List.map_cons,ih,List.map_cons]
    cases w.headD true <;>
      simp [Block.up,Block.weave,Block.blank,Lane.blank,Lane.up,blank_up]

def Side.stat (x : Side) (f : Stat) (y : Side) :=
  f x.p y.p + agg f x.br y.br + along f x.leg y.leg

def Lane.stat (x : Lane) (f : Stat) (y : Lane) :=
  x.L.stat f y.L + f x.c y.c + x.R.stat f y.R

def Block.stat (x : Block) (f : Stat) (y : Block) :=
  x.a.stat f y.a + x.b.stat f y.b

def stats (f : Stat) : Board → Board → Nat
  | x::xs, y::ys => x.stat f y + stats f xs ys
  | _,_ => 0

theorem plug_stat (x y : Lane) (r s : T) (f : Stat) (h : x.blank = y.blank) :
    agg f (x.plug r) (y.plug s) = x.stat f y + agg f r s := by
  simp only [Lane.blank,Side.blank,Lane.mk.injEq,Side.mk.injEq] at h
  rw [Lane.plug,Lane.plug,wrap_agg _ _ _ _ _ _ _ h.1.2.2]
  simp only [agg,Side.right,chain_agg f _ _ h.2.2.2.2,Lane.stat,Side.stat]
  omega

theorem put_stat (x y : Block) (r s : T) (f : Stat) (bit : Bool)
    (h : x.blank = y.blank) :
    agg f (x.put bit r) (y.put bit s) = x.stat f y + agg f r s := by
  have e : (x.weave bit).blank = (y.weave bit).blank := by
    have eq (z : Block) : (z.weave bit).blank = z.blank.weave bit := by cases bit <;> rfl
    rw [eq,eq,h]
  simp only [Block.blank,Block.mk.injEq] at e
  rw [Block.put,Block.put,plug_stat _ _ _ _ _ e.1,plug_stat _ _ _ _ _ e.2]
  cases bit <;> simp only [Block.weave,Block.stat,Lane.stat] <;> simp <;> omega

theorem compile_stat (f : Stat) (w : List Bool) (s u : Board)
    (h : s.map Block.blank = u.map Block.blank) :
    agg f (build w s) (build w u) = stats f s u := by
  induction s generalizing w u with
  | nil => cases u <;> simp_all [build,agg,stats]
  | cons x xs ih =>
    cases u with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [build,build,put_stat _ _ _ _ _ _ h.1,ih _ _ h.2,stats]

def Side.list (x : Side) : Scores := vals x.right
def Block.bg (x : Block) : Scores := x.a.L.list ++ x.a.R.list ++ x.b.L.list ++ x.b.R.list

def cList : Board → Scores
  | [] => []
  | x::xs => x.a.c :: x.b.c :: cList xs

def back : Board → Scores
  | [] => []
  | x::xs => x.bg ++ back xs

theorem list_count (x : Side) (z : Nat) :
    x.list.count z = x.stat (mark z) x := by
  rw [Side.list,counts,Side.right,agg,chain_agg _ _ _ rfl]
  rfl

theorem hist (w : List Bool) (s : Board) :
    (vals (build w s)).Perm (cList s ++ back s) := by
  rw [List.perm_iff_count]
  intro z
  rw [counts,compile_stat _ _ _ _ rfl]
  induction s with
  | nil => rfl
  | cons x xs ih =>
    rw [stats,ih,cList,back,Block.bg]
    simp only [List.count_append,list_count,List.count_cons,Block.stat,Lane.stat,
      mark,beq_iff_eq]
    omega

end WalkTree
