import Switches

namespace WalkTree
open T Wire TreeReadout

/- A difference of k will reach the root in exactly n more updates.
The internal levels above that difference agree. -/
def Wave : Nat → Nat → T → T → Prop
  | 0, k, x, y => root x = root y + k
  | n+1, k, node a l r, node b u v =>
    a = b ∧ ∃ i j, i+j = k ∧ Wave n i l u ∧ Wave n j r v
  | _,_,_,_ => False

theorem wave_root {n k : Nat} {x y : T} (e : Wave (n+1) k x y) :
    root x = root y := by
  cases x <;> cases y <;> simp only [Wave] at e
  all_goals first | contradiction | exact e.1

theorem wave_step {n k : Nat} {x y : T} (p : Nat) (e : Wave (n+1) k x y) :
    Wave n k (tick p x) (tick p y) := by
  induction n generalizing x y k p with
  | zero =>
    cases x <;> cases y <;> simp only [Wave] at e
    all_goals first | contradiction | skip
    obtain ⟨_,i,j,_,_,_⟩ := e
    simp only [tick,Wave,root.eq_2]
    omega
  | succ n ih =>
    cases x <;> cases y <;> simp only [Wave] at e
    all_goals first | contradiction | skip
    obtain ⟨rfl,i,j,ij,hl,hr⟩ := e
    simp only [tick,Wave]
    refine ⟨?_, i,j,ij,ih _ hl,ih _ hr⟩
    rw [wave_root hl,wave_root hr]

def Near : Nat → Wire → Wire → Prop
  | 0, w, v => first w = first v
  | n+1, more a u, more b v => a=b ∧ Near n u v
  | _,_,_ => False

theorem near_first {n : Nat} {u v : Wire} (e : Near n u v) :
    first u = first v := by
  cases n with
  | zero => exact e
  | succ =>
    cases u <;> cases v <;> simp only [Near] at e
    all_goals first | contradiction | exact e.1

theorem near_step {n : Nat} {u v : Wire} (p a b : Nat) (e : Near (n+1) u v) :
    Near n (shift p a u) (shift p b v) := by
  induction n generalizing p u v with
  | zero =>
    cases u <;> cases v <;> simp only [Near] at e
    all_goals first | contradiction | skip
    simp only [Near,shift,first.eq_2]
    rw [e.2]
  | succ n ih =>
    cases u <;> cases v <;> simp only [Near] at e
    all_goals first | contradiction | skip
    obtain ⟨rfl,k⟩ := e
    simp only [Near,shift]
    exact ⟨by rw [near_first k],ih _ k⟩

def Signal : Nat → Nat → Side → Side → Prop
  | 0, k, x, y => x.p = y.p + k
  | n+1, k, x, y =>
    x.p = y.p ∧ Wave n k x.br y.br ∧ Near n x.leg y.leg

theorem signal_step {n k : Nat} {x y : Side} (c a b : Nat) (e : Signal (n+1) k x y) :
    Signal n k (x.up c a) (y.up c b) := by
  rw [Signal] at e
  cases n with
  | zero =>
    have u := near_first e.2.2
    have h : root x.br = root y.br + k := e.2.1
    simp only [Signal,Side.up]; omega
  | succ n =>
    simp only [Signal,Side.up]
    rw [e.1,wave_root e.2.1,near_first e.2.2]
    exact ⟨rfl,wave_step _ e.2.1,near_step _ _ _ e.2.2⟩

structure Pulse where
  c : Nat
  s : Side

def Pulse.next (p : Pulse) : Pulse := ⟨p.s.p + p.s.p,p.s.up p.c 0⟩

def Sync (n : Nat) (p : Pulse) (q : Nat) (x : Lane) :=
  x.c = p.c ∧ Signal n q x.L p.s ∧ Signal n q x.R p.s

def Ready (n : Nat) (p : Pulse) (q : Nat) (x : Block) :=
  Sync n p q x.a ∧ Sync n p (q+1) x.b

def Bank (n : Nat) (p : Pulse) (q : Nat) : Board → Prop
  | [] => True
  | x::xs => Ready n p q x ∧ Bank n p (q+2) xs

theorem lane_step {n q : Nat} {p : Pulse} {x : Lane} (e : Nat) (h : Sync (n+1) p q x) :
    Sync n p.next q (x.up e) := by
  rcases h with ⟨hc,hl,hr⟩
  have l : x.L.p = p.s.p := hl.1
  have r : x.R.p = p.s.p := hr.1
  simp only [Sync,Lane.up,Pulse.next,hc,l,r]
  exact ⟨True.intro,signal_step _ _ _ hl,signal_step _ _ _ hr⟩

theorem block_eq {n q : Nat} {p : Pulse} {x : Block}
    (u v : Nat) (i j : Bool) (h : Ready (n+1) p q x) :
    x.up i u v = x.up j u v := by
  have a : x.a.R.p = p.s.p := h.1.2.2.1
  have b : x.b.R.p = p.s.p := h.2.2.2.1
  cases i <;> cases j <;>
    simp [Block.up,Block.weave,Lane.up,h.1.1,h.2.1,a,b]

theorem bank_step {n q : Nat} {p : Pulse} {s : Board}
    (w z : List Bool) (u : Nat) (h : Bank (n+1) p q s) :
    advance w u s = advance z u s ∧ Bank n p.next q (advance w u s) := by
  induction s generalizing q w z u with
  | nil => exact ⟨rfl,True.intro⟩
  | cons x xs ih =>
    rw [Bank] at h
    obtain ⟨he,hs⟩ := ih w.tail z.tail x.b.top h.2
    rw [advance,advance,Bank]
    constructor
    · rw [he,block_eq _ _ _ _ h.1]
    · rw [block_eq _ _ _ true h.1]
      exact ⟨⟨lane_step _ h.1.1,lane_step _ h.1.2⟩,hs⟩

/-- The original layout grows one child per terminal. The compact
layout fills both child positions before moving on. -/
class Layout where
  single : Bool

def original : Layout := ⟨true⟩
def compact : Layout := ⟨false⟩

variable [m : Layout]

def extra : Nat := if m.single then 1 else 0
def slots (h : Nat) := 2^(h-extra)

theorem slots_zero : slots 0 = 1 := by simp [slots]
theorem slots_step (h : Nat) : slots (h+1) ≤ 2*slots h := by
  unfold slots
  rw [Nat.mul_comm, ← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)


def branch : Nat → Nat → T
  | 0, k => if k = 0 then empty else node 1 empty empty
  | h+1,k => node 1 (branch h (min k (slots h))) (branch h (k-slots h))

def leg : Nat → Wire
  | 0 => tip 1
  | h+1 => more 1 (leg h)

def arm (h q : Nat) : Side := ⟨1,branch h q,leg h⟩
def lane (h q : Nat) : Lane := ⟨arm h q,1,arm h q⟩

def start (h q : Nat) : Nat → Board
  | 0 => []
  | d+1 => ⟨lane h q,lane h (q+1)⟩ :: start h (q+2) d

theorem branch_wave (h k : Nat) (cap : k ≤ slots h) :
    Wave h k (branch h k) (branch h 0) := by
  induction h generalizing k with
  | zero =>
    rw [slots_zero] at cap
    simp only [branch,Wave]; split <;> simp_all [root] <;> omega
  | succ h ih =>
    have := slots_step h
    simp only [branch,Wave,Nat.zero_sub,Nat.zero_min]
    exact ⟨True.intro,min k (slots h),k-slots h,by omega,ih (min k (slots h)) (by omega),ih (k-slots h) (by omega)⟩

omit [Layout] in
theorem leg_near (h : Nat) : Near h (leg h) (leg h) := by
  induction h with
  | zero => rfl
  | succ h ih => exact ⟨rfl,ih⟩

theorem first_signal (h k : Nat) (cap : k ≤ slots h) :
    Sync (h+1) ⟨1,arm h 0⟩ k (lane h k) := by
  have a : Signal (h+1) k (arm h k) (arm h 0) := ⟨rfl,branch_wave _ _ cap,leg_near h⟩
  exact ⟨rfl,a,a⟩

theorem initial (h q d : Nat) (cap : q + 2*d ≤ slots h + 1) :
    Bank (h+1) ⟨1,arm h 0⟩ q (start h q d) := by
  induction d generalizing q with
  | zero => trivial
  | succ d ih =>
    exact ⟨⟨first_signal h q (by omega),first_signal h (q+1) (by omega)⟩,ih (q+2) (by omega)⟩

end WalkTree
