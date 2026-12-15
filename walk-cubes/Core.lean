import Twin
namespace HC

inductive T where
 | e
 | n (a b : T)
 deriving DecidableEq, Repr
open T

def leaf := n e e
def pipe : Nat → T → T
 | 0, x => x
 | k+1, x => n (pipe k x) e

def X := n (pipe 2 leaf) (n leaf (pipe 2 (n leaf leaf)))
def Y := n (n (n leaf (pipe 3 leaf)) e) (n leaf leaf)
def limb (b : Bool) := if b then Y else X

abbrev Seq := Nat → Int
def Val : T → Type
 | e => Unit
 | n a b => Int × Val a × Val b

def constant (i : Int) : (t : T) → Val t
 | e => ()
 | n a b => (i,constant i a,constant i b)

def root : (t : T) → Val t → Int
 | e, _ => 0
 | n _ _, s => s.1

def tick : (t : T) → Val t → Int → Val t
 | e, _, _ => ()
 | n a b, s, p => (p + root a s.2.1 + root b s.2.2, tick a s.2.1 s.1, tick b s.2.2 s.1)

def run (t : T) (i : Int) (p : Seq) : Nat → Val t
 | 0 => constant i t
 | k+1 => tick t (run t i p k) (p k)

def out (t : T) (i : Int) (p : Seq) : Seq := fun k => root t (run t i p k)

theorem split (a b : T) (i : Int) (p : Seq) (k : Nat) :
 let t := n a b
 let s := out t i p
 (run t i p k).2 = (run a i s k, run b i s k) := by
 induction k with
 | zero => rfl
 | succ k ih =>
   change (run (n a b) i p k).2 = _ at ih
   dsimp only
   rw [run,run,run,tick]
   simp only [ih]
   rfl

theorem step (a b : T) (i : Int) (p : Seq) (k : Nat) :
 out (n a b) i p (k+1) = p k + out a i (out (n a b) i p) k + out b i (out (n a b) i p) k := by
 unfold out
 rw [run,tick,root]
 simp only [split]
 rfl

theorem causal (t : T) (i : Int) (p q : Seq) (k : Nat) (h : ∀ j < k, p j=q j) :
 out t i p k = out t i q k := by
 suffices run t i p k = run t i q k by unfold out; rw [this]

 induction k with
 | zero => rfl
 | succ k ih => rw [run,run,h k (by omega), ih (by intros; apply h; omega)]

def Sim (a b : T) := ∀ (i : Int) (p : Seq) (k : Nat), out a i p k = out b i p k
theorem same (a : T) : Sim a a := fun _ _ _ => rfl

theorem glue {a b c d : T} (ac : Sim a c) (bd : Sim b d) : Sim (n a b) (n c d) := by
 intro i p k
 induction k using Nat.strongRecOn with
 | ind k ih =>
   cases k with
   | zero => rfl
   | succ k =>
     have z : ∀ j < k, out (n a b) i p j = out (n c d) i p j := fun j hj => ih j (by omega)
     rw [step, step, ac, bd, causal c i _ _ k z, causal d i _ _ k z]

theorem wire {a b : T} (k : Nat) (h : Sim a b) : Sim (pipe k a) (pipe k b) := by
 induction k with
 | zero => exact h
 | succ k ih => exact glue ih (same e)

def vx (v : Twin.V) : Val X :=
 (v.a,(v.b,(v.c,(v.d,(),()),()),()),(v.e,(v.f,(),()),(v.g,(v.h,(v.i,(v.j,(),()),(v.k,(),())),()),())))
def vy (v : Twin.V) : Val Y :=
 (v.h,(v.g,(v.e,(v.f,(),()),(v.a,(v.b,(v.c,(v.d,(),()),()),()),())),()),(v.i,(v.j,(),()),(v.k,(),())))
def flat (i : Int) : Twin.V := ⟨i,i,i,i,i,i,i,i,i,i,i⟩
set_option maxHeartbeats 2000000
theorem bridge (i : Int) (p : Seq) (k : Nat) :
 run X i p k = vx (Twin.drive (flat i) p Twin.silent k) ∧
 run Y i p k = vy (Twin.drive (flat i) Twin.silent p k) := by
 induction k with
 | zero => exact ⟨rfl,rfl⟩
 | succ k ih =>
   rw [run,run,ih.1,ih.2,Twin.drive,Twin.drive]
   simp [vx,vy,X,Y,pipe,leaf,tick,root,Twin.tick,Twin.silent,Int.add_comm,Int.add_assoc,Int.add_left_comm]

theorem twins : Sim X Y := by
 intro i p k
 have h : Twin.M (flat i) = Twin.scale (flat i) := by
   apply Twin.V.ext <;> simp only [Twin.M,Twin.scale,flat] <;> omega
 unfold out
 rw [(bridge i p k).1,(bridge i p k).2]
 exact Twin.response _ _ h p k

theorem limbs (a b : Bool) : Sim (limb a) (limb b) := by
 cases a <;> cases b
 · exact same _
 · exact twins
 · exact fun i p k => (twins i p k).symm
 · exact same _

structure Spot where
 l : T
 r : T
 u : T
 deriving DecidableEq, Repr

def probes (s : Spot) (i : Int) : Seq
 | 0 => 1
 | k+1 =>
   let q := fun j => if _h : j ≤ k then probes s i j else 0
   out s.l i q k + out s.r i q k + out s.u i q k
termination_by k => k

def profile (s : Spot) := (probes s 1,probes s 0)

theorem probes_eq {s z : Spot} (a : Sim s.l z.l) (b : Sim s.r z.r) (c : Sim s.u z.u) :
 profile s = profile z := by
 suffices ∀ i, probes s i = probes z i by simp [profile,this]
 intro i
 funext k
 induction k using Nat.strongRecOn with
 | ind k ih =>
   cases k with
   | zero => rw [probes,probes]
   | succ k =>
     rw [probes,probes]
     have h : (fun j => if j ≤ k then probes s i j else 0) = (fun j => if j ≤ k then probes z i j else 0) := by
       funext j
       split
       · apply ih; omega
       · rfl
     simp only [dite_eq_ite, h]
     rw [a,b,c]
end HC
