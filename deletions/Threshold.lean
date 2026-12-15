import Std
/- Finite-field step only. Each operation returns canonical residues.
   The graph interpretation of the leading recurrence is in threshold.md. -/
namespace Threshold
abbrev V := Nat × Nat × Nat
def B (x y : V) : V :=
 let (a,b,c) := x
 let (d,e,f) := y
 ((4*a*d+b*d+a*e+c*d+a*f+2*b*e)%5,(2*a*d+4*(b*d+a*e))%5,(a*d)%5)
def v : V := (4,3,1)
def h : V := (0,3,0)
def k : V := (2,0,2)
def l : V := (1,3,4)
def sub (x y : V) : V := ((x.1+4*y.1)%5,(x.2.1+4*y.2.1)%5,(x.2.2+4*y.2.2)%5)
def cross (x y : V) : V := sub (B (B v v) (B x y)) (B (B v x) (B v y))
theorem initial : B v v = v ∧ sub (1,3,2) (1,0,2) = h := by decide

def ray (x y : V) : Prop :=
 y=x ∨ y=sub (0,0,0) x ∨ y=sub x (sub (0,0,0) x) ∨ y=sub (sub (0,0,0) x) x

instance (x y) : Decidable (ray x y) := by unfold ray; infer_instance
set_option maxHeartbeats 3000000
theorem closure {x y : V} (a : x=k ∨ x=l) (b : y=k ∨ y=l)
 (i j : V) (hi : ray x i) (hj : ray y j) :
 ray (if x=y then k else l) (cross i j) := by
 rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
   rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;> decide

def dir (q : Nat) := if q%2=0 then k else l
theorem dirEq (q : Nat) :
 dir q = if dir (q/2) = dir (q-q/2) then k else l := by
 have kl : k≠l := by decide
 unfold dir
 split <;> split <;> split <;> simp [kl,Ne.symm kl] <;> omega

def lead (q : Nat) : V :=
 if _hq : q < 2 then h else cross (lead (q/2)) (lead (q-q/2))
termination_by q
decreasing_by all_goals omega

theorem classify (q : Nat) (hq : 2≤q) :
 ray (dir q) (lead q) := by
 induction q using Nat.strongRecOn with
 | ind q ih =>
   by_cases small : q<4
   · have a : q=2 ∨ q=3 := by omega
     have one : lead 1 = h := by rw [lead]; rfl
     have two : lead 2 = cross h h := by
       rw [lead,dif_neg (by decide)]
       change cross (lead 1) (lead 1) = _
       rw [one]
     rcases a with rfl|rfl
     · rw [two]; decide +kernel
     · rw [lead,dif_neg (by decide)]
       change ray l (cross (lead 1) (lead 2))
       rw [one,two]; decide +kernel
   have hh (i) : dir i=k ∨ dir i=l := by unfold dir; split <;> simp
   have hi := ih (q/2) (by omega) (by omega)
   have hj := ih (q-q/2) (by omega) (by omega)
   rw [lead,dif_neg (by omega),dirEq q]
   exact closure (hh _) (hh _) _ _ hi hj

theorem nz (x : V) (h : ray k x ∨ ray l x) : x.1≠0 := by
 rcases h with h|h <;> rcases h with rfl|rfl|rfl|rfl <;> decide

theorem detection (q : Nat) (hq : 2≤q) : (lead q).1 ≠ 0 := by
 have h := classify q hq
 unfold dir at h
 apply nz
 split at h
 · exact .inl h
 · exact .inr h

#print axioms initial
#print axioms detection
end Threshold
