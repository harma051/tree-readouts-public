import Sums
namespace Deletion.Sums
open Tree Signal Codes Hierarchy

/-- The order formula is affine within each closed dyadic interval. -/
theorem sameCost {a b k : Nat} (l : 2^k ≤ a) (h : a<b) (r : b ≤ 2*2^k) :
 vertices (family (a+b) false)+1 =
   2*(vertices (family a false)+1)+2*(vertices (family b false)+1) := by
 have x := order k a l (by omega) false
 have y := order k b (by omega) r false
 have z := order (k+1) (a+b) (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega) false
 rw [Nat.pow_succ,Nat.mul_add] at z
 have m (n t v : Nat) : n*(t*2)*v = 2*(n*t*v) := by
   simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
 rw [m,m,m,show 24*2^k*(2^k*2) = 2*(24*2^k*2^k) by
   simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]] at z
 omega

theorem splitLevel (q : Nat) (pos : 1≤q) (h : ∀ k : Nat, q ≠ 2^k) :
 ∃ a b k : Nat, a+b=q ∧ 2^k ≤ a ∧ a<b ∧ b ≤ 2*2^k := by
 obtain ⟨k,l,r⟩ := bracket q pos
 have u := h k
 have v := h (k+1)
 rw [Nat.pow_succ] at v
 cases k with
 | zero => simp only [Nat.pow_zero] at *; omega
 | succ k =>
   rw [Nat.pow_succ] at l r u v
   by_cases e : q ≤ 3*2^k
   · exact ⟨2^k,q-2^k,k,by omega,by omega,by omega,by omega⟩
   · exact ⟨q-2*2^k,2*2^k,k,by omega,by omega,by omega,by omega⟩

/-- At the original binary code's exact order, every positive, non-power-of-two
    target supports ten symbols, with the last split at the target. -/
theorem sameWidth (q : Nat) (pos : 1≤q) (h : ∀ k : Nat, q ≠ 2^k) :
 ∃ (encode : Word → Tree) (width a b : Nat),
 0<a ∧ a<b ∧ a+b=q ∧
 12*(3*width+5) = 65*(vertices (family q false)+1) ∧
 (∀ s, vertices (encode s) = 7+s.length*width) ∧
 ∀ (s t : Word), s.length=t.length → s≠t →
 FirstAt (atLevel a b (stage s t)) (encode s) (encode t) := by
 obtain ⟨a,b,k,rfl,l,u,r⟩ := splitLevel q pos h
 have ha : 0<a := Nat.lt_of_lt_of_le (Nat.two_pow_pos k) l
 obtain ⟨encode,A,B,x,y,e,z⟩ := three a b ha u
 refine ⟨encode,2*A+2*B+5,a,b,ha,u,rfl,?_,e,z⟩
 rw [sameCost l u r]; omega

/-- The two center symbols literally reproduce the binary code on the
    corresponding normalized switch. -/
def center (b : Bool) : Symbol := if b then .ad else .bc

theorem restriction (x y u w) (s : List Bool) :
 Codes.line (piece x y u w) (s.map center) =
 Signal.line (norm (fork x u y w)) (norm (fork x w y u)) s := by
 induction s with
 | nil => rfl
 | cons m s ih =>
   rw [List.map_cons,Codes.line,Signal.line,ih]
   cases m <;> rfl

#print axioms sameWidth
#print axioms restriction
end Deletion.Sums
