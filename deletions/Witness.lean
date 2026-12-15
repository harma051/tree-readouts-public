import Coefficients
namespace Witness
open Deletion
inductive Named where
 | e
 | n (i : Nat) (a b : Named)
open Named
def tip (v) := n v e e
def U := n 9 (n 10 (n 11 (tip 12) e) e) (n 13 (n 14 (tip 15) e) e)
def V := n 16 (tip 17) (n 18 (tip 19) (tip 20))
def core (a b : Named) :=
 n 0 (n 1 (n 2 (n 3 (tip 4) e) e) a) (n 5 (n 6 (tip 7) b) (tip 8))
def G := core U V
def H := core V U
def tree : Named → Tree
 | e => .nil
 | n _ a b => .node (tree a) (tree b)
def mark (v : Option Nat) : (t : Named) → Mask (tree t)
 | e => ()
 | n i a b => (v==some i,mark v a,mark v b)
def labels : Named → List Nat
 | e => []
 | n i a b => i::(labels a ++ labels b)
def names := List.range 21
def shape (t : Named) (x : Option Nat) := (Coeff.compute (tree t) (mark x t)).1

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
theorem ids :
 names.all (fun x => (labels G).count x == 1 && (labels H).count x == 1) = true ∧
 vertices (tree G)=21 ∧ vertices (tree H)=21 := by decide +kernel

theorem checkPoly :
 (none :: names.map some).all (fun x => shape G x == shape H x) = true := by decide +kernel

theorem witness (x) (h : x ∈ none :: names.map some) :
 characteristic (tree G) (mark x G) = characteristic (tree H) (mark x H) := by
 have a : shape G x = shape H x := eq_of_beq (List.all_eq_true.mp checkPoly x h)
 rw [Coeff.polynomial,Coeff.polynomial]
 exact congrArg (fun p z => Coeff.eval z p) a


def rootList : Named → List Nat
 | e => []
 | n i _ _ => [i]

def neighbors (v : Nat) (p : List Nat) : Named → List Nat
 | e => []
 | n i a b =>
   if i=v then p ++ rootList a ++ rootList b
   else neighbors v [i] a ++ neighbors v [i] b

def adj (g) (v) := neighbors v [] g
def degrees (g v) := (adj g v).map (fun i => (adj g i).length)
theorem localLists : names.all (fun x => degrees G x == degrees H x) = true := by decide +kernel
theorem localDegrees (v) (h : v ∈ names) : degrees G v = degrees H v :=
 eq_of_beq (List.all_eq_true.mp localLists _ h)

def Iso (x y : Named) := ∃ f : Nat → Nat, (names.map f).Perm names ∧
 ∀ i ∈ names, ((adj x i).map f).Perm (adj y (f i))
def walks (x : Named) : Nat → Nat → Nat
 | 0,_ => 1
 | k+1,i => ((adj x i).map (walks x k)).sum
theorem closedG : names.all (fun x => (adj G x).all (fun y => names.contains y)) = true := by decide +kernel

theorem inv {f : Nat → Nat} (hf : ∀ i ∈ names, ((adj G i).map f).Perm (adj H (f i)))
 (k i : Nat) (hi : i ∈ names) : walks G k i = walks H k (f i) := by
 induction k generalizing i with
 | zero => rfl
 | succ k ih =>
   rw [walks,walks]
   have m := (hf i hi).map (walks H k)
   rw [List.map_map] at m
   have h : (adj G i).map (walks G k) = (adj G i).map (walks H k ∘ f) := by
     apply List.map_congr_left
     intro j hj
     apply ih
     exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp closedG i hi) j hj)
   rw [h]
   clear h
   generalize (adj G i).map (walks H k ∘ f) = a at *
   generalize (adj H (f i)).map (walks H k) = b at *
   induction m with
   | nil => rfl
   | cons _ _ ih => simp [ih]
   | swap => simp; omega
   | trans _ _ u v => exact u.trans v

theorem value : (names.map (walks G 5)).contains 36 = true ∧
 (names.map (walks H 5)).contains 36 = false := by decide +kernel

theorem different : ¬ Iso G H := by
 rintro ⟨f,p,h⟩
 have e := List.contains_iff_mem.mp value.1
 obtain ⟨i,hi,wi⟩ := List.mem_map.mp e
 rw [inv h _ _ hi] at wi
 have j := p.subset (List.mem_map.mpr ⟨i,hi,rfl⟩)
 have r : 36 ∈ names.map (walks H 5) := List.mem_map.mpr ⟨_,j,wi⟩
 have t := List.contains_iff_mem.mpr r
 rw [value.2] at t
 contradiction
#print axioms witness
#print axioms localDegrees
#print axioms different
end Witness
