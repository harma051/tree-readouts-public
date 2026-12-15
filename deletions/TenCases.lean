import SmallShape
namespace Distance.Catalog

/-- Two types of shared rows. For the first the two roots themselves
    tie. For the second two children of the roots tie. -/
def crown5 := plant (cat (star 0) (star 2))
def arms5 := plant (cat (star 1) (star 1))
def line4 := plant (plant (star 1))
def arms6 := plant (cat (star 1) (plant (star 1)))

def mirrors (x y a b : Code) :=
 (copy x a && copy y b) || (copy x b && copy y a)

def tenRows (bi : Bool) (x y : Code) :=
 (tags bi x).all fun z => !(tags bi y).contains z ||
   (z.1 == 1 && mirrors x y crown5 arms5) ||
   (z.1 == 32 && mirrors x y line4 arms6)

def meetTen (n m : Nat) :=
 (trees n).all fun x => (trees m).all fun y =>
    copy x y || (tenRows false x y && tenRows true x y)

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
theorem tenPass : ((List.range 9).all fun i => meetTen (i+1) (9-i))=true := by decide +kernel

theorem sharedTen {n m : Nat} {a b : Code} {bi : Bool} {z : Row}
 (u : a∈trees n) (v : b∈trees m) (p : 0<n) (q : 0<m) (h : n+m=10)
 (i : z∈tags bi a) (j : z∈tags bi b) (ne : ¬copy a b=true) :
 (z.1=1 ∧ mirrors a b crown5 arms5=true) ∨ (z.1=32 ∧ mirrors a b line4 arms6=true) := by
 have t := List.all_eq_true.mp tenPass (n-1) (List.mem_range.mpr (by omega))
 rw [Nat.sub_add_cancel p,show 9-(n-1)=m by omega] at t
 have w := List.all_eq_true.mp (List.all_eq_true.mp t a u) b v
 have s := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp w).resolve_left ne)
 have r : tenRows bi a b=true := by cases bi; exact s.1; exact s.2
 have g := List.all_eq_true.mp r z i
 simpa [j] using g
end Distance.Catalog
