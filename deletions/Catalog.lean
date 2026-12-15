import Std
/-!
A forest at a virtual parent. The integer d is the sum of 32^depth.
Each row (i,f) records 32^depth and a cumulative subtree evaluation.
Depth is zero at each component root. Joining a parent is a linear
operation on these records. The order of the rows has no significance.
-/
namespace Distance.Catalog

abbrev Row := Nat × Nat
structure Code where
 d : Nat
 rows : List Row

def liftRow (u : Nat) (x : Row) : Row := (32*x.1,x.2+32*x.1*u)

def plant (x : Code) : Code :=
 let u := 1+32*x.d
 ⟨u,(1,u)::x.rows.map (liftRow u)⟩

def cat (x y : Code) : Code := ⟨x.d+y.d,x.rows++y.rows⟩
def empty : Code := ⟨0,[]⟩

/-- List all forests of total order n, with component sizes in
    nondecreasing order starting at lo+1. Equal sizes may repeat. -/
def gen : Nat → Nat → Nat → List Code
 | 0,n,_ => if n=0 then [empty] else []
 | k+1,n,lo => if n=0 then [empty] else (List.range n).flatMap fun i =>
   if i<lo then [] else
   (gen k i 0).flatMap fun c => (gen k (n-(i+1)) i).map fun r => cat (plant c) r

def trees (n : Nat) := (gen n (n-1) 0).map plant

/-- At a central edge the component root has a different normalization. -/
def adjust (bi : Bool) (d : Nat) (v : Row) : Row :=
 if bi then (v.1,33*v.2-32*v.1*d) else v

def tags (bi : Bool) (x : Code) := x.rows.map (adjust bi x.d)

def different (x y : Code) : Bool := x.d == y.d && !(@List.isPerm Row instBEqOfDecidableEq x.rows y.rows)

/-- A shortlist of unequal alternatives with the same level counts. -/
def changes (n : Nat) := (trees n).flatMap fun x =>
 ((trees n).filter (different x)).map (fun y => (x,y))

theorem changeMem {x y : Code} {n} (a : x∈trees n) (b : y∈trees n)
 (e : x.d=y.d) (ne : ¬ x.rows.Perm y.rows) : (x,y)∈changes n :=
 List.mem_flatMap.mpr ⟨x,a,List.mem_map.mpr ⟨y,List.mem_filter.mpr
    ⟨b,by have w : (@List.isPerm Row instBEqOfDecidableEq x.rows y.rows)=false := Bool.eq_false_iff.mpr (mt List.isPerm_iff.mp ne)
          simp [different,e,w]⟩,rfl⟩⟩

end Distance.Catalog
