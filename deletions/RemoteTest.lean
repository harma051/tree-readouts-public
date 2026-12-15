import RemoteRows
namespace Distance.Catalog

def spots (p : Row → Bool) (bi : Bool) (a : Change) :=
 !(@List.isPerm Row instBEqOfDecidableEq ((tags bi a.1).filter p) ((tags bi a.2).filter p))

def remote (b q : Nat) (bi : Bool) (ns : List Nat) :=
 ns.all fun n => (moves b n).all (spots (fun v => !accepts q bi v) bi)

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

theorem far13 : remote 2 13 false [5,6,7,8]=true := by decide +kernel
theorem far14 : remote 2 14 false [5,6,7]=true := by decide +kernel
theorem far15 : remote 2 15 false [5,6]=true := by decide +kernel
theorem far16 : remote 2 16 false [5]=true := by decide +kernel
theorem wide12 : remote 3 12 false [6,7]=true := by decide +kernel
theorem wide13 : remote 3 13 false [5,6]=true := by decide +kernel
theorem wide14 : remote 3 14 false [5]=true := by decide +kernel
theorem rim13 : remote 2 13 true [5,6]=true := by decide +kernel
theorem rim14 : remote 2 14 true [5]=true := by decide +kernel

end Distance.Catalog
