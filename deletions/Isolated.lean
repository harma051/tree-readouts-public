import RemoteTest
namespace Distance.Catalog

/-- For three or more changes the smallest order n is at most seven.
    One side has a row that only an identical component can supply. -/
def outside (n m : Nat) (bi : Bool) (v : Row) :=
 if n=5 then !accepts m bi v else
 (trees m).all fun x => !(tags bi x).contains v

def alone (n : Nat) (bi : Bool) (x : Code) :=
 (tags bi x).any fun v =>
   ((changes n).all fun y => copy x y.1 || !(tags bi y.1).contains v) &&
   ((List.range (21-3*n)).all fun i => outside n (n+i+1) bi v)

def isolated (n : Nat) (bi : Bool) :=
 (changes n).all fun a => alone n bi a.1 || alone n bi a.2

set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem solo5 : isolated 5 false && isolated 5 true := by decide +kernel
theorem solo6 : isolated 6 false && isolated 6 true := by decide +kernel
theorem solo7 : isolated 7 false && isolated 7 true := by decide +kernel

end Distance.Catalog
