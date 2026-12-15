import TwoTables
import Speedup
namespace Distance.Tree
variable {V : Type} (T : Tree V)

/-- Restrict the sum to neighbors before recurring. This lets the kernel
    evaluate the example without expanding all the zero terms. -/
def paths (p : V) : V → Nat → Nat
 | q,0 => if T.d p q=0 then 1 else 0
 | q,k+1 => ((T.nodes.filter (fun v => T.d q v == 1)).map (fun v => paths p v k)).sum

def walksTotal (n : Nat) := (T.nodes.map (fun v => T.paths v v n)).sum

theorem pathsEq (p q : V) (k : Nat) : T.walks p q k=↑(T.paths p q k) := by
 induction k generalizing q with
 | zero => rw [walks,paths]; split <;> rfl
 | succ k ih =>
   rw [walks,paths]
   generalize T.nodes=l
   induction l with
   | nil => simp
   | cons v l j =>
     rw [List.map_cons,List.sum_cons,j]
     by_cases e : T.d q v=1
     · simp [e,adj,ih,j]
     · simp [e,adj,j]

theorem totalEq (n) : T.trace n=↑(T.walksTotal n) := by
 unfold trace total walksTotal
 generalize T.nodes=l
 induction l with
 | nil => rfl
 | cons v l ih => rw [List.map_cons,List.sum_cons,ih]; simp [T.pathsEq]

def localTest (v : V) := (T.paths v v 2,
 (T.nodes.map (fun z => if T.d v z=1 then T.paths z z 2 else 0)).count 2)

def early (v : V) := (List.range 6).map (T.paths v v)

end Distance.Tree
namespace Distance.Examples
open Tree
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem traceSeven : First (fun k => Y.trace k-X.trace k) 12 48 := by
 have a : ((List.range 12).all fun i => Y.walksTotal i == X.walksTotal i)=true := by decide +kernel
 have b : Y.walksTotal 12=X.walksTotal 12+48 := by decide +kernel
 constructor
 · intro i h
   simp only [Y.totalEq,X.totalEq,beq_iff_eq.mp (List.all_eq_true.mp a i (List.mem_range.mpr h)),Int.sub_self]
 · simp only [Y.totalEq,X.totalEq,b]; omega
end Distance.Examples
