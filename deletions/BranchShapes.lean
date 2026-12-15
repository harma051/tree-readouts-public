import FourBranches
import NineTest
namespace Distance
open Classical Catalog Piece
noncomputable section

def leafShape : (k : Nat) → Shape k
 | 0 => ()
 | _+1 => bag []

def starShape : (k : Nat) → Nat → Shape k
 | 0,_ => ()
 | k+1,n => bag (List.replicate n (leafShape k))

def crown : (k : Nat) → List Nat → Shape k
 | 0,_ => ()
 | k+1,s => bag (s.map (starShape k))

namespace Crown
def A (k) := crown k [0,0,2,2]
def B (k) := crown k [1,1,1,1]
def C (k) := crown k [0,1,1,2]

end Crown
namespace Tree
variable {V : Type} (T : Tree V) {x : V}

def twig : (n : Nat) → V → Shape n
 | 0,_ => ()
 | n+1,v => bag ((T.kids v).map (twig n))

theorem sumDown {s : List V} (p : (s.map T.down).sum≤2) :
 (s.map T.down).sum=s.length ∧ ∀ v∈s, T.down v=1 := by
 induction s with
 | nil => simp
 | cons a s ih =>
   rw [List.map_cons,List.sum_cons] at p
   have t := T.downStep a
   obtain ⟨e,g⟩ := ih (by omega)
   simp [e,show T.down a=1 by omega,Nat.add_comm]
   exact g

theorem asStar {n} (small : n≤2) (h : T.down x=1+32*n) (k) :
 T.twig k x=starShape k n := by
 rw [T.downStep] at h
 have ⟨a,b⟩ := T.sumDown (s:=T.kids x) (by omega)
 cases k with
 | zero => rfl
 | succ k =>
   have e : (T.kids x).map (T.twig k)=List.replicate n (leafShape k) := by
     rw [show n=(T.kids x).length by omega,←List.map_const']
     apply List.map_congr_left
     intro z i
     have q := b z i
     rw [T.downStep] at q
     have p := (T.sumDown (s:=T.kids z) (by omega)).1
     have l := List.eq_nil_of_length_eq_zero (show (T.kids z).length=0 by omega)
     cases k with
     | zero => rfl
     | succ k => rw [twig,l,List.map_nil]; rfl
   rw [twig,e]; rfl

def firstRows (d : Nat) (rows : List Row) :=
 (rows.filter (fun v => v.1 == 32)).map (fun v => v.2-32*d)

theorem rootOnly (x) : ((T.rowsOf x).filter (fun z => z.1 == 1)).Perm [(1,T.down x)] := by
 apply ((T.growRows x).filter _).trans
 rw [List.filter_cons_of_pos (by rfl),List.filter_map]
 have a : (((T.kids x).flatMap T.rowsOf).filter ((fun z => z.1 == 1) ∘ liftRow (T.down x)))=[] := by
   apply List.filter_eq_nil_iff.mpr
   intro z _ h
   simp [liftRow] at h
   omega
 rw [a]; exact .refl _

theorem readChildren (x) :
 (firstRows (T.down x) (T.rowsOf x)).Perm ((T.kids x).map T.down) := by
 unfold firstRows
 apply (((T.growRows x).filter _).map _).trans
 rw [List.filter_cons_of_neg (by simp),List.filter_map,List.map_map]
 have p : ((fun z => z.1 == 32) ∘ liftRow (T.down x))=(fun z => z.1 == 1) := by
   funext z; apply Bool.eq_iff_iff.mpr; simp [liftRow]; omega
 rw [p,List.filter_flatMap,List.map_flatMap]
 have z (s : List V) :
   (s.flatMap (fun a => ((T.rowsOf a).filter (fun z => z.1 == 1)).map
     ((fun z => z.2-32*T.down x) ∘ liftRow (T.down x)))).Perm (s.map T.down) := by
   induction s with
   | nil => exact .refl _
   | cons a s ih =>
     rw [List.flatMap_cons,List.map_cons]
     apply (((T.rootOnly a).map _).append ih).trans
     simp [liftRow]
 exact z _

theorem readCrown {c : Code} {s : List Nat}
 (h : copy (T.entry x) c=true) (bound : ∀ i∈s, i≤2)
 (p : firstRows c.d c.rows=s.map (fun n => 1+32*n)) (k) :
 T.twig k x=crown k s := by
 cases k with
 | zero => rfl
 | succ k =>
   simp only [copy,Bool.and_eq_true,beq_iff_eq,List.isPerm_iff] at h
   obtain ⟨_,e,g⟩ := T.catalogued x
   have u : ((T.kids x).map T.down).Perm (s.map (fun n => 1+32*n)) := by
     apply (T.readChildren x).symm.trans
     rw [←p,←e,h.1]
     exact ((g.symm.trans h.2).filter _).map _
   rw [twig,crown]
   exact bagEq.mpr (mapped u _ _ (fun v _ i a z => T.asStar (bound _ a) z k))

theorem readA (h : copy (T.entry x) A9=true) (k) : T.twig k x=Crown.A k :=
 T.readCrown h (by simp) rfl k
theorem readB (h : copy (T.entry x) B9=true) (k) : T.twig k x=Crown.B k :=
 T.readCrown h (by simp) rfl k
theorem readC (h : copy (T.entry x) C9=true) (k) : T.twig k x=Crown.C k :=
 T.readCrown h (by simp) rfl k

end Tree
end
end Distance
