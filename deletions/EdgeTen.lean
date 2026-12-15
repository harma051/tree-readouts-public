import NineTest
import FiniteCases
namespace Distance.Catalog

def tripleRoot (a b c : Nat) := plant (cat (star a) (cat (star b) (star c)))
def eightX := plant (tripleRoot 0 1 2)
def eightY := plant (tripleRoot 1 1 1)
def tenX := plant (cat (plant (star 1)) (tripleRoot 0 1 1))
def tenY := plant (cat (plant (star 1)) (tripleRoot 0 0 2))

def arrangement (a b c d : Code) :=
 copy a eightX && copy b tenX && copy c eightY && copy d tenY

/-- Witness rows for the alternatives not separated by the 10-vertex
    mask. A positive excess forces the opposite branch to contain it. -/
def marks : List Row :=
 [(1024,107191425),(32768,3430091841),(1024,140743777),(32768,4503834689),
  (1048576,1243635420225),(1048576,1243634338881)]

def more (x y : Code) := marks.any fun v => decide ((tags true y).count v < (tags true x).count v)
def marked (x : Code) := (tags true x).any fun v => marks.contains v
def candidates := (trees 10).filter marked

def checkTen (x : Change) :=
 sees 10 true x ||
 (more x.1 x.2 && more x.2 x.1 &&
 (candidates.all fun y => candidates.all fun z =>
   (score true x.1+score true y != score true x.2+score true z) ||
   copy y z || arrangement x.1 y x.2 z || arrangement x.2 z x.1 y))

set_option maxHeartbeats 24000000
set_option maxRecDepth 40000
theorem tenChecked : (changes 8).all checkTen=true := by decide +kernel

theorem moreForces {a b c d : Code} (h : more a c=true) (t : d∈trees 10)
 (e : (tags true a++tags true b).Perm (tags true c++tags true d)) : d∈candidates := by
 obtain ⟨v,g,k⟩ := List.any_eq_true.mp h
 have z : (tags true a++tags true b).count v=(tags true c++tags true d).count v := by
   rw [List.count_eq_countP,List.count_eq_countP,List.countP_eq_length_filter,List.countP_eq_length_filter]
   exact (e.filter _).length_eq
 rw [List.count_append,List.count_append] at z
 have := of_decide_eq_true k
 have j : v∈tags true d := List.count_pos_iff.mp (by omega)
 exact List.mem_filter.mpr ⟨t,List.any_eq_true.mpr ⟨v,j,by simpa using g⟩⟩

theorem edgeTen {a b : Change} (x : a∈changes 8) (y : b∈changes 10)
 (no : copy b.1 b.2=false)
 (e : (tags true a.1++tags true b.1).Perm (tags true a.2++tags true b.2)) :
 arrangement a.1 b.1 a.2 b.2=true ∨ arrangement a.2 b.2 a.1 b.1=true := by
 rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp tenChecked _ x) with h|h
 · have f := e.filter (probe 10 true)
   rw [List.filter_append,List.filter_append,
     avoidTags true (nine (by decide) (by decide) (changeTrees y).1),
     avoidTags true (nine (by decide) (by decide) (changeTrees y).2),
     List.append_nil,List.append_nil] at f
   simp only [sees,List.isPerm_iff.mpr f] at h
   contradiction
 simp only [Bool.and_eq_true] at h
 have p := moreForces h.1.1 (changeTrees y).2 e
 have q := moreForces h.1.2 (changeTrees y).1 e.symm
 have t := List.all_eq_true.mp (List.all_eq_true.mp h.2 _ q) _ p
 have v := scorePerm e
 simp only [List.map_append,sumCat] at v
 change score true a.1+score true b.1=score true a.2+score true b.2 at v
 simpa only [v,bne_self_eq_false,no,Bool.false_or,Bool.or_eq_true] using t

end Distance.Catalog
