import RimTwenty
import EdgeTen
namespace Distance.Catalog

/-- Two forests of four vertices, rooted to make the two possible
    five-vertex inserts. The smaller side has a two-vertex path beside
    the insert. The larger side has an extra leaf and a side path. -/
def nineWith (t : Code) := plant (plant (cat (star 1) t))
def elevenWith (t : Code) := plant (cat (plant (star 1)) (plant (cat (star 0) t)))
def insertA := plant (cat (star 0) (star 2))
def insertB := plant (cat (star 1) (star 1))

def subcubic (a b c d : Code) :=
 copy a (nineWith insertA) && copy b (elevenWith insertB) &&
 copy c (nineWith insertB) && copy d (elevenWith insertA)

def rare : List Row :=
 [(1024,2322797665),(32768,74331722849),(1024,2322831457),(32768,74331721793)]

def excess (x y : Code) := rare.any fun v => decide ((tags true y).count v < (tags true x).count v)
def pool := (stock 2 11).filter (fun x => (tags true x).any rare.contains)

def oneMoreCheck (x : Change) :=
 spots (lens 2 11 true) true x ||
 (excess x.1 x.2 && excess x.2 x.1 &&
 (pool.all fun y => pool.all fun z =>
   (score true x.1+score true y != score true x.2+score true z) ||
   copy y z || subcubic x.1 y x.2 z || subcubic x.2 z x.1 y))

set_option maxHeartbeats 20000000
set_option maxRecDepth 50000
set_option Elab.async false

theorem eightTwelve : screen 2 12 true [8]=true := by
 apply Bool.and_eq_true_iff.mpr
 exact ⟨(Bool.and_eq_true_iff.mp edge12).1,by decide +kernel⟩

theorem nineEleven : (moves 2 9).all oneMoreCheck=true := by decide +kernel

theorem inPool {a b c d : Code} (h : excess a c=true) (t : d∈stock 2 11)
 (e : (tags true a++tags true b).Perm (tags true c++tags true d)) : d∈pool := by
 obtain ⟨v,g,k⟩ := List.any_eq_true.mp h
 have z : (tags true a++tags true b).count v=(tags true c++tags true d).count v := by
   rw [List.count_eq_countP,List.count_eq_countP,List.countP_eq_length_filter,List.countP_eq_length_filter]
   exact (e.filter _).length_eq
 rw [List.count_append,List.count_append] at z
 have := of_decide_eq_true k
 have j : v∈tags true d := List.count_pos_iff.mp (by omega)
 exact List.mem_filter.mpr ⟨t,List.any_eq_true.mpr ⟨v,j,by simpa using g⟩⟩

variable {a b : Change}
theorem edgeEleven (x : CappedChange 2 9 a) (y : CappedChange 2 11 b)
 (no : copy b.1 b.2=false)
 (e : (tags true a.1++tags true b.1).Perm (tags true a.2++tags true b.2)) :
 subcubic a.1 b.1 a.2 b.2=true ∨ subcubic a.2 b.2 a.1 b.1=true := by
 have l : b.1∈stock 2 11 := List.mem_filter.mpr ⟨(changeTrees y.1).1,y.2.1⟩
 have r : b.2∈stock 2 11 := List.mem_filter.mpr ⟨(changeTrees y.1).2,y.2.2.1⟩
 rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp nineEleven _ x.mem) with h|h
 · have avoid (z) (g : z∈stock 2 11) :
      (tags true z).filter (lens 2 11 true)=[] := by
     have w := List.all_eq_true.mp (Bool.and_eq_true_iff.mp edge11).1 _ g
     apply List.filter_eq_nil_iff.mpr
     intro v i
     have j := List.all_eq_true.mp w _ i
     intro t
     simp [t] at j
   exact False.elim (exclude _ h (avoid _ l) (avoid _ r) e)
 simp only [Bool.and_eq_true] at h
 have p := inPool h.1.1 r e
 have q := inPool h.1.2 l e.symm
 have t := List.all_eq_true.mp (List.all_eq_true.mp h.2 _ q) _ p
 have v := scorePerm e
 simp only [List.map_append,sumCat] at v
 change score true a.1+score true b.1=score true a.2+score true b.2 at v
 simpa only [v,bne_self_eq_false,no,Bool.false_or,Bool.or_eq_true] using t

theorem cases20 {n m} (x : CappedChange 2 n a) (y : CappedChange 2 m b)
 (v : n+m=20) (ord : n≤m) (ne : copy a.1 b.2=false) (bad : copy b.1 b.2=false)
 (e : (tags true a.1++tags true b.1).Perm (tags true a.2++tags true b.2)) :
 subcubic a.1 b.1 a.2 b.2=true ∨ subcubic a.2 b.2 a.1 b.1=true := by
 by_cases g : 13≤m
 · exact False.elim (outerClear x y v g e)
 rcases (show n=8 ∧ m=12 ∨ n=9 ∧ m=11 ∨ n=10 ∧ m=10 by omega) with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · exact False.elim (viaLens eightTwelve (by simp) x y e)
 · exact edgeEleven x y bad e
 · exact False.elim (noSlot binaryEdge (edgeMem x (by decide) (by decide))
     (edgeMem y.flip (by decide) (by decide))
     (by simp only [x.2.2.2.1,y.2.2.2.2]; omega) ne e)

#print axioms cases20
end Distance.Catalog
