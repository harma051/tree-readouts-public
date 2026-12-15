import LensTwelve
import NoTriple
import Buckets
namespace Distance.Catalog
variable {b q n : Nat} {a c : Change} {bi : Bool} {ns : List Nat}

def CappedChange (b n : Nat) (x : Change) :=
 x∈changes n ∧ thin b x.1=true ∧ thin b x.2=true ∧ x.1.d%31=n ∧ x.2.d%31=n

theorem CappedChange.mem (h : CappedChange b n a) : a∈moves b n := moveMem h.1 h.2.1 h.2.2.1
theorem CappedChange.flip (h : CappedChange b n a) : CappedChange b n (a.2,a.1) :=
 ⟨reverseMove h.1,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩

theorem CappedChange.wide (h : CappedChange 2 n a) : CappedChange 3 n a := by
 have u (x) (e : thin 2 x=true) : thin 3 x=true := by
   apply List.all_eq_true.mpr
   intro z g
   have w := List.all_eq_true.mp e _ g
   unfold slim at *
   exact decide_eq_true (by have := of_decide_eq_true w; omega)
 exact ⟨h.1,u _ h.2.1,u _ h.2.2.1,h.2.2.2⟩

def Clears (bi : Bool) (a c : Change) :=
 ¬(tags bi a.1++tags bi c.1).Perm (tags bi a.2++tags bi c.2)

theorem exclude (p : Row → Bool) (hit : spots p bi a=true)
 (u : (tags bi c.1).filter p=[]) (v : (tags bi c.2).filter p=[]) : Clears bi a c := by
 intro e
 have f := e.filter p
 rw [List.filter_append,List.filter_append,u,v,List.append_nil,List.append_nil] at f
 simp only [spots,List.isPerm_iff.mpr f] at hit
 contradiction

theorem viaLens (test : screen b q bi ns=true) (i : n∈ns)
 (x : CappedChange b n a) (y : CappedChange b q c) : Clears bi a c := by
 obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp test
 have ok (z) (m : z∈trees q) (f : thin b z=true) :
     (tags bi z).filter (lens b q bi)=[] := by
   have w := List.all_eq_true.mp h _ (List.mem_filter.mpr ⟨m,f⟩)
   apply List.filter_eq_nil_iff.mpr
   intro v g
   have e := List.all_eq_true.mp w _ g
   intro t
   simp [t] at e
 have u := changeTrees y.1
 exact exclude (lens b q bi) (List.all_eq_true.mp (List.all_eq_true.mp t _ i) _ x.mem)
   (ok _ u.1 y.2.1) (ok _ u.2 y.2.2.1)

theorem viaRange (test : remote b q bi ns=true) (i : n∈ns)
 (x : CappedChange b n a) (y : CappedChange b q c) : Clears bi a c := by
 have pos := atLeast y.1
 have ok (z) (m : z∈trees q) :
     (tags bi z).filter (fun v => !accepts q bi v)=[] := by
   apply List.filter_eq_nil_iff.mpr
   intro v g
   simp [accepts_large m (by omega) bi g]
 have u := changeTrees y.1
 exact exclude _ (List.all_eq_true.mp (List.all_eq_true.mp test _ i) _ x.mem) (ok _ u.1) (ok _ u.2)

theorem edgeMem (h : CappedChange 2 n a) (l : 8≤n) (u : n≤10) : a∈edgeStock := by
 unfold edgeStock
 rcases (show n=8 ∨ n=9 ∨ n=10 by omega) with rfl|rfl|rfl <;> simp [h.mem]

theorem centerClear (x : CappedChange 2 n a) (y : CappedChange 2 q c)
 (no : copy a.1 c.2=false) (l : n≤q) (low : 18≤n+q) (high : n+q≤19) : Clears true a c := by
 have := atLeast x.1
 by_cases k : q≤10
 · exact fun p => noSlot binaryEdge (edgeMem x (by omega) (by omega))
     (edgeMem y.flip (by omega) k) (by simp only [x.2.2.2.1,y.2.2.2.2]; omega) no p
 rcases (show q=11 ∨ q=12 ∨ q=13 ∨ q=14 by omega) with rfl|rfl|rfl|rfl
 · exact viaLens edge11 (by simp; omega) x y
 · exact viaLens edge12 (by simp; omega) x y
 · exact viaRange rim13 (by simp; omega) x y
 · exact viaRange rim14 (by simp; omega) x y

theorem wideClear (x : CappedChange 3 n a) (y : CappedChange 3 q c)
 (no : copy a.1 c.2=false) (l : n≤q) (low : 18≤n+q) (high : n+q≤19) : Clears false a c := by
 have := atLeast x.1
 rcases (show q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
 · obtain rfl : n=9 := by omega
   exact fun p => noSlot ternaryNine x.mem y.flip.mem (by simp) no p
 · exact viaLens lens10 (by simp; omega) x y
 · exact viaLens lens11 (by simp; omega) x y
 · exact viaRange wide12 (by simp; omega) x y
 · exact viaRange wide13 (by simp; omega) x y
 · exact viaRange wide14 (by simp; omega) x y

theorem narrowClear (x : CappedChange 2 n a) (y : CappedChange 2 q c)
 (no : copy a.1 c.2=false) (l : n≤q) (low : 18≤n+q) (high : n+q≤21) : Clears false a c := by
 have := atLeast x.1
 by_cases j : n+q≤19
 · exact wideClear x.wide y.wide no l low j
 rcases (show q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · obtain rfl : n=10 := by omega
   exact fun p => noSlot binaryTen x.mem y.flip.mem (by simp) no p
 · exact viaLens small11 (by simp; omega) x y
 · exact viaLens small12 (by simp; omega) x y
 · exact viaRange far13 (by simp; omega) x y
 · exact viaRange far14 (by simp; omega) x y
 · exact viaRange far15 (by simp; omega) x y
 · exact viaRange far16 (by simp; omega) x y

end Distance.Catalog
