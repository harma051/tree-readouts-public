import CentralForm
import UniqueOrbit
import Eighteen
import CappedLaw
namespace Distance.Tree
open Classical Catalog
noncomputable section
variable {V W D E : Type} {T : Tree V} {U : Tree W} {R : Tree D} {S : Tree E}
 {P Q : List Token}

def HasTable (T : Tree V) (P : List Token) :=
 ∃ x, T.top x ∧ ((T.row (T.ecc x)).map T.raw).Perm P ∧
   ∀ v∈T.row (T.ecc x), T.size v≤18
def Tables (T : Tree V) (U : Tree W) (P Q : List Token) :=
 (T.HasTable P ∧ U.HasTable Q) ∨ (T.HasTable Q ∧ U.HasTable P)

theorem tableData {N : Nat} (c : T.Same U 1) (h : T.nodes.length=N) (posN : 0<N)
 (small : N≤21) (apart : ∀ x z, ¬T.Color U 2 x z) :
 ∃ x y z w, Sides T U N x y z w ∧
   ∀ {P Q}, Pairing P Q ([x,y].map T.raw) ([z,w].map U.raw) → T.Tables U P Q := by
 have pos : T.nodes≠[] := by intro e; rw [e,List.length_nil] at h; omega
 obtain ⟨v,_⟩ := List.exists_mem_of_ne_nil T.nodes pos
 obtain ⟨x,t,_⟩ := T.hasTop v
 have p := fullHistogram (n:=0) c
 have another : ∃ a, T.top a ∧ T.d x a=1 := by
   apply Classical.byContradiction
   intro impossible
   have one (a) (r : T.top a) : a=x := by
     apply Classical.byContradiction
     intro v
     exact impossible ⟨a,r,T.centers t r (Ne.symm v)⟩
   obtain ⟨y,k⟩ := uniqueCenterMatch (n:=0) t one c
   exact apart x y k
 obtain ⟨a,r,g⟩ := another
 have two := (bothCenters t r g).length_eq
 obtain ⟨m,e⟩ := c
 have u := (respectsTop m (fun z => (e z).radius) _).mp t
 have d := (e x).radius
 have sky := T.skyEq (mapped p _ _ (fun _ _ _ _ i => toneHue i)) (T.ecc x)
 have b := topField u d.symm
 rw [←sky] at b
 have l := topWoods (full:=true) t rfl 0
 have q := ((l.trans p).trans (topWoods u d.symm 0).symm).map Prod.fst
 change (((T.row (T.ecc x)).flatMap (T.seeds true)).map Prod.fst).Perm
   (((U.row (T.ecc x)).flatMap (U.seeds true)).map Prod.fst) at q
 rw [T.forgetSeeds,U.forgetSeeds] at q
 have total : (T.blockRows (T.row (T.ecc x))).length=N := by
   rw [←T.forgetSeeds (full:=true),List.length_map]
   exact l.length_eq.trans ((List.length_map _).trans h)
 have reject (z) (i : z∈T.row (T.ecc x)) (w) (j : w∈U.row (T.ecc x))
     (size : T.size z<19) (f : (T.stripRows z).Perm (U.stripRows w)) : False := by
   have s := T.inRow.mp i
   have a := U.inRow.mp j
   have top : T.top z := fun b => by rw [s]; exact t b
   have bot : U.top w := fun b => by rw [a,d]; exact u b
   have sh := topShell top bot (s.trans a.symm) (mapped p _ _ (fun _ _ _ _ h => toneE h)) f
   exact apart z w (fullColor (topContext p top bot
     (s.trans a.symm) (liftStrip (by omega) (s.trans a.symm) (fun _ => sh) f)))
 have bound (v) (i : v∈T.row (T.ecc x)) : T.size v≤16 := by
   obtain ⟨s,f⟩ := extract i
   have len := f.length_eq
   rw [List.length_cons,two] at len
   obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (by simp at len; omega : s.length=1)
   have j := f.mem_iff.mpr (show y∈[v,y] by simp)
   have big : 5≤T.size y := by
     apply Nat.le_of_not_gt
     intro low
     obtain ⟨z,o,both⟩ := tinyMatch (topField t rfl) b q (total ▸ small) y j low
     exact reject y j z o (by omega) both
   have count := (f.symm.flatMap_right T.stripRows).length_eq.trans total
   simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
     stripRows,List.length_map] at count
   unfold size at big ⊢
   omega
 obtain ⟨v,y,z,w,i,j,A⟩ := sortHalves small (topField t rfl) b q two
   (fun z g w j => reject z g w j (by have := bound z g; omega)) total
 refine ⟨v,y,z,w,A,?_⟩
 intro P Q pair
 have lbound (a) (i : a∈T.row (T.ecc x)) : T.size a≤18 := by have := bound a i; omega
 have rbound (a) (k : a∈U.row (U.ecc (m.f x))) : U.size a≤18 := by
   rw [←d] at k
   rcases List.mem_cons.mp (j.mem_iff.mp k) with eq|eq
   · rw [eq,A.short]; exact lbound _ (i.mem_iff.mp (by simp))
   · rw [List.mem_singleton.mp eq,A.long]; exact lbound _ (i.mem_iff.mp (by simp))
 have pack {P Q} (l : ([v,y].map T.raw).Perm P) (r : ([z,w].map U.raw).Perm Q) :
     T.HasTable P ∧ U.HasTable Q :=
   ⟨⟨x,t,(i.symm.map _).trans l,lbound⟩,⟨m.f x,u,by rw [←d]; exact (j.map _).trans r,rbound⟩⟩
 exact pair.imp (fun g => pack g.1 g.2) (fun g => pack g.1 g.2)

theorem firstTables (c : T.Same U 1) (ne : ¬T.Isomorphic U) (h : T.nodes.length=18) :
 T.Tables U pattern9 repeat9 ∨ T.Tables U patternX patternY := by
 obtain ⟨x,y,z,w,A,pack⟩ := tableData c h (by decide) (by decide)
   (disjointAtMinimum (n:=0) c ne h)
 rcases cases18 A.first A.second A.total A.order A.cross A.diff A.balance with (g|g)|(g|g)
 · exact .inl (pack (.inl (firstPattern g)))
 · have f := firstPattern g; exact .inl (pack (.inr ⟨f.2,f.1⟩))
 · exact .inr (pack (.inl (otherPattern g)))
 · have f := otherPattern g; exact .inr (pack (.inr ⟨f.2,f.1⟩))

theorem HasTable.iso (a : T.HasTable P) (b : U.HasTable P) : T.Isomorphic U := by
 obtain ⟨x,t,l,h⟩ := a
 obtain ⟨y,u,r,_⟩ := b
 apply twigIso t u rfl rfl (Nat.le_refl T.nodes.length)
 exact mapped (l.trans r.symm) _ _ (fun v i _ _ e => rawTwig e (h v i) _)

def SamePair (T : Tree V) (U : Tree W) (R : Tree D) (S : Tree E) :=
 (T.Isomorphic R ∧ U.Isomorphic S) ∨ (T.Isomorphic S ∧ U.Isomorphic R)

theorem Tables.samePair (a : T.Tables U P Q) (b : R.Tables S P Q) : T.SamePair U R S := by
 rcases a with ⟨l,r⟩|⟨l,r⟩ <;> rcases b with ⟨i,j⟩|⟨i,j⟩
 · exact .inl ⟨l.iso i,r.iso j⟩
 · exact .inr ⟨l.iso j,r.iso i⟩
 · exact .inr ⟨l.iso j,r.iso i⟩
 · exact .inl ⟨l.iso i,r.iso j⟩

open Examples

/-- The two known examples exhaust all one-round uniform collisions
    of order 18, up to isomorphism and exchanging the sides. -/
theorem exactlyTwo (c : T.Same U 1) (ne : ¬T.Isomorphic U) (h : T.nodes.length=18) :
 T.SamePair U L Examples.R ∨ T.SamePair U X Y := by
 obtain ⟨a,b,i,j,_⟩ := twoPairs
 have l := firstTables sameFive a.2.2.2.2.2.2 a.1
 have r := firstTables sameSeven b.2.2.2.2.2.2 b.1
 have no : ¬L.SamePair Examples.R X Y := fun e => e.elim (fun u => i u.1) (fun u => j u.1)
 have p := firstTables c ne h
 rcases l with s|s <;> rcases r with t|t
 · exact False.elim (no (s.samePair t))
 · exact p.imp (fun v => v.samePair s) (fun v => v.samePair t)
 · exact p.elim (fun v => .inr (v.samePair t)) (fun v => .inl (v.samePair s))
 · exact False.elim (no (s.samePair t))

theorem transferFour (a : T.Isomorphic U) (cap : ∀ v, U.deg v≤4) : ∀ v, T.deg v≤4 := by
 obtain ⟨m,e⟩ := forget (invariant a 1)
 exact fun v => (e v).degree ▸ cap (m.f v)

/-- Starting from eccentricities excludes the diameter-seven pair. -/
theorem onlyFive (c : T.Alike U 1) (ne : ¬T.Isomorphic U) (h : T.nodes.length=18) :
 T.SamePair U L Examples.R := by
 have s : T.Same U 1 := by
   obtain ⟨m,e⟩ := c
   exact ⟨m,fun v => (e v).weaken⟩
 rcases exactlyTwo s ne h with f|g
 · exact f
 have cap : ∀ v, T.deg v≤4 :=
   g.elim (fun u => transferFour u.1 smallDegrees.1) (fun u => transferFour u.1 smallDegrees.2)
 exact False.elim (ne (cappedEC true (by rw [h]; decide) cap c))

#print axioms exactlyTwo
#print axioms onlyFive
end
end Distance.Tree
