import Eleven
import CappedGap
import TwoTables
import WalkTransport
namespace Distance.Tree
open Classical Catalog
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {x y : V} {z w : W}

def cubicLeft := [token (nineWith insertA),token (elevenWith insertB)]
def cubicRight := [token (nineWith insertB),token (elevenWith insertA)]

theorem cubicPattern (h : subcubic (T.entry x) (T.entry y) (U.entry z) (U.entry w)=true) :
 ([x,y].map T.raw).Perm cubicLeft ∧ ([z,w].map U.raw).Perm cubicRight := by
 simp only [subcubic,Bool.and_eq_true,copyToken,tokenEntry] at h
 simp only [List.map_cons,List.map_nil,h.1.1.1,h.1.1.2,h.1.2,h.2]
 exact ⟨.refl _,.refl _⟩

theorem cubicTables (cap : ∀ v, T.deg v≤3) (c : T.Same U 1) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=20) : T.Tables U cubicLeft cubicRight := by
 obtain ⟨other,_,_⟩ := readCap (n:=0) false cap c ne
 have len := (fullHistogram (n:=0) c).length_eq
 simp only [List.length_map] at len
 obtain ⟨a,b,i,j,A,pack⟩ := tableData c h (by decide) (by decide)
   (cappedApart (n:=0) false cap c ne h)
 have change (x : V) (v : W) (p : (T.entry x,U.entry v)∈changes (T.size x))
     (eq : U.size v=T.size x) (g : T.size x<20) :
     CappedChange 2 (T.size x) (T.entry x,U.entry v) := by
   have lo := atLeast p
   exact ⟨p,T.thinEntry cap (by omega),U.thinEntry other (by omega),
     residue (changeTrees p).1 lo (by omega),residue (changeTrees p).2 lo (by omega)⟩
 have := A.total
 have := atLeast A.first
 have := atLeast A.second
 have l := change a i A.first A.short (by omega)
 have r := change b j A.second A.long (by omega)
 rcases cases20 l r A.total A.order A.cross A.diff A.balance with g|g
 · exact pack (.inl (cubicPattern g))
 · have f := cubicPattern g
   exact pack (.inr ⟨f.2,f.1⟩)

/-- Every smallest subcubic distance-table collision is the same
    9+11 example, up to isomorphism and swapping the two trees. -/
theorem uniqueTwenty (cap : ∀ v, T.deg v≤3) (c : T.Same U 1) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=20) : T.SamePair U Examples.twentyL Examples.twentyR := by
 obtain ⟨l,_,p,_,_,_,s,_,b⟩ := Examples.twenty
 exact (cubicTables cap c ne h).samePair (cubicTables p s b l)

/-- Under a degree-four cap only the diameter-seven solution survives. -/
theorem uniqueFour (cap : ∀ v, T.deg v≤4) (c : T.Same U 1) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=18) : T.SamePair U Examples.X Examples.Y := by
 rcases exactlyTwo c ne h with (⟨p,_⟩|⟨p,_⟩)|q
 · have b := transferFour p.back cap (.inl none)
   exact False.elim ((by decide +kernel : ¬Examples.L.deg (.inl none)≤4) b)
 · have b := transferFour p.back cap (.inl none)
   exact False.elim ((by decide +kernel : ¬Examples.R.deg (.inl none)≤4) b)
 · exact q

#print axioms uniqueTwenty
end
end Distance.Tree
