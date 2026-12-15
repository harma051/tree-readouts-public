import SmallShape
import CentralCases
namespace Distance.Tree
open Classical Catalog
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {k c : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}

def pattern9 := [token A9,token B9]
def repeat9 := [token C9,token C9]
def patternX := [token eightX,token tenX]
def patternY := [token eightY,token tenY]

theorem firstPattern (h : trio (T.entry x) (T.entry y) (U.entry z) (U.entry w)=true) :
 ([x,y].map T.raw).Perm pattern9 ∧ ([z,w].map U.raw).Perm repeat9 := by
 simp only [trio,Bool.and_eq_true,Bool.or_eq_true,copyToken,tokenEntry] at h
 refine ⟨?_,by simp only [List.map_cons,List.map_nil,h.1.2,h.2]; exact .refl _⟩
 rcases h.1.1 with g|g
 · simp only [List.map_cons,List.map_nil,g.1,g.2]; exact .refl _
 · simp only [List.map_cons,List.map_nil,g.1,g.2]; exact .swap _ _ _

theorem otherPattern (h : arrangement (T.entry x) (T.entry y) (U.entry z) (U.entry w)=true) :
 ([x,y].map T.raw).Perm patternX ∧ ([z,w].map U.raw).Perm patternY := by
 simp only [arrangement,Bool.and_eq_true,copyToken,tokenEntry] at h
 simp only [List.map_cons,List.map_nil,h.1.1.1,h.1.1.2,h.1.2,h.2]
 exact ⟨.refl _,.refl _⟩

/-- Align the two halves by their root records, smaller half first. -/
structure Sides (T : Tree V) (U : Tree W) (N : Nat) (x y : V) (z w : W) : Prop where
 first : (T.entry x,U.entry z)∈changes (T.size x)
 second : (T.entry y,U.entry w)∈changes (T.size y)
 total : T.size x+T.size y=N
 order : T.size x≤T.size y
 short : U.size z=T.size x
 long : U.size w=T.size y
 cross : copy (T.entry x) (U.entry w)=false
 diff : copy (T.entry y) (U.entry w)=false
 balance : (tags true (T.entry x)++tags true (T.entry y)).Perm
   (tags true (U.entry z)++tags true (U.entry w))

theorem sortHalves {N : Nat} (small : N≤21) (a : T.field true k c l) (b : U.field true k c r)
 (p : (T.blockRows l).Perm (U.blockRows r)) (two : l.length=2)
 (no : ∀ x∈l, ∀ y∈r, ¬(T.stripRows x).Perm (U.stripRows y))
 (h : (T.blockRows l).length=N) :
 ∃ x y z w, [x,y].Perm l ∧ r.Perm [z,w] ∧ Sides T U N x y z w := by
 have eq := p.filter (fun z => decide (z.1=k))
 rw [levelRows a,levelRows b] at eq
 have d := mapped eq (fun x => (T.entry x).d) (fun y => (U.entry y).d)
   (fun x i y j e => equalDown (a x i) (b y j) e)
 have len := eq.length_eq
 simp only [List.length_map] at len
 have bad (u) (j : u∈l) (v) (m : v∈r) : copy (T.entry u) (U.entry v)=false :=
   Bool.eq_false_iff.mpr (fun t => no u j v m (copyRows (a u j) (b v m) t))
 have both := ((tagTransport a).trans (p.map _)).trans (tagTransport b).symm
 have lc := smallCodes (show (T.blockRows l).length≤21 by omega)
 have rc := smallCodes (show (U.blockRows r).length≤21 by rw [←p.length_eq,h]; exact small)
 obtain ⟨s,u,ord⟩ := Catalog.sort l T.size
 obtain ⟨x,y,rfl⟩ := pairList (u.length_eq.trans two)
 have i : x∈l := u.mem_iff.mp (by simp)
 have j : y∈l := u.mem_iff.mp (by simp)
 obtain ⟨z,t,v,e,f⟩ := takeMatch ((u.map _).trans d)
 have tlen := v.length_eq
 rw [List.length_cons,←len,two] at tlen
 obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (by omega : t.length=1)
 have m : z∈r := v.mem_iff.mpr (by simp)
 have n : w∈r := v.mem_iff.mpr (by simp)
 have g : (T.entry y).d=(U.entry w).d := by simpa using f
 have matchSize (a) (o : a∈l) (b) (k : b∈r) (q : (T.entry a).d=(U.entry b).d) :
     U.entry b∈trees (T.size a) := by
   rw [←(lc _ o).2,q,(rc _ k).2]
   exact (rc _ k).1
 have A := changeAt (lc x i).1 (matchSize x i z m e) e (bad x i z m)
 have B := changeAt (lc y j).1 (matchSize y j w n g) g (bad y j w n)
 have balance := ((u.flatMap_right _).trans both).trans (v.flatMap_right _)
 simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at balance
 have sum := (u.flatMap_right T.stripRows).length_eq.trans h
 simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
   stripRows,List.length_map] at sum
 have order := (List.pairwise_cons.mp ord).1 y List.mem_cons_self
 refine ⟨x,y,z,w,u,v,A,B,sum,order,?_,?_,bad x i w n,bad y j w n,balance⟩
 · rw [←(lc x i).2,←(rc z m).2,e]
 · rw [←(lc y j).2,←(rc w n).2,g]

end
end Distance.Tree
