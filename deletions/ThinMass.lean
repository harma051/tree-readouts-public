import PairScreens
namespace Distance.Catalog
open Tree

/-- At the central edge in the binary case the first cost drops to 20.
    The central case for degree four is handled by the old bound 18. -/
def ticket (wide bi : Bool) :=
 if bi then (if wide then 18 else 20) else quota wide 1

theorem thinMass {l : List Swap} (wide bi : Bool)
 (many : 2≤l.length)
 (valid : ∀ x∈l, CappedChange (slots wide) x.1 x.2)
 (no : ∀ x∈l, ∀ y∈l, copy x.2.1 y.2.2=false)
 (balance : (l.flatMap (left bi)).Perm (l.flatMap (right bi))) :
 ticket wide bi≤(l.map Prod.fst).sum := by
 have lower : 18≤(l.map Prod.fst).sum := by
   have u := mass bi many (fun x h => (valid x h).1) no balance
   split at u <;> omega
 apply Nat.le_of_not_gt
 intro small
 have upper : (l.map Prod.fst).sum≤21 := by
   have t : ticket wide bi≤22 := by cases wide <;> cases bi <;> decide
   omega
 obtain ⟨s,p,h⟩ := sort l Prod.fst
 rw [←sumPerm p] at lower small upper
 rw [←p.length_eq] at many
 have a (x) (u : x∈s) := valid x (p.mem_iff.mp u)
 have ne (x) (u : x∈s) (y) (v : y∈s) := no x (p.mem_iff.mp u) y (p.mem_iff.mp v)
 have eq := ((p.flatMap_right _).trans balance).trans (p.flatMap_right _).symm
 clear valid no balance p
 match s with
 | [] | [_] => simp at many
 | [x,y] =>
   have A := a x (by simp)
   have B := a y (by simp)
   have order := (List.pairwise_cons.mp h).1 _ List.mem_cons_self
   have bad := ne x (by simp) y (by simp)
   simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at small upper lower
   simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at eq
   cases wide <;> cases bi
   · exact narrowClear A B bad order lower upper eq
   · change x.1+y.1<20 at small
     exact centerClear A B bad order lower (by omega) eq
   · change x.1+y.1<20 at small
     exact wideClear A B bad order lower (by omega) eq
   · change x.1+y.1<18 at small; omega
 | x::y::z::r =>
   exact noThree (by simp) (fun u i => (a u i).1) (List.pairwise_cons.mp h).1 upper ne eq

end Distance.Catalog

namespace Distance.Tree
open Classical Catalog
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W}
 {bi : Bool} {k c : Nat} {l : List V} {r : List W}

theorem smallCodes (h : (T.blockRows l).length≤21) : Good T.entry T.size l := by
 intro x u
 obtain ⟨a,b,d⟩ := T.catalogued x
 refine ⟨a,?_⟩
 rw [b,T.downMod]
 obtain ⟨t,p⟩ := extract u
 have e := (p.flatMap_right T.stripRows).length_eq
 rw [List.flatMap_cons,List.length_append,stripRows,List.length_map] at e
 unfold blockRows at h
 unfold size; exact Nat.mod_eq_of_lt (by omega)

theorem residue {a : Code} {n} (h : a∈trees n) (pos : 5≤n) (small : n≤21) : a.d%31=n := by
 obtain ⟨x,j,rfl⟩ := List.mem_map.mp h
 have p := (growRange (genRange j)).1.1
 rw [Nat.sub_add_cancel (by omega : 1≤n),Nat.mod_eq_of_lt (by omega : n<31)] at p
 exact p

theorem tinyMatch (a : T.field bi k c l) (b : U.field bi k c r)
 (p : (T.blockRows l).Perm (U.blockRows r)) (h : (T.blockRows l).length≤21)
 (x) (u : x∈l) (small : T.size x<5) :
 ∃ y∈r, (T.stripRows x).Perm (U.stripRows y) := by
 have eq := p.filter (fun z => decide (z.1=k))
 rw [levelRows a,levelRows b] at eq
 obtain ⟨y,i,g⟩ := List.mem_map.mp (eq.mem_iff.mp (List.mem_map.mpr ⟨x,u,rfl⟩))
 have e := equalDown (a x u) (b y i) g.symm
 have C := smallCodes h x u
 have D := smallCodes (show (U.blockRows r).length≤21 by rwa [←p.length_eq]) y i
 have t : U.size y=T.size x := by rw [←C.2,←D.2,e]
 refine ⟨y,i,copyRows (a x u) (b y i) ?_⟩
 by_cases v : (T.entry x).rows.Perm (U.entry y).rows
 · rw [copy,beq_iff_eq.mpr e,List.isPerm_iff.mpr v]; rfl
 have w := atLeast (changeMem C.1 (t ▸ D.1) e v)
 omega

theorem capAt (wide bi : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (cap' : ∀ w, U.deg w≤slots wide+1)
 (big : 18≤T.nodes.length) (big' : 18≤U.nodes.length) :
 ChargeAt T U true 0 (ticket wide bi) bi := by
 intro k c l r a b ext lo many no
 have p := lo.map Prod.fst
 change ((l.flatMap (T.seeds true)).map Prod.fst).Perm ((r.flatMap (U.seeds true)).map Prod.fst) at p
 rw [T.forgetSeeds,U.forgetSeeds] at p
 change ticket wide bi≤(l.flatMap (T.seeds true)).length
 rw [←List.length_map (f:=Prod.fst),T.forgetSeeds]
 apply Nat.le_of_not_gt
 intro h
 have small : (T.blockRows l).length≤21 := by
   have t : ticket wide bi≤22 := by cases wide <;> cases bi <;> decide
   omega
 have large (x) (u : x∈l) : 5≤T.size x := by
   apply Nat.le_of_not_gt
   intro o
   obtain ⟨y,i,v⟩ := tinyMatch a b p small x u o
   exact no x u y i (liftStrip (by omega) ((a _ u).1.trans (b _ i).1.symm) (ext x u y i v) v)
 have bound (x) (u : x∈l) : T.size x≤16 := by
   obtain ⟨s,w⟩ := extract u
   have len := w.length_eq
   cases s with
   | nil => simp at len; omega
   | cons y s =>
     have lo' := large y (w.mem_iff.mpr (by simp))
     have e := (w.flatMap_right T.stripRows).length_eq
     simp only [List.flatMap_cons,List.length_append,stripRows,List.length_map] at e
     unfold blockRows at small
     unfold size at *
     omega
 have bad (x) (u : x∈l) (y) (i : y∈r) : copy (T.entry x) (U.entry y)=false := by
   apply Bool.eq_false_iff.mpr
   intro z
   have v := copyRows (a _ u) (b _ i) z
   exact no x u y i (liftStrip (by have := bound x u; omega)
     ((a _ u).1.trans (b _ i).1.symm) (ext x u y i v) v)
 have eq := p.filter (fun z => decide (z.1=k))
 rw [levelRows a,levelRows b] at eq
 have d := mapped eq (fun x => (T.entry x).d) (fun y => (U.entry y).d)
   (fun x i y j e => equalDown (a x i) (b y j) e)
 have good := smallCodes small
 have good' := smallCodes (show (U.blockRows r).length≤21 by rwa [←p.length_eq])
 obtain ⟨s,w,v,ok,left,right⟩ := combine bi good good' bad d
 have total := ((tagTransport a).trans (p.map _)).trans (tagTransport b).symm
 have bill : ticket wide bi≤(s.map Prod.fst).sum := by
   refine thinMass wide bi (by omega) ?_ ?_ ((left.trans total).trans right.symm)
   · intro z i
     obtain ⟨g,⟨x,j,f⟩,y,t,rh⟩ := ok z i
     have ge := atLeast g
     have m : z.1≤21 := by
       obtain ⟨u,a⟩ := extract i
       have sum := sumPerm a Prod.fst
       rw [v,List.map_cons,List.sum_cons] at sum
       unfold blockRows at small
       rw [flatLength] at small
       simp only [stripRows,List.length_map] at small
       unfold size at sum; omega
     have P := residue (changeTrees g).1 ge m
     have Q := residue (changeTrees g).2 ge m
     refine ⟨g,?_,?_,P,Q⟩
     · rw [f]; exact T.thinEntry cap (by have := bound _ j; omega)
     · have yy : U.size y=T.size x := by rw [←(good' _ t).2,←(good _ j).2,←f,←rh,P,Q]
       rw [rh]; exact U.thinEntry cap' (by have := bound _ j; omega)
   · intro z i t j
     obtain ⟨x,m,q⟩ := (ok z i).2.1
     obtain ⟨y,o,g⟩ := (ok t j).2.2
     rw [q,g]; exact bad x m y o
 rw [v] at bill
 unfold blockRows at h
 rw [flatLength] at h
 simp only [stripRows,List.length_map] at h
 exact Nat.not_le_of_gt h bill

#print axioms capAt
end
end Distance.Tree
