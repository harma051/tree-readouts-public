import OddInterior
import TripleInterior
import Clashes

namespace Distance.Catalog
open Classical

theorem pair19 {n m : Nat} {x y : Change} (a : x∈changes n) (b : y∈changes m)
 (u : n≤m) (v : n+m=19) : Clears false x y := by
 have l := atLeast a
 have pass : catches19 m=true := by
   have h := oddOthers
   simp only [Bool.and_eq_true] at h
   rcases (show m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 by omega) with rfl|rfl|rfl|rfl|rfl
   · exact oddIn10
   · exact oddIn11
   · exact h.1.1
   · exact h.1.2
   · exact h.2
 unfold catches19 at pass
 rw [show 19-m=n by omega] at pass
 have ok (s) (e : s∈trees m) : (tags false s).filter (screen19 m)=[] := by
   apply List.filter_eq_nil_iff.mpr
   intro i j
   by_cases h : m=10 ∨ m=11
   · have w : (trees m).all (clear19 m)=true := by rcases h with rfl|rfl; exact oddOut10;exact oddOut11
     have t := List.all_eq_true.mp w s e
     unfold clear19 at t
     simpa using List.all_eq_true.mp t i j
   have g := accepts_large e (by omega) false j
   have reject : ¬ (!accepts m false i)=true := by rw [g];decide
   rcases (show m=12 ∨ m=13 ∨ m=14 by omega) with rfl|rfl|rfl <;> exact reject
 obtain ⟨p,q⟩ := changeTrees b
 exact exclude _ (List.all_eq_true.mp pass x a) (ok _ p) (ok _ q)
#print axioms pair19

theorem mass19 {l : List Swap} (many : 2≤l.length)
 (valid : ∀ x∈l, x.2∈changes x.1)
 (no : ∀ x∈l, ∀ y∈l, copy x.2.1 y.2.2=false)
 (balance : (l.flatMap (left false)).Perm (l.flatMap (right false))) :
 (l.map Prod.fst).sum ≠ 19 := by
 intro small
 obtain ⟨s,p,h⟩ := sort l Prod.fst
 rw [←sumPerm p] at small
 rw [←p.length_eq] at many
 have a (x) (u : x∈s) := valid x (p.mem_iff.mp u)
 have ne (x) (u : x∈s) (y) (v : y∈s) := no x (p.mem_iff.mp u) y (p.mem_iff.mp v)
 have eq := ((p.flatMap_right _).trans balance).trans (p.flatMap_right _).symm
 clear valid no balance p
 match s with
 | [] | [_] => simp at many
 | [x,y] =>
   simp at small
   simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at eq
   exact pair19 (a x (by simp)) (a y (by simp)) ((List.pairwise_cons.mp h).1 _ List.mem_cons_self) small eq
 | [x,y,z] =>
   simp at small
   simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at eq
   have u := List.pairwise_cons.mp h
   have v := triple19 (a x (by simp)) (a y (by simp)) (a z (by simp))
     (u.1 _ List.mem_cons_self) ((List.pairwise_cons.mp u.2).1 _ List.mem_cons_self) (by omega) eq
   simp [ne x (by simp) y (by simp),ne x (by simp) z (by simp),
     ne y (by simp) x (by simp),ne y (by simp) z (by simp),
     ne z (by simp) x (by simp),ne z (by simp) y (by simp)] at v
 | x::y::z::w::r =>
   have := atLeast (a x (by simp))
   have := atLeast (a y (by simp))
   have := atLeast (a z (by simp))
   have := atLeast (a w (by simp))
   simp only [List.map_cons,List.sum_cons] at small
   omega
end Distance.Catalog
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}

open Catalog
variable {c : Nat}

theorem good19 (h : (T.blockRows l).length=19) : Good T.entry T.size l := by
 intro x u
 obtain ⟨a,b,_⟩ := T.catalogued x
 refine ⟨a,?_⟩
 rw [b,T.downMod]
 obtain ⟨t,p⟩ := extract u
 have e := (p.flatMap_right T.stripRows).length_eq
 rw [List.flatMap_cons,List.length_append,show (T.stripRows x).length=T.size x by
     unfold stripRows size; rw [List.length_map]] at e
 unfold blockRows at h
 exact Nat.mod_eq_of_lt (by omega)

theorem bill19 (a : T.field false k c l) (b : U.field false k c r)
 (p : (T.blockRows l).Perm (U.blockRows r)) (many : 2≤l.length)
 (no : ∀ x∈l, ∀ y∈r, ¬(T.stripRows x).Perm (U.stripRows y)) :
 (T.blockRows l).length≠19 := by
 intro size
 have eq := p.filter (fun z => decide (z.1=k))
 rw [levelRows a,levelRows b] at eq
 have d := mapped eq (fun x => (T.entry x).d) (fun y => (U.entry y).d)
   (fun x i y j e => equalDown (a x i) (b y j) e)
 have tagsEq := ((tagTransport a).trans (p.map _)).trans (tagTransport b).symm
 have bad (x) (i : x∈l) (y) (j : y∈r) : copy (T.entry x) (U.entry y)=false :=
   Bool.eq_false_iff.mpr (fun t => no x i y j (copyRows (a x i) (b y j) t))
 obtain ⟨s,w,u,v,pl,pr⟩ := combine false (good19 size) (good19 (p.length_eq.symm.trans size)) bad d
 apply mass19 (l:=s) (by omega) (fun x i => (v x i).1) _ ((pl.trans tagsEq).trans pr.symm)
 · rw [u]
   unfold blockRows at size
   rw [flatLength] at size
   simpa only [stripRows,List.length_map,Tree.size] using size
 · intro x i y j
   obtain ⟨a,m,t⟩ := (v x i).2.1
   obtain ⟨b,n,e⟩ := (v y j).2.2
   rw [t,e]; exact bad a m b n

theorem noNineteen (a : T.field false k c l) (b : U.field false k c r)
 (ext : T.Exterior U true l r)
 (e : (T.woods true 0 l).Perm (U.woods true 0 r)) (many : 2≤l.length)
 (no : ∀ x∈l, ∀ y∈r, ¬(T.bundle true 0 x).Perm (U.bundle true 0 y)) :
 (T.woods true 0 l).length≠19 := by
 intro size
 have p := e.map Prod.fst
 change ((l.flatMap (T.seeds true)).map Prod.fst).Perm ((r.flatMap (U.seeds true)).map Prod.fst) at p
 rw [T.forgetSeeds,U.forgetSeeds] at p
 have h : (T.blockRows l).length=19 := by
   rw [←T.forgetSeeds (full:=true),List.length_map]
   exact size
 apply bill19 a b p many _ h
 intro x i y j q
 obtain ⟨s,w⟩ := extract i
 have u := w.length_eq
 rw [List.length_cons] at u
 obtain ⟨v,g⟩ := List.exists_mem_of_ne_nil s (by intro t;rw [t,List.length_nil] at u;omega)
 have := T.insideCost g 0
 have := T.trimToneLen (full:=true) 0 v
 have t : T.size x+(T.woods true 0 s).length=(T.woods true 0 l).length := by
   rw [woods,woods,(w.flatMap_right _).length_eq,List.flatMap_cons,List.length_append,T.bundleLen]
 exact no x i y j (liftStrip (by omega) ((a _ i).1.trans (b _ j).1.symm) (ext x i y j q) q)

#print axioms noNineteen
end
end Distance.Tree
