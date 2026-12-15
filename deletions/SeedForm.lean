import BranchShapes
namespace Distance
open Classical Catalog
noncomputable section

def Pairing {D : Type} (P Q l r : List D) :=
 (l.Perm P ∧ r.Perm Q) ∨ (l.Perm Q ∧ r.Perm P)

namespace Catalog
theorem nineMove {bi : Bool} (test : checkPairs bi 10 (changes 9)=true) {a b c d : Code}
 (x : (a,c)∈changes 9) (y : (d,b)∈changes 9)
 (no : copy a d=false)
 (p : (tags bi a++tags bi b).Perm (tags bi c++tags bi d)) :
 trio a b c d=true ∨ trio c d a b=true := by
 have e := scorePerm p
 simp only [List.map_append,sumCat] at e
 have k : direction bi (a,c)=direction bi (d,b) := by
   change score bi a+score bi b=score bi c+score bi d at e
   simp only [direction]
   split <;> split <;> omega
 have h := sameSlot test x y k
 simpa only [compatible,k,bne_self_eq_false,Bool.false_or,no,special,Bool.or_eq_true] using h
end Catalog

namespace Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {k c : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}

theorem trioForm (h : trio (T.entry x) (T.entry y) (U.entry z) (U.entry w)=true) (i) :
 ([x,y].map (T.twig i)).Perm [Crown.A i,Crown.B i] ∧
 ([z,w].map (U.twig i)).Perm [Crown.C i,Crown.C i] := by
 simp only [trio,Bool.and_eq_true,Bool.or_eq_true] at h
 refine ⟨?_,by simp [U.readC h.1.2,U.readC h.2]⟩
 rcases h.1.1 with g|g
 · simp [T.readA g.1,T.readB g.2]
 · simp only [List.map_cons,List.map_nil,T.readB g.1,T.readA g.2]
   exact .swap _ _ _

theorem tagTransport {bi} (a : T.field bi k c l) :
 (l.flatMap (fun x => tags bi (T.entry x))).Perm ((T.blockRows l).map (read bi k c)) := by
 unfold blockRows; rw [List.map_flatMap]
 exact transport (List.Perm.refl (l.map id)) _ _ (by
   intro x u y v e; change x=y at e; subst y; exact allTags (a _ u))

theorem changeAt {a b : Code} {n : Nat} (u : a∈trees n) (v : b∈trees n)
 (h : a.d=b.d) (ne : copy a b=false) : (a,b)∈changes n := by
 apply changeMem u v h
 intro e
 rw [copy,beq_iff_eq.mpr h,List.isPerm_iff.mpr e] at ne
 contradiction

theorem pairList {D : Type} {s : List D} (h : s.length=2) : ∃ a b, s=[a,b] := by
 cases s with
 | nil => contradiction
 | cons a s =>
   rw [List.length_cons] at h
   obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (by omega : s.length=1)
   exact ⟨a,b,rfl⟩

theorem seedForm (a : T.field false k c l) (b : U.field false k c r)
 (p : (T.blockRows l).Perm (U.blockRows r)) (many : 2≤l.length)
 (no : ∀ x∈l, ∀ y∈r, ¬(T.stripRows x).Perm (U.stripRows y))
 (h : (T.blockRows l).length=18) (i : Nat) :
 Pairing [Crown.A i,Crown.B i] [Crown.C i,Crown.C i] (l.map (T.twig i)) (r.map (U.twig i)) := by
 have eq := p.filter (fun z => decide (z.1=k))
 rw [levelRows a,levelRows b] at eq
 have d := mapped eq (fun x => (T.entry x).d) (fun y => (U.entry y).d)
   (fun x i y j e => equalDown (a x i) (b y j) e)
 have len := eq.length_eq
 simp only [List.length_map] at len
 have left := billRoots a b p many no
 have right := billRoots b a p.symm (by omega) (fun x s y t f => no y t x s f.symm)
 split at left
 case isFalse => omega
 case isTrue L =>
   split at right
   case isFalse => have := p.length_eq; omega
   case isTrue R =>
     have lc (v) (e : v∈l) : T.entry v∈trees 9 := L.2 rfl v e ▸ (T.catalogued v).1
     have rc (v) (e : v∈r) : U.entry v∈trees 9 := R.2 rfl v e ▸ (U.catalogued v).1
     have bad (u) (j : u∈l) (v) (m : v∈r) : copy (T.entry u) (U.entry v)=false :=
       Bool.eq_false_iff.mpr (fun t => no u j v m (copyRows (a u j) (b v m) t))
     have both := ((tagTransport a).trans (p.map _)).trans (tagTransport b).symm
     obtain ⟨x,y,rfl⟩ := pairList L.1
     obtain ⟨z,t,j,e,f⟩ := takeMatch d
     have tlen := j.length_eq
     rw [List.length_cons,←len] at tlen
     obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (by simp at tlen; omega : t.length=1)
     have u : z∈r := j.mem_iff.mpr (by simp)
     have v : w∈r := j.mem_iff.mpr (by simp)
     have g := changeAt (lc x (by simp)) (rc z u) e (bad x (by simp) z u)
     have b' := bad y (by simp) w v
     have q : (U.entry w).d=(T.entry y).d := by simpa using f.symm
     have m := changeAt (rc w v) (lc y (by simp)) q (by
       simp only [copy,beq_iff_eq.mpr q,beq_iff_eq.mpr q.symm,Bool.true_and] at b' ⊢
       exact Bool.eq_false_iff.mpr (fun h => Bool.eq_false_iff.mp b'
         (List.isPerm_iff.mpr (List.isPerm_iff.mp h).symm)))
     have z' := both.trans (j.flatMap_right _)
     simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at z'
     rcases nineMove allNine g m (bad _ (by simp) _ v) z' with s|s
     · have t := trioForm s i
       exact .inl ⟨t.1,(j.map _).trans t.2⟩
     · have t := trioForm s i
       exact .inr ⟨t.2,(j.map _).trans t.1⟩

#print axioms seedForm
end Tree
end
end Distance
