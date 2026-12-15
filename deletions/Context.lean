import Coverage
namespace Distance.Tree
open Catalog Classical
noncomputable section
variable {V W : Type} (T : Tree V) {U : Tree W}

def stripRows (x) := (T.sub x).map T.hue
def blockRows (l : List V) := l.flatMap T.stripRows
def site (bi : Bool) (k c : Nat) (x) := T.ecc x=k ∧ T.sourceAt bi x=c
def field (bi : Bool) (k c : Nat) (l : List V) := ∀ x∈l, T.site bi k c x

variable {T} {x : V} {y : W} {bi : Bool} {k c : Nat} {l : List V} {r : List W}

theorem decode {z} (h : T.site bi k c x) (e : z∈T.sub x) :
 let row := adjust bi (T.entry x).d (T.recordAt x z)
 row=read bi k c (T.hue z) ∧ k≤T.ecc z ∧
 32^(T.ecc z-k)*c=T.radial z+rate bi*row.2 := by
 have p := T.subMem.mp e
 have w := T.adjusted bi p
 have j : T.ecc z=k+T.d x z := by rw [←h.1]; exact p.symm
 dsimp only
 rw [(T.catalogued x).2.1]
 rw [h.2] at w
 refine ⟨?_,by omega,by rwa [show T.ecc z-k=T.d x z by omega]⟩
 have v := oneValue (k:=k) j w
 change read bi k c (T.hue z)=_ at v
 rw [v]
 obtain ⟨f,t,_⟩ := T.coded p
 rw [t]; cases bi <;> rfl

theorem allTags (h : T.site bi k c x) :
 (tags bi (T.entry x)).Perm ((T.stripRows x).map (read bi k c)) := by
 apply ((T.catalogued x).2.2.map (adjust bi (T.entry x).d)).trans
 unfold rowsOf stripRows
 rw [List.map_map,List.map_map,List.map_congr_left (f:=adjust bi (T.entry x).d ∘ T.recordAt x)
    (g:=read bi k c ∘ T.hue) (fun _ e => (decode h e).1)]

theorem singleRead (h : T.site bi k c x) {z} (a : z∈T.stripRows x) :
 k≤z.1 ∧ z.2≤32^(z.1-k)*c ∧ rate bi ∣ 32^(z.1-k)*c-z.2 := by
 obtain ⟨v,i,rfl⟩ := List.mem_map.mp a
 obtain ⟨_,w,t⟩ := decode h i
 refine ⟨w,show T.radial v≤_ by unfold hue; dsimp; omega,?_⟩
 change rate bi ∣ 32^(T.ecc v-k)*c-T.radial v
 rw [t,Nat.add_sub_cancel_left]; exact Nat.dvd_mul_right _ _

theorem copyRows (a : T.site bi k c x) (b : U.site bi k c y)
 (e : copy (T.entry x) (U.entry y)=true) : (T.stripRows x).Perm (U.stripRows y) := by
 obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
 have s : (tags bi (T.entry x)).Perm (tags bi (U.entry y)) := by
   unfold tags; rw [beq_iff_eq.mp p]; exact (List.isPerm_iff.mp q).map _
 have v := ((allTags a).symm.trans s).trans (allTags b)
 have z := mapped v id id (by
   intro i u j w h
   obtain ⟨f,l,m⟩ := singleRead a u
   obtain ⟨g,t,r⟩ := singleRead b w
   exact uniqueValue f g l t m r h)
 simpa using z

theorem field.good (_h : T.field bi k c l) (s : (T.blockRows l).length<19) :
 Good T.entry T.size l := by
 intro x u
 obtain ⟨a,b,d⟩ := T.catalogued x
 refine ⟨a,?_⟩
 rw [b,T.downMod]
 obtain ⟨t,p⟩ := extract u
 have e := (p.flatMap_right T.stripRows).length_eq
 rw [List.flatMap_cons,List.length_append,show (T.stripRows x).length=T.size x by
     unfold stripRows size; rw [List.length_map]] at e
 unfold blockRows at s
 exact Nat.mod_eq_of_lt (by omega)

theorem levelRows (h : T.field bi k c l) :
 ((T.blockRows l).filter (fun z => decide (z.1=k)))=l.map T.hue := by
 induction l with
 | nil => rfl
 | cons x l ih =>
   have j := (h x List.mem_cons_self).1
   have sub : ((T.sub x).filter (fun z => decide ((T.hue z).1=k))).Perm [x] := by
     apply byMem (List.Nodup.sublist List.filter_sublist (T.distinct _ _)) (by simp)
     intro z
     simp only [List.mem_filter,T.partMem,and_true,decide_eq_true_eq,hue,List.mem_singleton]
     constructor
     · rintro ⟨a,b⟩; unfold below at a
       exact ((T.zero _ _).mp (by omega)).symm
     · rintro rfl; exact ⟨T.own _,j⟩
   have p : (T.stripRows x).filter (fun z => decide (z.1=k))=[T.hue x] := by
     unfold stripRows
     rw [List.filter_map]
     exact List.perm_singleton.mp (sub.map _)
   change ((T.stripRows x ++ T.blockRows l).filter _)=_
   rw [List.filter_append,p,ih (fun y u => h y (by simp [u]))]; rfl

theorem equalDown (a : T.site bi k c x) (b : U.site bi k c y) (z : T.hue x=U.hue y) :
 (T.entry x).d=(U.entry y).d := by
 rw [(T.catalogued x).2.1,(U.catalogued y).2.1]
 have g := congrArg Prod.snd z
 change T.radial x=U.radial y at g
 have t := a.2.trans b.2.symm
 unfold sourceAt at t
 cases bi <;> simp only [rate,if_false,if_true,Bool.false_eq_true] at t <;> omega

theorem billRoots (a : T.field bi k c l) (b : U.field bi k c r)
 (p : (T.blockRows l).Perm (U.blockRows r)) (many : 2≤l.length)
 (no : ∀ x∈l, ∀ y∈r, ¬(T.stripRows x).Perm (U.stripRows y)) :
 (if l.length=2 ∧ (bi=false → ∀ x∈l, T.size x=9) then 18 else 19)≤(T.blockRows l).length := by
 apply Classical.byContradiction
 intro ne
 have eq := p.filter (fun z => decide (z.1=k))
 rw [levelRows a,levelRows b] at eq
 have d := mapped eq (fun x => (T.entry x).d) (fun y => (U.entry y).d)
   (fun x i y j e => equalDown (a x i) (b y j) e)
 have g (S : Tree V) (h : S.field bi k c l) :
     (l.flatMap (fun x => tags bi (S.entry x))).Perm ((S.blockRows l).map (read bi k c)) := by
   unfold blockRows; rw [List.map_flatMap]
   exact transport (List.Perm.refl (l.map id)) _ _ (by
     intro x u y v e; change x=y at e; subst y; exact allTags (h _ u))
 have y : (r.flatMap (fun x => tags bi (U.entry x))).Perm ((U.blockRows r).map (read bi k c)) := by
   unfold blockRows; rw [List.map_flatMap]
   exact transport (List.Perm.refl (r.map id)) _ _ (by
     intro x u y v e; change x=y at e; subst y; exact allTags (b _ u))
 have z : (T.blockRows l).length<19 := by split at ne <;> omega
 have u := costBound bi (a.good (by omega)) (b.good (by rw [←p.length_eq]; omega)) many
   (fun x i y j => Bool.eq_false_iff.mpr (fun t => no x i y j (copyRows (a x i) (b y j) t)))
   d (((g T a).trans (p.map _)).trans y.symm)
 apply ne
 unfold blockRows
 rw [flatLength]
 simpa only [stripRows,List.length_map,size] using u

theorem bill (a : T.field bi k c l) (b : U.field bi k c r)
 (p : (T.blockRows l).Perm (U.blockRows r)) (many : 2≤l.length)
 (no : ∀ x∈l, ∀ y∈r, ¬(T.stripRows x).Perm (U.stripRows y)) :
 18≤(T.blockRows l).length := by
 have z := billRoots a b p many no
 split at z <;> omega

#print axioms bill
end
end Distance.Tree
