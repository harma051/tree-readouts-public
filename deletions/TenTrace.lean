import TenCases
import UniqueOrbit
import FirstLaw
namespace Distance.Tree
open Classical Catalog
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {x y a b : V} {z w : W}

theorem fullRoom (e : T.ecc a=T.ecc b) (ne : a≠b)
 (h : T.size a+T.size b=T.nodes.length) : T.top a := by
 have d : (T.sub a ++ T.sub b).Nodup := by
   apply List.pairwise_append.mpr
   refine ⟨T.distinct _ _,T.distinct _ _,?_⟩
   intro i u j v t
   subst j
   exact ne (T.uniqueAbove (T.subMem.mp u) (T.subMem.mp v) e)
 obtain ⟨s,p⟩ := keepPart d T.once (fun _ _ => T.all _)
 have g := p.length_eq
 rw [List.length_append,List.length_append] at g
 unfold size at h
 obtain rfl := List.eq_nil_of_length_eq_zero (show s.length=0 by omega)
 rw [List.append_nil] at p
 intro v
 rcases List.mem_append.mp (p.mem_iff.mp (T.all v)) with u|u
 · have f := T.subMem.mp u; unfold below at f; omega
 · have f := T.subMem.mp u; unfold below at f; omega

def atTen (d : Nat) : List Token :=
 if d=1 then [token crown5,token arms5] else [token line4,token arms6]

theorem mirrored {A B : Code} (i : mirrors (T.entry a) (T.entry b) A B=true) :
 ([a,b].map T.raw).Perm [token A,token B] := by
 simp only [mirrors,Bool.or_eq_true,Bool.and_eq_true,copyToken,tokenEntry] at i
 rcases i with ⟨u,v⟩|⟨u,v⟩
 · simp [u,v]
 · simp only [List.map_cons,List.map_nil,u,v]; exact .swap _ _ _

theorem tenTrace (e : T.Color T 1 x y) (no : ¬T.Orbit x y) (h : T.nodes.length=10) :
 ∃ a, T.top a ∧ ((T.row (T.ecc a)).map T.raw).Perm (atTen (T.d x y)) := by
 apply Classical.byContradiction
 intro missing
 apply no
 apply orbitFromTones (n:=1) (T:=T) (by rw [h]; decide)
 apply traceTone _ (T.own x) (T.own y) e.radius
 intro a b bi k c u v p q
 by_cases ne : a=b
 · subst b; exact .refl _
 have left := (allTags p).mem_iff.mpr (List.mem_map.mpr
   ⟨T.hue x,List.mem_map.mpr ⟨x,T.subMem.mpr u,rfl⟩,rfl⟩)
 have right := (allTags q).mem_iff.mpr (List.mem_map.mpr
   ⟨T.hue y,List.mem_map.mpr ⟨y,T.subMem.mpr v,rfl⟩,rfl⟩)
 rw [T.hueEq e] at left
 have eq := p.1.trans q.1.symm
 have bound := room eq ne
 have := T.trimLen 0 a
 have := T.trimLen 0 b
 by_cases same : copy (T.entry a) (T.entry b)=true
 · have r := (copyRows p q same).map (fun z => (z,fun _ : Nat => 0))
   unfold stripRows at r
   rw [List.map_map,List.map_map] at r
   exact r
 have total : T.size a+T.size b=10 := by
   apply Classical.byContradiction
   intro f
   exact same (shared (T.catalogued a).1 (T.catalogued b).1 (by omega) (by omega)
     (by omega) left right)
 have t := fullRoom eq ne (total.trans h.symm)
 have r : T.top b := fun i => by rw [←eq]; exact t i
 have g := (bothCenters t r (T.centers t r ne)).map T.raw
 exfalso
 apply missing
 refine ⟨a,t,g.trans ?_⟩
 have a' := p.1
 have b' := q.1
 have z := sharedTen (T.catalogued a).1 (T.catalogued b).1 (by omega) (by omega)
   total left right same
 unfold below at u v
 rcases z with ⟨j,f⟩|⟨j,f⟩
 · change 32^(T.ecc y-k)=1 at j
   have s : T.ecc y-k=0 := by
     cases g : T.ecc y-k with
     | zero => rfl
     | succ i => rw [g,Nat.pow_succ] at j; omega
   have a1 := (T.zero a x).mp (by have := e.radius; omega)
   have b1 := (T.zero b y).mp (by omega)
   rw [atTen,if_pos (show T.d x y=1 by rw [←a1,←b1]; exact T.centers t r ne)]
   exact mirrored f
 · change 32^(T.ecc y-k)=32 at j
   have far : T.d x y≠1 := by
     intro one
     have := T.tied ((T.sym y x).trans one) e.radius.symm b
     rw [show T.ecc y-k=0 by omega] at j
     contradiction
   rw [atTen,if_neg far]
   exact mirrored f

theorem tenIso (e : T.Color T 1 x y) (no : ¬T.Orbit x y) (h : T.nodes.length=10)
 (f : U.Color U 1 z w) (ne : ¬U.Orbit z w) (g : U.nodes.length=10)
 (same : T.d x y=U.d z w) : T.Isomorphic U := by
 obtain ⟨a,t,p⟩ := tenTrace e no h
 obtain ⟨b,r,q⟩ := tenTrace f ne g
 rw [same] at p
 apply twigIso t r rfl rfl (Nat.le_of_eq h)
 apply mapped (p.trans q.symm)
 intro i _ _ _ eq
 exact rawTwig eq (by have := T.sizeBound i; omega) _

#print axioms tenIso
end
end Distance.Tree
