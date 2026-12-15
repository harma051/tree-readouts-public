import Crowding
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}

def pouch (T : Tree V) (n : Nat) (x : V) := bag (T.bundle true n x)

theorem pouchEq : T.pouch n x=U.pouch n z ↔ (T.bundle true n x).Perm (U.bundle true n z) :=
 bagEq

theorem pouchPeel (a : T.band l k) (b : U.band r k)
 (e : (T.woods true n l).Perm (U.woods true n r))
 (bad : ¬(l.map (T.pouch n)).Perm (r.map (U.pouch n))) :
 ∃ s i t j, l.Perm (s++i) ∧ r.Perm (t++j) ∧ (s.map (T.pouch n)).Perm (t.map (U.pouch n)) ∧
   (∀ x∈i, ∀ y∈j, T.pouch n x≠U.pouch n y) ∧ (T.woods true n i).Perm (U.woods true n j) ∧
   i.length=j.length ∧ 2≤i.length :=
 toneCut a b e bad (fun _ _ h => pouchEq.mp h) (fun _ _ _ _ h => pouchEq.mpr h)

theorem insideCost (T : Tree V) {x : V} (i : x∈l) (n : Nat) :
 T.size x ≤ (T.woods true n l).length := by
 obtain ⟨a,p⟩ := extract i
 rw [woods,(p.flatMap_right _).length_eq,List.flatMap_cons,List.length_append,T.bundleLen]
 omega

theorem smallerPouch (a : T.band l k) (b : U.band r k)
 (e : (T.woods true (n+1) l).Perm (U.woods true (n+1) r))
 (small : (T.woods true (n+1) l).length<price (n+2)) :
 (l.map (T.pouch (n+1))).Perm (r.map (U.pouch (n+1))) := by
 apply Classical.byContradiction
 intro bad
 obtain ⟨s,i,t,j,p,q,_,h,v,_,many⟩ := pouchPeel a b e bad
 obtain ⟨x,u⟩ := List.exists_mem_of_ne_nil i (by intro g; simp [g] at many)
 have low := (tightExchange (l:=i) (r:=j) (k:=k)
   (fun _ m => a _ (p.mem_iff.mpr (List.mem_append_right _ m)))
   (fun _ m => b _ (q.mem_iff.mpr (List.mem_append_right _ m))) v
   (fun _ m _ w t => h _ m _ w (pouchEq.mpr t)) x u).1
 unfold woods at small low
 rw [(p.flatMap_right _).length_eq,List.flatMap_append,List.length_append] at small
 omega

theorem pouchKids (e : T.pouch n x=U.pouch n z) (h : T.ecc x=U.ecc z) :
 (T.woods true n (T.kids x)).Perm (U.woods true n (U.kids z)) := by
 have p := pouchEq.mp e
 have q := (T.trimTone (full:=true) _ _).symm.trans (p.trans (U.trimTone (full:=true) _ _))
 rw [bundleHead h p,List.perm_cons] at q
 exact q

theorem pouchTwig (e : T.pouch (n+1) x=U.pouch (n+1) z) (h : T.ecc x=U.ecc z)
 (small : T.size x≤price (n+2)) (d) : T.twig d x=U.twig d z := by
 induction d generalizing x z with
 | zero => rfl
 | succ d ih =>
   have c := smallerPouch (T.kidsBand rfl) (U.kidsBand h.symm) (pouchKids e h)
     (by have := T.trimToneLen (full:=true) (n+1) x; omega)
   rw [twig,twig]
   exact bagEq.mpr (mapped c _ _ (fun v i u j g =>
     ih g ((T.kid.mp i).2.symm.trans (by rw [h,(U.kid.mp j).2]))
       (Nat.le_trans (Nat.le_of_lt (T.smaller i)) small)))

theorem smallShapes (a : T.band l k) (b : U.band r k)
 (e : (T.woods true (n+1) l).Perm (U.woods true (n+1) r))
 (small : (T.woods true (n+1) l).length<price (n+2)) (d) :
 (l.map (T.twig d)).Perm (r.map (U.twig d)) :=
 mapped (smallerPouch a b e small) _ _ (fun _ i _ j g =>
   pouchTwig g ((a _ i).trans (b _ j).symm) (by have := T.insideCost i (n+1);omega) d)
end
end Distance.Tree
