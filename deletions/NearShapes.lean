import Nesting
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}

open Piece

theorem extendShift (n : Nat)
 (base : ∀ {A B : Type} {S : Tree A} {R : Tree B} {a b k}, Shift S R n k a b →
   (S.woods true n a).length<price (n+1)+2^(n+1) →
   ¬(a.map (S.pouch n)).Perm (b.map (R.pouch n)) →
   ∀ d, (S.woods true n a).length≤d → Swap d (span (n+1)) ((S.woods true n a).length-price (n+1))
     (a.map (S.twig d)) (b.map (R.twig d))) :
 ShiftsAt n := by
 intro V W T U l r k h small d depth
 induction d generalizing l r k with
 | zero => have := h.pay; rw [price] at this;omega
 | succ d step =>
   by_cases bal : (l.map (T.pouch n)).Perm (r.map (U.pouch n))
   · obtain ⟨x,z,s,t,p,q,m,big,g⟩ := h.deep bal
     have size : T.size x+(T.woods true n s).length=(T.woods true n l).length := by
       rw [woods,woods,(p.flatMap_right _).length_eq,List.flatMap_cons,List.length_append,T.bundleLen]
     have := T.trimToneLen (full:=true) n x
     have a := step g (by omega) (by omega)
     have same := mapped m (T.twig (d+1)) (U.twig (d+1)) (fun _ i _ j f =>
       shortTwig (h.step _ (p.mem_iff.mpr (List.mem_cons_of_mem _ i)) _
         (q.mem_iff.mpr (List.mem_cons_of_mem _ j)) f)
         (by have := T.insideCost i n; have := slackPrice (n+1);omega) _)
     apply Swap.under _ a (by omega)
     · simpa only [List.map_cons,twig] using p.map (T.twig (d+1))
     · apply (q.map _).trans
       rw [List.map_cons,twig]
       exact same.symm.cons _
   exact base h small bal _ depth

theorem shifts (n : Nat) : ShiftsAt n := by
 induction n with
 | zero =>
   apply extendShift
   intro V W T U l r k h small bad d depth
   exact SplitAt.seed ⟨h.L,h.R,h.eq,bad,h.base⟩ h.step small d
     (by have g := h.pay;change 18≤_ at g;omega)
 | succ n ih =>
   apply extendShift
   intro V W T U l r k h small bad d depth
   change _ < price (n+2)+2^(n+2) at small
   have := slackStep n
   have := Nat.two_pow_pos (n+2)
   exact (frameCore h.L h.R h.eq (by omega) bad _ depth).narrow ih (by change _ - price (n+2) < 2^(n+2); omega)

theorem wideFrame (a : T.band l k) (b : U.band r k)
 (e : (T.woods true (n+1) l).Perm (U.woods true (n+1) r))
 (small : (T.woods true (n+1) l).length<price (n+2)+price (n+1)/2+1)
 (d) (depth : (T.woods true (n+1) l).length≤d)
 (bad : ¬(l.map (T.twig d)).Perm (r.map (U.twig d))) :
 LayerForm n d ((T.woods true (n+1) l).length-price (n+2))
   (l.map (T.twig d)) (r.map (U.twig d)) := by
 induction d generalizing l r k with
 | zero =>
   have := (toneImmediate a b e).length_eq
   simp only [List.length_map] at this
   have p := smallShapes a b e (by rw [price];omega) 0
   contradiction
 | succ d step =>
   by_cases m : (l.map (T.pouch (n+1))).Perm (r.map (U.pouch (n+1)))
   · have fail : ¬∀ x∈l, ∀ z∈r, T.pouch (n+1) x=U.pouch (n+1) z →
         T.twig (d+1) x=U.twig (d+1) z :=
       fun f => bad (mapped m _ _ f)
     simp only [Classical.not_forall,Classical.not_imp] at fail
     obtain ⟨x,i,z,j,t,no⟩ := fail
     obtain ⟨s,p⟩ := extract i
     obtain ⟨u,q⟩ := extract j
     have eq := (a _ i).trans (b _ j).symm
     have big : price (n+2)<T.size x := Nat.lt_of_not_ge (fun v => no (pouchTwig t eq v _))
     have rem := ((p.map _).symm.trans m).trans (q.map _)
     rw [List.map_cons,List.map_cons,t,List.perm_cons] at rem
     have size : T.size x+(T.woods true (n+1) s).length=(T.woods true (n+1) l).length := by
       rw [woods,woods,(p.flatMap_right _).length_eq,List.flatMap_cons,List.length_append,T.bundleLen]
     have := T.trimToneLen (full:=true) (n+1) x
     have g := step (T.kidsBand rfl) (U.kidsBand eq.symm) (pouchKids t eq)
       (by omega) (by omega) (fun v => no (bagEq.mpr v))
     have same := mapped rem (T.twig (d+1)) (U.twig (d+1)) (fun _ i _ j f =>
       pouchTwig f ((a _ (p.mem_iff.mpr (List.mem_cons_of_mem _ i))).trans
         (b _ (q.mem_iff.mpr (List.mem_cons_of_mem _ j))).symm)
         (by have := T.insideCost i (n+1); have := slackStep n;rw [price] at big small ⊢;omega) _)
     apply LayerForm.under _ g (by omega)
     · simpa only [List.map_cons,twig] using p.map (T.twig (d+1))
     · apply (q.map _).trans
       rw [List.map_cons,twig]
       exact same.symm.cons _
   exact frameCore a b e small m _ depth

theorem nearShapes (a : T.band l k) (b : U.band r k)
 (e : (T.woods true (n+1) l).Perm (U.woods true (n+1) r))
 (small : (T.woods true (n+1) l).length<price (n+2)+2^(n+2))
 (d) (depth : (T.woods true (n+1) l).length≤d)
 (bad : ¬(l.map (T.twig d)).Perm (r.map (U.twig d))) :
 Swap d (span (n+2)) ((T.woods true (n+1) l).length-price (n+2))
   (l.map (T.twig d)) (r.map (U.twig d)) := by
 have := slackStep n
 have := Nat.two_pow_pos (n+2)
 exact (wideFrame a b e (by omega) d depth bad).narrow (shifts n) (by omega)

#print axioms wideFrame
#print axioms nearShapes
end
end Distance.Tree
