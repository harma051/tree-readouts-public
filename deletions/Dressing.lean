import Crossing
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}

theorem splitLarge {s l r : List V} {a b : V}
 (h : (l++r).Perm (s++[a,b])) (lim : Nat)
 (L : (T.woods true n l).length<lim+lim) (R : (T.woods true n r).length<lim+lim)
 (p : lim≤T.size a) (q : lim≤T.size b) :
 ∃ i j, (l.Perm (a::i) ∧ r.Perm (b::j)) ∨ (l.Perm (b::i) ∧ r.Perm (a::j)) := by
 have avoid {u i : List V} (g : (T.woods true n u).length<lim+lim)
     (m : u.Perm (a::i)) : b∉i := by
   intro t
   have low := T.insideCost t n
   unfold woods at low g
   rw [(m.flatMap_right _).length_eq,List.flatMap_cons,List.length_append,T.bundleLen] at g
   omega
 have t : (l++r).Perm (a::(s++[b])) := h.trans List.perm_middle
 rcases List.mem_append.mp (t.mem_iff.mpr List.mem_cons_self) with u|u
 · obtain ⟨i,e⟩ := extract u
   have v : (i++r).Perm (s++[b]) := ((e.symm.append_right _).trans t).cons_inv
   have g := List.mem_append.mp (v.mem_iff.mpr (show b∈s++[b] by simp))
   obtain ⟨j,f⟩ := extract (g.resolve_left (avoid L e))
   exact ⟨i,j,.inl ⟨e,f⟩⟩
 · obtain ⟨j,e⟩ := extract u
   have v : (j++l).Perm (s++[b]) :=
     ((e.symm.append_right _).trans (List.perm_append_comm.trans t)).cons_inv
   have g := List.mem_append.mp (v.mem_iff.mpr (show b∈s++[b] by simp))
   obtain ⟨i,f⟩ := extract (g.resolve_left (avoid R e))
   exact ⟨i,j,.inr ⟨f,e⟩⟩

theorem dressEq {a : V} {b : W} (e : T.tone true (n+1) x=U.tone true (n+1) z)
 (g : T.tone true (n+1) a=U.tone true (n+1) b)
 (p : (T.kids x).Perm (a::l)) (q : (U.kids z).Perm (b::r))
 (small : T.size x<T.size a+price (n+1)) (d) :
 (l.map (T.twig d)).Perm (r.map (U.twig d)) := by
 have L (v) (i : v∈l) := T.kid.mp (p.mem_iff.mpr (List.mem_cons_of_mem _ i))
 have R (v) (i : v∈r) := U.kid.mp (q.mem_iff.mpr (List.mem_cons_of_mem _ i))
 have h := toneKids (l:=[x]) (r:=[z]) (full:=true) (n:=n) (T:=T) (U:=U) (by simp [e])
 simp only [children,List.flatMap_singleton] at h
 have t := ((p.flatMap_right _).symm.trans h).trans (q.flatMap_right _)
 rw [List.flatMap_cons,List.flatMap_cons] at t
 have eq : (T.woods true n l).Perm (U.woods true n r) := peel t (toneLocal g)
 have size : (T.woods true n l).length<price (n+1) := by
   have u := T.trimToneLen (full:=true) n x
   unfold woods at u ⊢
   rw [(p.flatMap_right _).length_eq,List.flatMap_cons,List.length_append,T.bundleLen] at u
   omega
 have hl : T.band l (T.ecc x+1) := fun _ i => (L _ i).2.symm
 have hr : U.band r (T.ecc x+1) := fun _ i => by rw [toneE e,(R _ i).2]
 have m : (T.woods true (n+1) l).Perm (U.woods true (n+1) r) := by
   apply Classical.byContradiction
   intro bad
   apply (Nat.not_le.mpr size)
   apply Shift.pay (k:=T.ecc x+1) (U:=U) (r:=r)
   refine ⟨hl,hr,eq,fun _ i _ j f => toneChild (L _ i) (R _ j) e (pouchEq.mp f),bad,?_⟩
   intro _
   have rad : T.radial x=U.radial z := congrArg Prod.snd (toneHue e)
   refine ⟨32*T.radial x,?_,?_,?_⟩
   · exact fun _ v => ⟨hl _ v,T.radialStep (L _ v)⟩
   · exact fun _ v => ⟨hr _ v,(U.radialStep (R _ v)).trans (by rw [rad])⟩
   · intro _ i _ j f rich
     exact childShell (L _ i) (R _ j) (toneE e) (seedShell (toneSeed e) rich) f
 exact mapped (toneImmediate hl hr m) _ _ (fun _ i _ _ f =>
   shortTwig f (by have := T.insideCost i n;omega) d)

namespace Clash
variable (H : Clash T U n x y z w)
include H

theorem place {a b : V} {s : List V}
 (h : (T.kids x++T.kids y).Perm (s++[a,b]))
 (p : price (n+2)≤2*T.size a) (q : T.size a=T.size b) :
 ∃ i j, ((T.kids x).Perm (a::i) ∧ (T.kids y).Perm (b::j)) ∨
        ((T.kids x).Perm (b::i) ∧ (T.kids y).Perm (a::j)) := by
 have l := H.high
 have := widePrice n
 have := toneSize H.xy
 have := T.trimToneLen (full:=true) n x
 have := T.trimToneLen (full:=true) n y
 rw [price] at l p
 exact splitLarge (n:=n) (T:=T) h (T.size a) (by omega) (by omega) (by omega) (by omega)
end Clash
end
end Distance.Tree
