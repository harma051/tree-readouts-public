import Swaps
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}

structure Shift (T : Tree V) (U : Tree W) (n k : Nat) (l : List V) (r : List W) : Prop where
 L : T.band l k
 R : U.band r k
 eq : (T.woods true n l).Perm (U.woods true n r)
 step : ∀ a∈l, ∀ b∈r, T.pouch n a=U.pouch n b → T.tone true (n+1) a=U.tone true (n+1) b
 bad : ¬(T.woods true (n+1) l).Perm (U.woods true (n+1) r)
 base : n=0 → ∃ c, T.field false k c l ∧ U.field false k c r ∧ T.Exterior U true l r

theorem Shift.deep (h : Shift T U n k l r)
 (m : (l.map (T.pouch n)).Perm (r.map (U.pouch n))) :
 ∃ x z s t, l.Perm (x::s) ∧ r.Perm (z::t) ∧
 (s.map (T.pouch n)).Perm (t.map (U.pouch n)) ∧ price (n+1)<T.size x ∧
 Shift T U n (k+1) (T.kids x) (U.kids z) := by
 have fail : ¬∀ x∈l, ∀ z∈r, T.pouch n x=U.pouch n z →
     (T.bundle true (n+1) x).Perm (U.bundle true (n+1) z) :=
   fun f => h.bad (transport m _ _ f)
 simp only [Classical.not_forall,Classical.not_imp] at fail
 obtain ⟨x,i,z,j,e,no⟩ := fail
 obtain ⟨s,p⟩ := extract i
 obtain ⟨t,q⟩ := extract j
 have a := h.step _ i _ j e
 have gap := (toneSeparate (toneCharge T U n) a no).change (T.trimTone (full:=true) _ _)
   (U.trimTone (full:=true) _ _)
 rw [a] at gap
 obtain ⟨f,u⟩ := gap.strip
 have big : price (n+1)<T.size x := by
   have := hitBound f (T.woods true (n+1) (T.kids x))
   have := T.trimToneLen (full:=true) (n+1) x
   omega
 have rem := ((p.map _).symm.trans m).trans (q.map _)
 rw [List.map_cons,List.map_cons,e,List.perm_cons] at rem
 refine ⟨x,z,s,t,p,q,rem,big,T.kidsBand (h.L _ i),U.kidsBand (h.R _ j),
   pouchKids e (toneE a),fun _ l _ r g => toneChild (T.kid.mp l) (U.kid.mp r) a (pouchEq.mp g),
   fun b => by rw [hitEq b] at u;have := slackPrice (n+1);have := Nat.two_pow_pos (n+1);omega,?_⟩
 intro _
 have rad : T.radial x=U.radial z := congrArg Prod.snd (toneHue a)
 refine ⟨32*T.radial x,?_,?_,?_⟩
 · exact fun _ v => ⟨T.kidsBand (h.L _ i) _ v,T.radialStep (T.kid.mp v)⟩
 · exact fun _ v => ⟨U.kidsBand (h.R _ j) _ v,(U.radialStep (U.kid.mp v)).trans (by rw [rad])⟩
 · intro a' i b j g rich
   exact childShell (T.kid.mp i) (U.kid.mp j) (toneE a) (seedShell (toneSeed a) rich) g

theorem Shift.pay (h : Shift T U n k l r) : price (n+1)≤(T.woods true n l).length := by
 by_cases g : (l.map (T.pouch n)).Perm (r.map (U.pouch n))
 · obtain ⟨x,z,s,t,p,_,_,big,_⟩ := h.deep g
   exact Nat.le_trans (Nat.le_of_lt big) (T.insideCost (p.mem_iff.mpr List.mem_cons_self) n)
 exact SplitAt.pay ⟨h.L,h.R,h.eq,g,h.base⟩

namespace Clash
variable (H : Clash T U n x y z w)
include H

theorem mirror : Clash T U n x y w z := by
 refine ⟨H.same.trans ((List.Perm.swap w z []).flatMap_right _),
   fun _ i _ j => H.hue _ i _ ((List.Perm.swap w z []).mem_iff.mpr j),
   fun _ i _ j => H.apart _ i _ ((List.Perm.swap w z []).mem_iff.mpr j),H.low,H.high⟩

theorem diagonal (G : Grid T U (T.pouch (n+1)) (U.pouch (n+1)) x y z w) :
 Shift T T n (T.ecc x+1) G.a G.d := by
 have p (u) (v : u∈G.a) := T.kid.mp (G.row.mem_iff.mpr (List.mem_append_left _ v))
 have q (u) (v : u∈G.d) := T.kid.mp (G.row'.mem_iff.mpr (List.mem_append_right _ v))
 obtain ⟨c,a,b,ext⟩ := groupField H.xy rfl p q
 refine ⟨fun _ i => (a _ i).1,fun _ i => (b _ i).1,?_,fun _ i _ j h => toneChild (p _ i) (q _ j) H.xy (pouchEq.mp h),?_,fun _ => ⟨_,a,b,ext⟩⟩
 · have h := toneKids (l:=[x]) (r:=[w]) (full:=true) (n:=n) (T:=T) (U:=U) (by simp [H.xw])
   simp only [children,List.flatMap_singleton] at h
   have m := transport G.col' (T.bundle true n) (U.bundle true n) (by
     intro v i u j e
     have g := U.kid.mp j
     rcases List.mem_append.mp i with i|i
     · have l := T.kid.mp (G.row.mem_iff.mpr (List.mem_append_right _ i))
       exact toneLocal (bundleHead (by rw [←l.2,←g.2,toneE H.xw]) (pouchEq.mp e))
     · exact toneLocal (bundleHead (by rw [←(q _ i).2,←g.2,←toneE H.xy,toneE H.xw]) (pouchEq.mp e)))
   have j := (G.row.trans List.perm_append_comm).flatMap_right (T.bundle true n)
   rw [List.flatMap_append] at m j
   exact peel ((j.symm.trans h).trans m.symm) (.refl _)
 · intro g
   apply H.apart x (by simp) w (by simp)
   apply pouchEq.mpr
   have m := transport G.col' (T.bundle true (n+1)) (U.bundle true (n+1))
     (fun _ _ _ _ e => pouchEq.mp e)
   have j := (G.row.trans List.perm_append_comm).flatMap_right (T.bundle true (n+1))
   rw [List.flatMap_append] at m j
   apply (T.trimTone (full:=true) _ _).trans
   apply List.Perm.trans _ (U.trimTone (full:=true) _ _).symm
   rw [H.xw,List.perm_cons]
   exact (j.trans ((List.Perm.refl _).append g)).trans m
end Clash
end
end Distance.Tree
