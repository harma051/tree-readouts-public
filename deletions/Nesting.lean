import Dressing
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}

open Piece
private theorem oneLarge {v : V} (n : Nat)
 (u : (T.woods true n l).length < T.size v+T.size v) :
 (l.filter (fun x => decide (T.size x=T.size v))).length ≤ 1 := by
 let f := fun x => decide (T.size x=T.size v)
 have e := ((List.filter_append_perm f l).flatMap_right (T.bundle true n)).length_eq
 rw [List.flatMap_append,List.length_append,lengthFlat (s:=T.size v) (fun b m =>
    (T.bundleLen (full:=true) _ b).trans (of_decide_eq_true (List.mem_filter.mp m).2))] at e
 apply Nat.le_of_not_gt
 intro h
 have a := Nat.mul_le_mul_right (T.size v) (show 2≤(l.filter f).length from h)
 unfold woods at u
 unfold f at a e
 omega

namespace Clash
variable (H : Clash T U n x y z w)
include H

theorem reorder : Clash T U n y x z w := H.rev.mirror.rev

theorem wrap {a b : V} {c e : W} {i j : List V} {s t : List W}
 (F : Clash T U n a b c e)
 (l : (T.kids x).Perm (a::i)) (r : (T.kids y).Perm (b::j))
 (p : (U.kids z).Perm (c::s)) (q : (U.kids w).Perm (e::t)) {d : Nat}
 (f : Block n d (2*T.size a-price (n+2)) (T.twig d a) (T.twig d b) (U.twig d c) (U.twig d e)) :
 Block n (d+1) (2*T.size x-price (n+2))
   (T.twig (d+1) x) (T.twig (d+1) y) (U.twig (d+1) z) (U.twig (d+1) w) := by
 have small : T.size x<T.size a+price (n+1) := by
   have u := H.high
   have v := F.low
   have := widePrice n
   have := Nat.two_pow_pos (n+2)
   rw [price] at u v
   omega
 have h := dressEq H.xy F.xy l r small d
 have g := dressEq H.xz F.xz l p small d
 have k := dressEq H.xw F.xw l q small d
 simp only [twig,bagEq.mpr (l.map _),bagEq.mpr (r.map _),bagEq.mpr (p.map _),
   bagEq.mpr (q.map _),List.map_cons]
 rw [bagEq.mpr (h.symm.cons _),bagEq.mpr (g.symm.cons _),bagEq.mpr (k.symm.cons _)]
 have := T.smaller (l.mem_iff.mpr List.mem_cons_self)
 have := F.low
 exact .wrap _ f (by omega)

theorem hidden {a b : V} {c e : W} {s : List V} {t : List W}
 (F : Clash T U n a b c e) (p : (T.kids x++T.kids y).Perm (s++[a,b]))
 (q : (U.kids z++U.kids w).Perm (t++[c,e])) {d : Nat}
 (f : Block n d (2*T.size a-price (n+2)) (T.twig d a) (T.twig d b) (U.twig d c) (U.twig d e)) :
 Block n (d+1) (2*T.size x-price (n+2))
   (T.twig (d+1) x) (T.twig (d+1) y) (U.twig (d+1) z) (U.twig (d+1) w) := by
 obtain ⟨_,_,l⟩ := H.place p F.low (toneSize F.xy)
 obtain ⟨_,_,r⟩ := H.rev.place q F.rev.low (toneSize F.rev.xy)
 rcases l with ⟨l,j⟩|⟨l,j⟩ <;> rcases r with ⟨r,k⟩|⟨r,k⟩
 · exact H.wrap F l j r k f
 · exact H.wrap F.mirror l j r k f.right
 · exact H.wrap F.reorder l j r k (by rw [←toneSize F.xy];exact f.left)
 · exact H.wrap F.reorder.mirror l j r k (by rw [←toneSize F.xy];exact f.left.right)

theorem square (d : Nat) (depth : 2*T.size x≤d) :
 Block n d (2*T.size x-price (n+2))
   (T.twig d x) (T.twig d y) (U.twig d z) (U.twig d w) := by
 induction d generalizing x y z w with
 | zero => have := T.trimToneLen (full:=true) n x; omega
 | succ d step =>
   by_cases bal : ((T.kids x++T.kids y).map (T.pouch (n+1))).Perm
       ((U.kids z++U.kids w).map (U.pouch (n+1)))
   · exact H.cross bal d depth
   have L := T.nextBand (show T.band [x,y] (T.ecc x) by simp [band,toneE H.xy])
   have R := U.nextBand (show U.band [z,w] (T.ecc x) by simp [band,←toneE H.xz,←toneE H.xw])
   simp only [children,List.flatMap_cons,List.flatMap_nil,List.append_nil] at L R
   have cost := H.cost
   obtain ⟨s,t,a,b,c,e,p,q,_,F,_⟩ :=
     cutWith L R H.childrenEq (by have := H.high;omega) (by
       intro s i t j p _ _ _ _ _ v _ big mass col
       have bound := H.high
       have d := widePrice n
       rw [price] at bound
       have small : T.size x≤2*T.size v := by
         rcases big with ⟨_,_⟩|⟨_,_⟩ <;> omega
       let f := fun z => decide (T.size z=T.size v)
       have eq : i.filter f=i := List.filter_eq_self.mpr (fun z m => decide_eq_true (toneSize (col z m)))
       have cnt := (p.filter f).length_eq
       rw [List.filter_append,List.filter_append,eq,List.length_append,List.length_append] at cnt
       have a : ((T.kids x).filter f).length≤1 :=
         oneLarge (T:=T) (v:=v) n (by have := T.trimToneLen (full:=true) n x;omega)
       have b : ((T.kids y).filter f).length≤1 :=
         oneLarge (T:=T) (v:=v) n (by have := T.trimToneLen (full:=true) n y;have := toneSize H.xy;omega)
       rcases big with ⟨_,_⟩|⟨_,_⟩ <;> omega) bal
   apply H.hidden F p q
   apply step F
   have size := (p.flatMap_right (T.bundle true (n+1))).length_eq
   change (T.woods true (n+1) (T.kids x++T.kids y)).length=_ at size
   rw [List.flatMap_append,List.length_append,List.flatMap_cons,List.flatMap_singleton,
     List.length_append,T.bundleLen,T.bundleLen,←toneSize F.xy] at size
   omega
end Clash

theorem frameOfCut (a : T.band l k) (b : U.band r k)
 (cut : ∃ s t x y z w, l.Perm (s++[x,y]) ∧ r.Perm (t++[z,w]) ∧
   (s.map (T.pouch (n+1))).Perm (t.map (U.pouch (n+1))) ∧
   Clash T U n x y z w ∧ (T.woods true (n+1) s).length≤price (n+1)+9)
 (d) (depth : (T.woods true (n+1) l).length≤d) :
 LayerForm n d ((T.woods true (n+1) l).length-price (n+2)) (l.map (T.twig d)) (r.map (U.twig d)) := by
 obtain ⟨s,t,x,y,z,w,p,q,m,H,g⟩ := cut
 have v := (p.flatMap_right (T.bundle true (n+1))).length_eq
 change (T.woods true (n+1) l).length=_ at v
 rw [List.flatMap_append,List.length_append,List.flatMap_cons,List.flatMap_singleton,
   List.length_append,T.bundleLen,T.bundleLen,←toneSize H.xy] at v
 have same := mapped m (T.twig d) (U.twig d) (fun _ i _ j f =>
   pouchTwig f ((a _ (p.mem_iff.mpr (List.mem_append_left _ i))).trans
     (b _ (q.mem_iff.mpr (List.mem_append_left _ j))).symm)
     (by have := T.insideCost i (n+1); have := widePrice n;rw [price];omega) d)
 apply LayerForm.pair _ (H.square d (by omega)) (by omega)
 · simpa only [List.map_append,List.map_cons,List.map_nil] using p.map (T.twig d)
 · apply (q.map _).trans
   rw [List.map_append]
   exact same.symm.append_right _

theorem frameCore (a : T.band l k) (b : U.band r k)
 (e : (T.woods true (n+1) l).Perm (U.woods true (n+1) r))
 (small : (T.woods true (n+1) l).length<price (n+2)+price (n+1)/2+1)
 (bad : ¬(l.map (T.pouch (n+1))).Perm (r.map (U.pouch (n+1))))
 (d) (depth : (T.woods true (n+1) l).length≤d) :
 LayerForm n d ((T.woods true (n+1) l).length-price (n+2)) (l.map (T.twig d)) (r.map (U.twig d)) := by
 obtain ⟨s,t,x,y,z,w,p,q,m,H,g⟩ := clashCut a b e small bad
 exact frameOfCut a b ⟨s,t,x,y,z,w,p,q,m,H,by omega⟩ d depth

#print axioms Clash.square
end
end Distance.Tree
