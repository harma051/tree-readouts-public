import Pouches
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}

/-- The four roots left after removing identical inventories. -/
structure Clash (T : Tree V) (U : Tree W) (n : Nat) (x y : V) (z w : W) : Prop where
 same : (T.woods true (n+1) [x,y]).Perm (U.woods true (n+1) [z,w])
 hue : ∀ a∈[x,y], ∀ b∈[z,w], T.tone true (n+1) a=U.tone true (n+1) b
 apart : ∀ a∈[x,y], ∀ b∈[z,w], T.pouch (n+1) a≠U.pouch (n+1) b
 low : price (n+2) ≤ 2*T.size x
 high : 2*T.size x ≤ price (n+2)+price (n+1)+9

theorem listTwo {A : Type} {s : List A} (h : s.length=2) : ∃ a b, s=[a,b] := by
 cases s with
 | nil => simp at h
 | cons a t =>
   obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (by simp at h;exact h : t.length=1)
   exact ⟨_,_,rfl⟩

theorem cutWith (a : T.band l k) (b : U.band r k)
 (e : (T.woods true (n+1) l).Perm (U.woods true (n+1) r))
 (small : (T.woods true (n+1) l).length≤price (n+2)+price (n+1)+9)
 (force : ∀ s i t j, l.Perm (s++i) → r.Perm (t++j) →
   (s.map (T.pouch (n+1))).Perm (t.map (U.pouch (n+1))) →
   (∀ x∈i, ∀ y∈j, T.pouch (n+1) x≠U.pouch (n+1) y) →
   (T.woods true (n+1) i).Perm (U.woods true (n+1) j) → i.length=j.length →
   ∀ x∈i, CrowdSize (price (n+1)) i.length (T.size x) →
   i.length*T.size x=(T.woods true (n+1) i).length →
   (∀ v∈i, T.tone true (n+1) v=T.tone true (n+1) x) → False)
 (bad : ¬(l.map (T.pouch (n+1))).Perm (r.map (U.pouch (n+1)))) :
 ∃ s t x y z w, l.Perm (s++[x,y]) ∧ r.Perm (t++[z,w]) ∧
   (s.map (T.pouch (n+1))).Perm (t.map (U.pouch (n+1))) ∧
   Clash T U n x y z w ∧ (T.woods true (n+1) s).length≤price (n+1)+9 := by
 obtain ⟨s,i,t,j,p,q,m,h,v,len,many⟩ := pouchPeel a b e bad
 have left : T.band i k := fun _ g => a _ (p.mem_iff.mpr (List.mem_append_right _ g))
 have right : U.band j k := fun _ g => b _ (q.mem_iff.mpr (List.mem_append_right _ g))
 have total : (T.woods true (n+1) s).length+(T.woods true (n+1) i).length =
     (T.woods true (n+1) l).length := by
   rw [woods,woods,woods,(p.flatMap_right _).length_eq,List.flatMap_append,List.length_append]
 have no : ∀ u∈i, ∀ v∈j, ¬(T.bundle true (n+1) u).Perm (U.bundle true (n+1) v) :=
   fun _ g _ f b => h _ g _ f (pouchEq.mpr b)
 obtain ⟨u,g⟩ := List.exists_mem_of_ne_nil i (by intro f; simp [f] at many)
 have bound : (T.woods true (n+1) i).length≤price (n+2)+price (n+1)+9 := by omega
 obtain ⟨casesI,massI,colI⟩ := remaining left right v no _ g bound
 have c := casesI.resolve_right (fun f => force s i t j p q m h v len u g f massI colI)
 obtain ⟨x,y,rfl⟩ := listTwo c
 obtain ⟨z,w,rfl⟩ := listTwo (len.symm.trans c)
 have low := (tightExchange left right v no x (by simp)).1
 obtain ⟨_,mass,col⟩ := remaining left right v no x (by simp) bound
 rw [show [x,y].length=2 by rfl] at mass
 refine ⟨s,t,x,y,z,w,p,q,m,⟨v,?_,h,by omega,by omega⟩,by omega⟩
 intro i f j d
 have eq := toneImmediate left right v
 obtain ⟨a,o,l⟩ := List.mem_map.mp (eq.mem_iff.mpr (List.mem_map.mpr ⟨_,d,rfl⟩))
 exact ((col i f).trans (col a o).symm).trans l

theorem clashCut (a : T.band l k) (b : U.band r k)
 (e : (T.woods true (n+1) l).Perm (U.woods true (n+1) r))
 (small : (T.woods true (n+1) l).length<price (n+2)+price (n+1)/2+1)
 (bad : ¬(l.map (T.pouch (n+1))).Perm (r.map (U.pouch (n+1)))) :
 ∃ s t x y z w, l.Perm (s++[x,y]) ∧ r.Perm (t++[z,w]) ∧
   (s.map (T.pouch (n+1))).Perm (t.map (U.pouch (n+1))) ∧
   Clash T U n x y z w ∧ (T.woods true (n+1) s).length<price (n+1)/2+1 := by
 have d := widePrice n
 obtain ⟨s,t,x,y,z,w,p,q,m,H,_⟩ := cutWith a b e (by omega) (by
   intro s i t j p _ _ _ _ _ v _ big mass _
   have total := (p.flatMap_right (T.bundle true (n+1))).length_eq
   rw [List.flatMap_append,List.length_append] at total
   change (T.woods true (n+1) l).length=_+(T.woods true (n+1) i).length at total
   rw [price] at small
   rcases big with ⟨a,_⟩|⟨a,_⟩ <;> rw [a] at mass <;> omega) bad
 have total := (p.flatMap_right (T.bundle true (n+1))).length_eq
 rw [List.flatMap_append,List.length_append,List.flatMap_cons,List.flatMap_singleton,List.length_append,
   T.bundleLen,T.bundleLen,←toneSize ((H.hue x (by simp) z (by simp)).trans (H.hue y (by simp) z (by simp)).symm)] at total
 have low := H.low
 exact ⟨s,t,x,y,z,w,p,q,m,H,by unfold woods at small ⊢;omega⟩

namespace Clash
variable (H : Clash T U n x y z w)
include H

theorem xz : T.tone true (n+1) x=U.tone true (n+1) z := H.hue _ (by simp) _ (by simp)
theorem xw : T.tone true (n+1) x=U.tone true (n+1) w := H.hue _ (by simp) _ (by simp)
theorem xy : T.tone true (n+1) x=T.tone true (n+1) y :=
 H.xz.trans (H.hue y (by simp) z (by simp)).symm
theorem rev : Clash U T n z w x y := by
 refine ⟨H.same.symm,fun _ i _ j => (H.hue _ j _ i).symm,fun _ i _ j => Ne.symm (H.apart _ j _ i),?_,?_⟩
 · rw [←toneSize H.xz]; exact H.low
 · rw [←toneSize H.xz]; exact H.high

theorem childrenEq :
 (T.woods true (n+1) (T.kids x++T.kids y)).Perm (U.woods true (n+1) (U.kids z++U.kids w)) := by
 have t : ([x,y].map (T.tone true (n+1))).Perm ([z,w].map (U.tone true (n+1))) := by
   simp [H.xy.symm,H.xz.symm,H.xw.symm]
 have c := peel (((T.woodsExpand (full:=true) _ _).symm.trans H.same).trans
   (U.woodsExpand (full:=true) _ _)) t
 simpa [children] using c

theorem cost : (T.woods true (n+1) (T.kids x++T.kids y)).length+2=2*T.size x := by
 rw [woods,List.flatMap_append,List.length_append]
 have t := T.trimToneLen (full:=true) (n+1) x
 have u := T.trimToneLen (full:=true) (n+1) y
 unfold woods at t u
 have := toneSize H.xy
 omega
end Clash
#print axioms clashCut
end
end Distance.Tree
