import Bipartition
import UniformDegrees
namespace Distance.Tree
open Classical Catalog
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n : Nat}

/-- At the first separating round, the cost of a disagreement is at
    least the degree-limited minimum, even on larger trees. -/
theorem cappedGap (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (c : T.Same U (n+1)) (split : ¬T.Same U (n+2)) :
 Gap (uniformQuota wide (n+1)) (T.nodes.map (T.tone true (n+1)))
   (U.nodes.map (U.tone true (n+1))) := by
 have ne : ¬T.Isomorphic U := fun e => split (forget (invariant e _))
 obtain ⟨other,big,big'⟩ := readCap wide cap c ne
 have p := fullHistogram c
 have bad := mt (fullMatch (n:=n+1) (T:=T) (U:=U) (Classical.choose c)) split
 cases n with
 | zero =>
   have inner : ChargeAt T U true 0 (ticket wide true) false := by
     intro k a l r hl hr ext lo many no
     exact Nat.le_trans (by cases wide <;> decide : ticket wide true≤ticket wide false)
       (capAt wide false cap other big big' hl hr ext lo many no)
   exact toneJumpAt inner (capAt wide true cap other big big') p bad
 | succ n =>
   have prev := mapped p (T.tone true n) (U.tone true n) (fun _ _ _ _ h => toneOld h)
   have a := quotaMin wide 1
   have cost : ∀ {bi}, ChargeAt T U true (n+1) (interior wide (quota wide 1) (n+1)) bi :=
     fun {_} => raiseCharge wide cap p (interiorBounds wide a (Nat.le_refl _) n).1
       (interiorCharge wide cap a (Nat.le_refl _) (capAt wide false cap other big big') n prev)
   rw [uniformQuota,if_neg (by omega),←interiorQuota]
   exact toneJumpAt cost cost p bad

theorem cappedOverlap (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (c : T.Same U (n+1)) (split : ¬T.Same U (n+2)) {a : List V} {b : List W}
 (ha : a.Nodup) (hb : b.Nodup)
 (e : (a.map (T.tone true (n+1))).Perm (b.map (U.tone true (n+1)))) :
 uniformQuota wide (n+1)+a.length≤T.nodes.length := by
 obtain ⟨s,q⟩ := keepPart ha T.once (fun _ _ => T.all _)
 obtain ⟨t,h⟩ := keepPart hb U.once (fun _ _ => U.all _)
 have i := q.map (T.tone true (n+1))
 have j := h.map (U.tone true (n+1))
 rw [List.map_append] at i j
 simpa only [List.length_map] using (cappedGap wide cap c split).budget i j e

theorem cappedApart (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (c : T.Same U (n+1)) (ne : ¬T.Isomorphic U) (h : T.nodes.length=uniformQuota wide (n+1))
 (x z) : ¬T.Color U (n+2) x z := by
 have small : T.nodes.length<quota wide (n+2) := by
   rw [h,quota]
   have := quotaMin wide (n+1)
   unfold uniformQuota
   split
   · next e =>
     rw [e]
     cases wide <;> decide
   · split <;> omega
 intro f
 have g := cappedOverlap wide cap c (fun z => ne (sharpCappedUniform wide cap small z))
   (a:=[x]) (b:=[z]) (by simp) (by simp) (by simp [toneRecover (full:=true) f])
 rw [List.length_singleton] at g
 omega

/-- The two exceptional uniform minima have no examples one vertex
    later. The central edge cannot hide an exchange at odd order.
    With just one center the interior bound applies. -/
theorem skippedOrder (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (c : T.Same U 1) (h : T.nodes.length=ticket wide true+1) : T.Isomorphic U := by
 apply Classical.byContradiction
 intro ne
 obtain ⟨other,big,big'⟩ := readCap (n:=0) wide cap c ne
 have small : T.nodes.length<quota wide 2 := by rw [h]; cases wide <;> decide
 have bad : ¬T.Same U 2 := fun g => ne (sharpCappedUniform wide cap small g)
 obtain ⟨v,_⟩ := List.exists_mem_of_ne_nil T.nodes (by intro p; simp [p] at big)
 obtain ⟨x,t,_⟩ := T.hasTop v
 have s := c
 obtain ⟨m,f⟩ := s
 have keep (v) (u : T.top v) : T.Color U 2 v (m.f v) :=
   centerPersists (n:=0) m f u (by rw [h]; cases wide <;> change 2*T.population v≠_ <;>
     simp [ticket] <;> omega)
 have one (v) (u : T.top v) : v=x := by
   apply Classical.byContradiction
   intro d
   have diff : m.f v≠m.f x := fun g => d (by simpa only [m.left] using congrArg m.g g)
   have z := cappedOverlap (n:=0) wide cap c bad (a:=[v,x]) (b:=[m.f v,m.f x])
     (by simp [d]) (by simp [diff]) (by simp [toneRecover (full:=true) (keep v u),
       toneRecover (full:=true) (keep x t)])
   change ticket wide true+2≤T.nodes.length at z
   omega
 have e (v) := (f v).radius
 have u := (respectsTop m e x).mp t
 have un (v) (a : U.top v) : v=m.f x := by
   have b := one (m.g v) ((respectsTop m e _).mpr (by rwa [m.right]))
   rw [←b,m.right]
 have diff : ¬(T.bundle true 1 x).Perm (U.bundle true 1 (m.f x)) := by
   rw [bundle,bundle,centerSub t one,centerSub u un]
   exact fun p => bad (fullMatch m p)
 obtain ⟨a,b⟩ := toneSeparateAt (capAt wide false cap other big big') (toneRecover (full:=true) (keep x t)) diff
 have bound := hitBound a (T.bundle true (0+1) x)
 have g : T.nodes.length<ticket wide false := by rw [h]; cases wide <;> decide
 rw [T.bundleLen] at bound
 have j : T.size x=T.nodes.length := by rw [size,centerSub t one]
 omega

#print axioms cappedOverlap
#print axioms cappedApart
#print axioms skippedOrder
end
end Distance.Tree
