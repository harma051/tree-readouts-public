import TotalVariation
namespace Distance
open Classical
noncomputable section
variable {A : Type}

/-- Count agreement of two yes/no tests by inclusion-exclusion. -/
theorem agreements (l : List A) (f g : A → Bool) :
 hits (fun a => f a == g a) l + hits f l + hits g l =
   l.length + 2 * hits g (l.filter f) := by
 unfold hits
 induction l with
 | nil => rfl
 | cons x l ih =>
   cases h : f x <;> cases k : g x <;>
     simp [List.filter_cons,h,k,-List.filter_filter] <;> omega

/-- A surplus on a part forces the opposite surplus on its complement
    if both the part sizes and the overall counts agree. -/
theorem doubleGap {l r : List A} {f g : A → Bool} {d : Nat}
 (n : l.length=r.length) (a : hits f l=hits f r) (b : hits g l=hits g r)
 (h : hits g (r.filter f)+d≤hits g (l.filter f)) : Gap (2*d) l r := by
 exact ⟨fun z => f z == g z,by
   have := agreements l f g
   have := agreements r f g
   omega⟩

namespace Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {x : V} {y : W} {n : Nat}

theorem chartCost (e : T.tone true (n+1) x=U.tone true (n+1) y)
 (all : (T.nodes.map (T.tone true (n+1))).Perm (U.nodes.map (U.tone true (n+1))))
 (i : Nat)
 (bad : ¬((T.chart x i).map (T.tone true (n+1))).Perm
         ((U.chart y i).map (U.tone true (n+1)))) :
 Gap (price (n+1)) ((T.chart x i).map (T.tone true (n+1)))
   ((U.chart y i).map (U.tone true (n+1))) := by
 induction k : T.ecc x using Nat.strongRecOn generalizing x y with
 | ind m ih =>
   have a := toneE e
   rcases Nat.lt_trichotomy i (T.ecc x) with z|z|z
   · by_cases t : T.top x
     · have b : U.top y := by
         intro w
         obtain ⟨v,_,g⟩ := List.mem_map.mp (all.mem_iff.mpr (List.mem_map.mpr ⟨w,U.all _,rfl⟩))
         rw [←a,←toneE g]; exact t v
       rw [wholeChart t z,wholeChart b (by omega)] at bad
       contradiction
     have u : ¬U.top y := by
       intro b
       apply t
       intro w
       obtain ⟨v,_,g⟩ := List.mem_map.mp (all.mem_iff.mp (List.mem_map.mpr ⟨w,T.all _,rfl⟩))
       rw [a,←toneE g]; exact b v
     obtain ⟨v,c,j⟩ := T.findParent x t
     obtain ⟨w,l,s⟩ := U.findParent y u
     have p : T.child v x := ⟨(T.sym v x).trans c,j⟩
     have q : U.child w y := ⟨(U.sym w y).trans l,s⟩
     have g : T.tone true (n+1) v=U.tone true (n+1) w := by
       have h : T.below v x := by unfold below; rw [p.1,j]
       have b : U.below w y := by unfold below; rw [q.1,s]
       rw [←T.toneClip h n,←U.toneClip b n,show T.ecc v=U.ecc w by omega,e]
     rw [T.inheritChart p (by omega : i≤T.ecc v),U.inheritChart q (by omega : i≤U.ecc w)] at bad ⊢
     exact ih _ (by omega) g bad rfl
   · rw [z,T.ownChart,a,U.ownChart] at bad ⊢
     exact toneSeparate (toneCharge T U n) e bad
   · rw [T.above x i z,U.above y i (by omega)] at bad
     exact False.elim (bad (.refl _))

/-- The distance / old-color multiset supplied to the next update.
    The second coordinate represents round n+1 by fullIff. -/
def inputRow (T : Tree V) (n : Nat) (x : V) :=
 T.nodes.map (T.coloredRow (T.tone true n) x)

def withinChart (n E i : Nat) (z : Nat × Tone n) :=
 decide (2*i+z.1 ≤ E+altitude n z.2)

theorem readPart (T : Tree V) (x : V) (n i : Nat) :
 ((T.inputRow n x).filter (withinChart n (T.ecc x) i)).map Prod.snd =
 (T.chart x i).map (T.tone true n) := by
 unfold inputRow chart
 rw [List.filter_map,List.map_map]
 simp only [Function.comp_def,withinChart,coloredRow,T.toneHeight]

theorem readAll (T : Tree V) (x : V) (n : Nat) :
 (T.inputRow n x).map Prod.snd=T.nodes.map (T.tone true n) := by
 rw [inputRow,List.map_map]; rfl

theorem projectHits {B : Type} (f : A → B) (g : B → Bool) (l : List A) :
 hits (g ∘ f) l=hits g (l.map f) := by rw [hits,hits,List.filter_map,List.length_map]

/-- If globally tied trees contain two vertices that first separate
    at round n+3, their update inputs lose at least 2 * price (n+1)
    entries on each side, even under optimal matching. -/
theorem rowVariation
 (all : (T.nodes.map (T.tone true (n+1))).Perm (U.nodes.map (U.tone true (n+1))))
 (c : T.Color U (n+2) x y) (s : ¬T.Color U (n+3) x y) :
 Gap (2*price (n+1)) (T.inputRow (n+1) x) (U.inputRow (n+1) y) := by
 have e := toneRecover (full:=true) c
 have a := toneE e
 have bad : ¬∀ i, ((T.chart x i).map (T.tone true (n+1))).Perm
     ((U.chart y i).map (U.tone true (n+1))) := by
   intro k
   apply s
   apply fullColor
   rw [tone,tone,Prod.mk.injEq]
   exact ⟨a,funext fun i => bagEq.mpr (k i)⟩
 obtain ⟨i,h⟩ := Classical.not_forall.mp bad
 obtain ⟨p,w⟩ := chartCost e all i h
 refine doubleGap (f:=withinChart (n+1) (T.ecc x) i) (g:=p ∘ Prod.snd) ?_ ?_ ?_ ?_
 · have := all.length_eq
   simpa only [inputRow,List.length_map] using this
 · rw [tone,tone,Prod.mk.injEq] at e
   have b := (bagEq.mp (congrFun e.2 i)).length_eq
   have l := congrArg List.length (T.readPart x (n+1) i)
   have r := congrArg List.length (U.readPart y (n+1) i)
   simp only [List.length_map] at b l r
   unfold hits
   rw [l,a,r,b]
 · rw [projectHits,projectHits,T.readAll,U.readAll]
   exact hitEq all _
 · rw [projectHits,projectHits,T.readPart,a,U.readPart]
   exact w

theorem rowVariationAcross (p : T.Same U (n+2))
 (c : T.Color U (n+2) x y) (s : ¬T.Color U (n+3) x y) :
 Gap (2*price (n+1)) (T.inputRow (n+1) x) (U.inputRow (n+1) y) :=
 rowVariation (fullHistogram p) c s

#print axioms rowVariationAcross
end Tree
end
end Distance
