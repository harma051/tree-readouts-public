import UniformBound
namespace Distance
open Classical
noncomputable section

variable {A B : Type} {l r : List A} {d : Nat}

/-- Split a list of distinct vertices at an arbitrary subset. -/
theorem keepPart (hl : l.Nodup) (hr : r.Nodup) (h : ∀ x∈l, x∈r) :
 ∃ s, r.Perm (l++s) := by
 refine ⟨r.filter (fun x => decide (x∉l)),byMem hr ?_ ?_⟩
 · refine List.pairwise_append.mpr ⟨hl,List.Nodup.sublist List.filter_sublist hr,?_⟩
   intro x u y v e
   subst y
   exact (of_decide_eq_true (List.mem_filter.mp v).2) u
 · intro x
   by_cases u : x∈l
   · simp [u,h _ u]
   · simp [u]

theorem Gap.budget {a b s t : List A} (g : Gap d l r)
 (p : l.Perm (a++s)) (q : r.Perm (b++t)) (e : a.Perm b) : d+a.length≤l.length := by
 obtain ⟨f,z⟩ := g.change p q
 rw [hitAdd,hitAdd,hitEq e] at z
 rw [p.length_eq,List.length_append]
 have := hitBound f s
 omega

namespace Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {n : Nat}

/-- Near the minimum, most vertices lose every possible match in the next round.
    The lists can be any partial matching, including the empty one. -/
theorem unmatchedMass (c : T.Same U (n+1)) (ne : ¬T.Isomorphic U)
 (small : T.nodes.length<price (n+2)) {a : List V} {b : List W}
 (ha : a.Nodup) (hb : b.Nodup)
 (e : (a.map (T.tone false (n+1))).Perm (b.map (U.tone false (n+1)))) :
 price (n+1)+a.length≤T.nodes.length := by
 obtain ⟨m,w⟩ := c
 have p := (m.maps T.once U.once (fun _ => iff_of_true (T.all _) (U.all _))).map (U.tone false n)
 rw [List.map_map,show U.tone false n ∘ m.f=T.tone false n from funext fun z => (toneRecover (full:=false) (w z)).symm] at p
 have g := toneJump p (fun q => ne (fromTones small q))
 obtain ⟨s,q⟩ := keepPart ha T.once (fun _ _ => T.all _)
 obtain ⟨t,h⟩ := keepPart hb U.once (fun _ _ => U.all _)
 have i := q.map (T.tone false (n+1))
 have j := h.map (U.tone false (n+1))
 rw [List.map_append] at i j
 simpa only [List.length_map] using g.budget i j e

theorem disjointAtMinimum (c : T.Same U (n+1)) (ne : ¬T.Isomorphic U)
 (size : T.nodes.length=price (n+1)) (x : V) (y : W) : ¬T.Color U (n+2) x y := by
 intro e
 have small : T.nodes.length<price (n+2) := by rw [price,size]; omega
 have a := unmatchedMass c ne small (a:=[x]) (b:=[y]) (by simp) (by simp)
   (by simp [toneRecover (full:=false) e])
 rw [List.length_singleton] at a
 omega

end Tree
#print axioms Tree.unmatchedMass
#print axioms Tree.disjointAtMinimum
end
end Distance
