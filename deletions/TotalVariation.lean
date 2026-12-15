import FullProfiles
import AllSizes
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}

theorem fullHistogram (c : T.Same U (n+1)) :
 (T.nodes.map (T.tone true n)).Perm (U.nodes.map (U.tone true n)) := by
 obtain ⟨m,w⟩ := c
 have p := (m.maps T.once U.once (fun _ => iff_of_true (T.all _) (U.all _))).map (U.tone true n)
 rw [List.map_map,show U.tone true n ∘ m.f=T.tone true n from
   funext fun z => (toneRecover (w z)).symm] at p
 exact p

theorem fullMatch (m : Match V W)
 (p : (T.nodes.map (T.tone true n)).Perm (U.nodes.map (U.tone true n))) :
 T.Same U (n+1) := by
 by_cases live : ∃ x : V, True
 · obtain ⟨x,_⟩ := live
   obtain ⟨f,g,a,b⟩ := assign x (m.f x) p T.once U.once
   exact ⟨⟨f,g,fun v => (a _ (T.all v)).2.1,fun v => (b _ (U.all v)).2.1⟩,
     fun v => fullColor (a _ (T.all v)).2.2⟩
 · exact ⟨m,fun x => False.elim (live ⟨x,trivial⟩)⟩

/-- At the first separating update the unnormalized total variation
    of the color histograms is at least price (n+1), at any order. -/
theorem variation (p : T.Same U (n+1)) (split : ¬T.Same U (n+2)) :
 Gap (price (n+1)) (T.nodes.map (T.tone true (n+1))) (U.nodes.map (U.tone true (n+1))) :=
 toneJump (fullHistogram p) (fun q => split (fullMatch (Classical.choose p) q))

theorem Retains.limit (keep : T.Retains U (n+2) k)
 (p : T.Same U (n+1)) (split : ¬T.Same U (n+2)) :
 price (n+1)+k≤T.nodes.length := by
 obtain ⟨I,s,f,g,h,a,b,c⟩ := keep
 obtain ⟨_,q⟩ := keepPart a T.once (fun _ _ => T.all _)
 obtain ⟨_,z⟩ := keepPart b U.once (fun _ _ => U.all _)
 have i := q.map (T.tone true (n+1))
 have j := z.map (U.tone true (n+1))
 rw [List.map_append] at i j
 have e : ((s.map f).map (T.tone true (n+1))).Perm
     ((s.map g).map (U.tone true (n+1))) := by
   rw [List.map_map,List.map_map]
   exact List.Perm.of_eq (List.map_congr_left (fun v u => toneRecover (c v u)))
 have m := (variation p split).budget i j e
 simpa only [List.length_map,h] using m

/-- For a fixed order N, how many vertices can still match one-to-one
    when two trees first separate in round r+1? -/
theorem exactOverlap (r N K : Nat) (hr : 1≤r) :
 (∃ (V W : Type) (T : Tree V) (U : Tree W),
   T.nodes.length=N ∧ U.nodes.length=N ∧ T.Same U r ∧ ¬T.Same U (r+1) ∧
   ∃ k, K≤k ∧ T.Retains U (r+1) k) ↔ price r+K≤N := by
 constructor
 · rintro ⟨V,W,T,U,a,_,p,b,k,u,g⟩
   cases r with
   | zero => omega
   | succ n => have := g.limit p b; omega
 · intro h
   obtain ⟨V,W,T,U,a,b,_,p,g,_,e⟩ := atOrder r N hr (by omega)
   exact ⟨V,W,T,U,a,b,p,g,_,by omega,e⟩

#print axioms variation
#print axioms Retains.limit
#print axioms exactOverlap
end
end Distance.Tree
