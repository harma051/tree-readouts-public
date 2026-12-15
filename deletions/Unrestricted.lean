import WholeTrace
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}

/-- No assumptions on the degrees, centers, inputs or construction of the trees.
    Any nonisomorphic tie in this window has unequal adjacency traces. -/
theorem firstInRange (c : T.Same U (n+2)) (ne : ¬T.Isomorphic U)
 (small : T.nodes.length<price (n+2)+2^(n+2)) :
 GF.Found (span (n+2)) (T.nodes.length-price (n+2)) T.trace U.trace := by
 have pos : T.nodes≠[] := by
   intro h
   exact ne (uniformBound (by rw [h,List.length_nil,price];omega) c)
 obtain ⟨v,_⟩ := List.exists_mem_of_ne_nil T.nodes pos
 obtain ⟨x,t,_⟩ := T.hasTop v
 have p := fullHistogram c
 obtain ⟨m,e⟩ := c
 have u := (respectsTop m (fun z => (e z).radius) _).mp t
 have d := (e x).radius
 let N := T.nodes.length+U.nodes.length
 have a : T.nodes.length≤N := by unfold N;omega
 have b : U.nodes.length≤N := by unfold N;omega
 rw [GF.fullTrace t a,GF.fullTrace u b]
 apply GF.finishGap
 have len : (T.woods true (n+1) (T.row (T.ecc x))).length=T.nodes.length := by
   rw [(topWoods (full:=true) t rfl (n+1)).length_eq,List.length_map]
 rw [←len]
 exact nearShapes (T.rowBand _) (by rw [d]; exact U.rowBand _)
   (((topWoods t rfl _).trans p).trans (topWoods u rfl _).symm)
   (by rwa [len]) N (by rwa [len]) (fun h => ne (twigIso t u rfl rfl a h))

theorem traceSeparates (c : T.Same U (n+2)) (ne : ¬T.Isomorphic U)
 (small : T.nodes.length<price (n+2)+2^(n+2)) : T.trace ≠ U.trace := by
 obtain ⟨_,_,_,_,bad⟩ := firstInRange c ne small
 exact fun h => bad (congrFun h _)

/-- The excess above the exact distance-only minimum is of order 2^r. -/
theorem unrestricted {r : Nat} (hr : 1≤r) (c : T.Same U r)
 (ne : ¬T.Isomorphic U) (e : ∀ k, T.trace k=U.trace k) :
 price r+2^r≤T.nodes.length := by
 match r with
 | 0 => omega
 | 1 => exact Piece.spectralLower hr c ne e
 | _+2 => exact Nat.le_of_not_gt (fun small => traceSeparates c ne small (funext e))

#print axioms firstInRange
#print axioms unrestricted
end
end Distance.Tree
