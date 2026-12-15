import Plans
namespace Deletion.Three
open Plan

/-- Each dyadic tangent bounds the cost of every split plan. -/
theorem tangent (p : Plan) (j : Nat) :
 weight p + 20*2^j*2^j ≥ 30*2^j*level p := by
 induction p generalizing j with
 | seed =>
   have t := Nat.two_pow_pos j
   have u := Nat.mul_le_mul_left (2^j) (show 1≤2^j from t)
   rw [Nat.mul_one] at u
   have h := Nat.mul_le_mul_right (2^j-1) t
   rw [Nat.one_mul,Nat.mul_sub,Nat.mul_one] at h
   simp only [level,weight,Nat.mul_assoc,Nat.mul_one]; generalize 2^j = m at *; omega
 | branch p r l g =>
   rw [level,weight,Nat.mul_add]
   cases j with
   | zero =>
     have a := positiveLevel p; have b := positiveLevel r
     specialize l 0; specialize g 0
     simp only [Nat.pow_zero,Nat.mul_one] at *
     omega
   | succ j =>
     specialize l j; specialize g j
     rw [Nat.pow_succ,show 20*(2^j*2)*(2^j*2)=2*(2*(20*2^j*2^j)) by ac_rfl,
       show 30*(2^j*2)*level p=2*(30*2^j*level p) by ac_rfl,
       show 30*(2^j*2)*level r=2*(30*2^j*level r) by ac_rfl]
     omega

theorem optimal (p : Plan) :
 weight (balanced (level p)) ≤ weight p := by
 obtain ⟨j,a,b⟩ := bracket _ (positiveLevel p)
 have := exactSize _ _ a b
 have := tangent p j
 omega

theorem quadratic (p : Plan) : 10*level p*level p ≤ weight p := by
 have h := optimal p
 obtain ⟨j,a,b⟩ := bracket _ (positiveLevel p)
 have e := exactSize _ _ a b
 have u := Nat.mul_le_mul_left (level p-2^j) b
 rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_left_comm _ 2,Nat.mul_left_comm (2^j) 2,
   Nat.mul_comm (level p) (2^j)] at u
 have z := Nat.mul_le_mul_left (2^j) a
 rw [Nat.mul_assoc 20,Nat.mul_assoc 30] at e
 rw [Nat.mul_assoc 10]; omega

/-- Count abstract sites once per recursive subplan, before the
    two copies of each child are made in the physical tree. -/
def sites : Plan → List Nat
 | .seed => [1]
 | branch p r => (level p+level r)::(sites p ++ sites r)

def high (k : Nat) (L : List Nat) := L.filter (fun x => decide (k≤x))

theorem below (k : Nat) (p : Plan) (h : level p<k) : high k (sites p) = [] := by
 induction p with
 | seed => simp [level] at h; simp [sites,high,show ¬k≤1 by omega]
 | branch p r l g =>
   rw [level] at h
   specialize l (by omega); specialize g (by omega)
   unfold high at *
   simp [sites,show ¬k≤level p+level r by omega,l,g]

theorem capacity (k : Nat) (p : Plan) (h : k≤level p) :
 5*k*k*((high k (sites p)).length+1) ≤ weight p := by
 have bound := Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 10 h) h) (quadratic p)
 have e : 10*k*k=2*(5*k*k) := by rw [←Nat.mul_assoc,←Nat.mul_assoc]
 rw [e] at bound
 induction p with
 | seed =>
   rw [level] at h
   simp [sites,high,h,weight]
   rw [weight] at bound; omega
 | branch p r l g =>
   rw [level] at h
   have eq : (high k (sites (branch p r))).length =
       (high k (sites p)).length + (high k (sites r)).length + 1 := by
     simp [high,sites,h]
   rw [eq,weight,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
   rw [weight] at bound
   by_cases a : k≤level p
   · have lo := l a (by rw [←e]; exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 10 a) a) (quadratic p))
     rw [Nat.mul_add,Nat.mul_one] at lo
     by_cases b : k≤level r
     · have hi := g b (by rw [←e]; exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 10 b) b) (quadratic r))
       rw [Nat.mul_add,Nat.mul_one] at hi; omega
     · rw [below k r (by omega),List.length_nil,Nat.mul_zero]; omega
   · rw [below k p (by omega),List.length_nil,Nat.mul_zero]
     by_cases b : k≤level r
     · have hi := g b (by rw [←e]; exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 10 b) b) (quadratic r))
       rw [Nat.mul_add,Nat.mul_one] at hi; omega
     · rw [below k r (by omega),List.length_nil,Nat.mul_zero]; omega


theorem countSubset {s t : List Nat} (h : s.Nodup) (e : s ⊆ t) : s.length≤t.length := by
 induction s generalizing t with
 | nil => simp
 | cons a s ih =>
   obtain ⟨ha,hs⟩ := List.nodup_cons.mp h
   have ht : a∈t := e (by simp)
   have eq : s ⊆ t.erase a := by
     intro b hb
     have ne : b≠a := by intro same; rw [same] at hb; contradiction
     exact (List.mem_erase_of_ne ne).mpr (e (List.mem_cons_of_mem _ hb))
   have r := ih hs eq
   rw [List.length_erase_of_mem ht] at r
   cases t <;> simp_all <;> omega

def budget (ps : List Plan) := (ps.map weight).sum

theorem packing (k) (ps : List Plan) :
 5*k*k*(high k (ps.flatMap sites)).length ≤ budget ps := by
 induction ps with
 | nil => simp [budget,high]
 | cons p ps ih =>
   have l : 5*k*k*(high k (sites p)).length ≤ weight p := by
     by_cases h : k≤level p
     · have u := capacity k p h
       rw [Nat.mul_add,Nat.mul_one] at u; omega
     · rw [below k p (by omega)]; simp
   unfold high budget at *
   simp only [List.flatMap_cons,List.filter_append,List.length_append,List.map_cons,
     List.sum_cons,Nat.mul_add]
   omega

/-- A hierarchy using switch sites to supply the levels q through
    q+2m-1 has cubic cost, even counting all the internal sites. -/
theorem hierarchyLimit (q m : Nat) (ps : List Plan)
 (covers : ∀ j, j<2*m → q+j ∈ ps.flatMap sites) :
 5*m*m*m ≤ budget ps := by
 have u : List.range' (q+m) m ⊆ high m (ps.flatMap sites) := by
   intro n hn
   obtain ⟨i,hi,h⟩ := List.mem_range'.mp hn
   rw [Nat.one_mul] at h
   apply List.mem_filter.mpr
   exact ⟨by rw [show n=q+(m+i) by omega]; exact covers _ (by omega),by simp; omega⟩
 have h := countSubset (List.nodup_range' 1) u
 rw [List.length_range'] at h
 exact Nat.le_trans (Nat.mul_le_mul_left _ h) (packing _ _)

#print axioms optimal
#print axioms quadratic
#print axioms hierarchyLimit
end Deletion.Three
