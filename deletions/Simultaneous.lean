import Adaptive
namespace Deletion.Signal
open Tree Hierarchy Play

/-- The normalized component has order (65*m*(3*q-2*m)-8)/3. -/
theorem buildOnline (q : Nat) (hq : 1≤q) :
 ∃ x y i, Good q x y i ∧ Matched q x y ∧
 (∀ n : Nat, 2^n ≤ q → Online n x y) ∧ vertices x=vertices y ∧
 12*(3*vertices x+8) = 65*(vertices (family q false)+1) := by
 induction q using Nat.strongRecOn with
 | ind q ih =>
   by_cases h : q<2
   · obtain rfl : q=1 := by omega
     have a : Matched 1 X Y := ⟨initialPair⟩
     have v : Matched 1 (start X) (start Y) := (((a.extend _).normalized).extend _).extend _
     refine ⟨_,_,_,initialGood,v,?_,rfl,by rw [order1 _ _ (by decide)]; rfl⟩
     intro n hn
     cases n with
     | zero => exact startOnline v (by decide)
     | succ n => have := Nat.two_pow_pos n; rw [Nat.pow_succ] at hn; omega
   obtain ⟨x,y,i,p,v,V,e,s⟩ := ih (q/2) (by omega) (by omega)
   obtain ⟨u,w,j,r,c,C,f,t⟩ := ih (q-q/2) (by omega) (by omega)
   have k := nextGood p r
   have l := v.crossed c
   rw [show q/2+(q-q/2)=q by omega] at k l
   refine ⟨_,_,_,k,l,?_,?_,?_⟩
   · intro n hn
     cases n with
     | zero => exact startOnline l hq
     | succ n =>
       rw [Nat.pow_succ] at hn
       exact ((advance (V n (by omega)) (C n (by omega))).extend _).extend _
   · simp only [norm,fork,vertices]; omega
   rw [build (by omega : 2≤q)]
   have a := equalOrder (q/2) (by omega)
   have b := equalOrder (q-q/2) (by omega)
   simp only [norm,fork,vertices,show vertices tip=3 by rfl,Bool.not_false]; omega

theorem buildMatched (q : Nat) (hq : 1≤q) :
 ∃ x y i, Good q x y i ∧ Matched q x y ∧ vertices x=vertices y ∧
 12*(3*vertices x+8) = 65*(vertices (family q false)+1) := by
 obtain ⟨x,y,i,g,v,_,e,z⟩ := buildOnline q hq
 exact ⟨x,y,i,g,v,e,z⟩

theorem buildGood (q : Nat) (hq : 1≤q) :
 ∃ x y i, Good q x y i ∧ vertices x=vertices y ∧
 12*(3*vertices x+8) = 65*(vertices (family q false)+1) := by
 obtain ⟨x,y,i,g,_,e,z⟩ := buildMatched q hq
 exact ⟨x,y,i,g,e,z⟩

theorem lineSize {x y} (e : vertices x=vertices y) (s) :
 vertices (line x y s) = 1 + s.length*(vertices x+1) := by
 induction s with
 | nil => simp [line,leaf,vertices]
 | cons i s ih =>
   have k : vertices (pick x y i)=vertices x := by cases i; exact e.symm; rfl
   rw [line,vertices,k,ih,List.length_cons,Nat.succ_mul s.length]
   omega

/-- At any threshold q, one code works for every word length.
    At fixed length the first distinguishing level is exactly q for every pair. -/
theorem exponential (q : Nat) (hq : 1≤q) :
 ∃ (encode : List Bool → Tree) (width : Nat),
 8*width ≤ 195*q*q ∧
 (∀ s, vertices (encode s)=7+s.length*width) ∧
 ∀ (s t : List Bool), s.length=t.length → s≠t → FirstAt q (encode s) (encode t) := by
 obtain ⟨x,y,i,g,e,z⟩ := buildGood q hq
 refine ⟨fun s => endCap (line x y s),vertices x+1,?_,?_,fun _ _ => distinguish g⟩
 · have a := upper q hq false
   rw [Nat.mul_assoc] at a
   rw [Nat.mul_assoc 195]; omega
 · intro s
   change vertices (endCap (line x y s)) = _
   rw [endCap,vertices,lineSize e,show vertices bulb=5 by rfl]; omega

#print axioms transmit
#print axioms exponential
end Deletion.Signal
