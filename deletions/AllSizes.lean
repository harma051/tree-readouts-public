import ExactSize
namespace Distance.Tree

/-- Exact order, with a next-round partial match of the stated size. -/
theorem atOrder (r N : Nat) (hr : 1≤r) (h : price r≤N) :
 ∃ (V W : Type) (T : Tree V) (U : Tree W),
   T.nodes.length=N ∧ U.nodes.length=N ∧ T.Alike U r ∧ T.Same U r ∧
   ¬T.Same U (r+1) ∧ ¬T.Isomorphic U ∧ T.Retains U (r+1) (N-price r) := by
 by_cases f : price r=N
 · subst N
   obtain ⟨V,W,T,U,a,b,c,_,p,q,g⟩ := Piece.examplePair r hr
   rw [Nat.sub_self]
   exact ⟨V,W,T,U,a,b,c,p,q,g,V,[],id,(Classical.choose p).f,rfl,
     List.nodup_nil,List.nodup_nil,by simp⟩
 cases r with
 | zero => omega
 | succ n =>
   obtain ⟨m,rfl⟩ : ∃ m, N=price (n+1)+(m+1) := ⟨N-price (n+1)-1,by omega⟩
   obtain ⟨V,W,T,U,a,b,_,_,c,z,p⟩ := Piece.padded n m
   rw [Nat.add_sub_cancel_left]
   refine ⟨V,W,T,U,a,b,c,?_,z,fun g => z (forget (invariant g _)),p⟩
   obtain ⟨j,w⟩ := c
   exact ⟨j,fun v => (w v).weaken⟩

theorem exactUniformSize (r N : Nat) (hr : 1≤r) :
 (∃ (V W : Type) (T : Tree V) (U : Tree W), T.nodes.length=N ∧ U.nodes.length=N ∧
    T.Same U r ∧ ¬T.Isomorphic U) ↔ 14*4^r≤3*N+2 := by
 constructor
 · rintro ⟨V,W,T,U,h,g,c,b⟩
   exact (exactUniform r N hr).mp ⟨V,W,T,U,by omega,by omega,c,b⟩
 · intro e
   have := formula r
   obtain ⟨V,W,T,U,a,b,_,c,_,g,_⟩ := atOrder r N hr (by omega)
   exact ⟨V,W,T,U,a,b,c,g⟩

/-- At every order at least the single-tree threshold, put the extra
    vertices between the two roots. This maximizes their distance for r≥2. -/
theorem atOrderOrbit (r N : Nat) (hr : 1≤r) (h : 7*4^r+2≤3*N) :
 ∃ (V : Type) (T : Tree V) (x y : V), T.nodes.length=N ∧
   7*4^r+3*T.d x y=3*N+1 ∧ T.EC T r x y ∧ T.Color T r x y ∧
   ¬T.Color T (r+1) x y ∧ ¬T.Orbit x y := by
 cases r with
 | zero => omega
 | succ n =>
   have := formula n
   rw [Nat.pow_succ] at h ⊢
   obtain ⟨V,T,x,y,t,d,e,f⟩ := Piece.separated n (N-(2*price n+1)) (by omega)
   exact ⟨V,T,x,y,by omega,by omega,e,e.weaken,f,fun g => f (g.equal _)⟩

#print axioms atOrder
#print axioms exactUniformSize
#print axioms atOrderOrbit
end Distance.Tree
