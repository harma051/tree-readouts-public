import FirstDistance
namespace Distance.Tree
variable {V : Type} (T : Tree V) {x y u z : V}

/-- A step either approaches the target or increases its distance by one. -/
theorem unitStep (e : T.d x u=1) (z : V) :
 T.d u z+1=T.d x z ∨ T.d u z=T.d x z+1 := by
 by_cases h : x=z
 · subst z; right; rw [T.sym,e,(T.zero _ _).mpr rfl]
 obtain ⟨w,a,b⟩ := T.step x z h
 by_cases q : u=w
 · subst w; exact .inl b
 rcases T.split x z u w e a q with i|i
 · exact .inr i
 · omega

theorem retreat (e : T.d x u=1) (q : T.d u y+1=T.d x y)
 (h : T.d u z=T.d x z+1) : T.d y z=T.d x z+T.d x y := by
 induction m : T.d u y using Nat.strongRecOn generalizing x u with
 | ind n ih =>
   by_cases t : u=y
   · subst u; omega
   obtain ⟨v,a,b⟩ := T.step u y t
   have ne : x≠v := fun k => by subst v; omega
   have c := T.split u z x v ((T.sym u x).trans e) a ne
   have f := ih _ (show T.d v y<n by omega) a b (by omega) rfl
   omega

theorem fourPoint (x y z w : V) :
 T.d x y+T.d z w≤max (T.d x z+T.d y w) (T.d x w+T.d y z) := by
 induction m : T.d x y using Nat.strongRecOn generalizing x with
 | ind n ih =>
   by_cases a : x=y
   · subst y
     have := T.tri z x w
     rw [T.sym z x] at this
     rw [(T.zero x x).mpr rfl] at m; omega
   obtain ⟨u,e,f⟩ := T.step x y a
   have k := T.tri z x w
   rw [T.sym z x] at k
   rcases T.unitStep e z with g|g
   · rcases T.unitStep e w with h|h
     · have := ih _ (show T.d u y<n by omega) u rfl; omega
     · have := T.retreat e f h; omega
   · have := T.retreat e f g; omega

theorem nearer (e : T.ecc x=T.ecc y) (s : T.d x z<T.d y z) :
 T.ecc z+T.d x y=T.ecc x+T.d y z := by
 obtain ⟨w,p,_⟩ := T.far z
 obtain ⟨v,q,a⟩ := T.far x
 obtain ⟨_,_,b⟩ := T.far y
 have := T.fourPoint x y z w
 have := T.fourPoint x v z y
 rw [T.sym v y,T.sym v z,T.sym z y] at this
 have := a w
 have := b w
 have := b v
 obtain ⟨_,_,c⟩ := T.far z
 have := c v
 omega

theorem closer (s : T.d x y<T.d x z+T.d y z) :
 ∃ w, T.d x w+1=T.d x z ∧ T.d y w+1=T.d y z := by
 have e : z≠x := by
   intro h; subst z
   rw [(T.zero x x).mpr rfl,T.sym y x] at s; omega
 obtain ⟨u,a,b⟩ := T.step z x e
 rcases T.unitStep a y with h|h
 · exact ⟨u,by rw [T.sym x u,T.sym x z]; exact b,by rw [T.sym y u,T.sym y z]; exact h⟩
 · have v := T.retreat a b h
   rw [T.sym z x,T.sym z y] at v; omega

theorem offParity (x y z : V) : (T.d x z+T.d y z)%2=T.d x y%2 := by
 induction m : T.d x z using Nat.strongRecOn generalizing z with
 | ind n ih =>
   have u := T.tri x z y
   rw [T.sym z y] at u
   by_cases e : T.d x y=T.d x z+T.d y z
   · omega
   obtain ⟨w,a,b⟩ := T.closer (show T.d x y<T.d x z+T.d y z by omega)
   have := ih _ (show T.d x w<n by omega) w rfl
   omega

end Distance.Tree
