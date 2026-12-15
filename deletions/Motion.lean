import OrbitBound
namespace Distance.Tree
variable {V : Type} {T : Tree V} {x y : V}

theorem shortens (T : Tree V) (f : V→V) (e : ∀ x z, T.d x z=1 → T.d (f x) (f z)=1)
 (a b : V) : T.d (f a) (f b)≤T.d a b := by
 induction h : T.d a b using Nat.strongRecOn generalizing a with
 | ind n ih =>
   by_cases g : a=b
   · subst a; rw [(T.zero _ _).mpr rfl]; omega
   obtain ⟨z,p,q⟩ := T.step a b g
   have := ih (T.d z b) (by omega) z rfl
   have := T.tri (f a) (f z) (f b)
   have := e _ _ p; omega

theorem Orbit.equal (h : T.Orbit x y) (n) : T.Color T n x y := by
 obtain ⟨m,rfl,z⟩ := h
 have d (a b) : T.d a b=T.d (m.f a) (m.f b) := by
   apply Nat.le_antisymm _ (T.shortens m.f (fun i j => (z i j).mp) a b)
   have l := T.shortens m.g (by intro i j; rw [z (m.g i) (m.g j),m.right,m.right]; exact id)
     (m.f a) (m.f b)
   rwa [m.left,m.left] at l
 induction n generalizing x with
 | zero => trivial
 | succ n ih => exact ⟨ih,m,fun a => ⟨d _ _,ih⟩⟩

theorem Orbit.same (h : T.Orbit x y) (n : Nat) : T.EC T n x y := (h.equal (n+1)).init
end Distance.Tree
