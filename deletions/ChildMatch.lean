import DistanceColors
namespace Distance
open Classical
noncomputable section

variable {V W A : Type}

/-- Local bijection on two lists. The functions have arbitrary values off them. -/
theorem assign (v : V) (w : W) {l : List V} {r : List W} {u : V→A} {t : W→A}
 (h : (l.map u).Perm (r.map t)) (a : l.Nodup) (b : r.Nodup) :
 ∃ (f : V → W) (g : W → V),
 (∀ x∈l, f x∈r ∧ g (f x)=x ∧ u x=t (f x)) ∧
 (∀ y∈r, g y∈l ∧ f (g y)=y ∧ u (g y)=t y) := by
 induction l generalizing r with
 | nil =>
   have e := h.length_eq; simp at e
   obtain rfl := List.eq_nil_of_length_eq_zero e.symm
   exact ⟨fun _ => w,fun _ => v,by simp,by simp⟩
 | cons i l ih =>
   obtain ⟨j,s,p,e,q⟩ := takeMatch h
   obtain ⟨l1,l2⟩ := List.nodup_cons.mp a
   obtain ⟨s1,s2⟩ := List.nodup_cons.mp (p.nodup b)
   obtain ⟨f,g,m,n⟩ := ih q l2 s2
   refine ⟨fun x => if x=i then j else f x,fun y => if y=j then i else g y,?_,?_⟩
   · intro x hx
     rcases List.mem_cons.mp hx with rfl|k
     · simp [e,p.mem_iff]
     obtain ⟨z,d,c⟩ := m x k
     have h1 : x≠i := by intro y; subst x; contradiction
     have h2 : f x≠j := by intro y; rw [y] at z; contradiction
     simp only [if_neg h1,if_neg h2]
     exact ⟨p.mem_iff.mpr (List.mem_cons_of_mem _ z),d,c⟩
   · intro y hy
     rcases List.mem_cons.mp (p.mem_iff.mp hy) with rfl|k
     · simp [e]
     obtain ⟨z,d,c⟩ := n y k
     have h1 : y≠j := by intro x; subst y; contradiction
     have h2 : g y≠i := by intro x; rw [x] at z; contradiction
     simp only [if_neg h1,if_neg h2]
     exact ⟨List.mem_cons_of_mem _ z,d,c⟩

namespace Tree
variable (T : Tree V) (U : Tree W) (n : Nat)

structure Rule where
 go : V → W → V → W
 back : V → W → W → V
 left : ∀ a b, T.view n a=U.view n b → ∀ x, T.child a x →
   let y := go a b x
   U.child b y ∧ back a b y=x ∧ T.view n x=U.view n y
 right : ∀ a b, T.view n a=U.view n b → ∀ y, U.child b y →
   let x := back a b y
   T.child a x ∧ go a b x=y ∧ T.view n x=U.view n y

theorem build (h : T.nodes.length≤2^n) : Nonempty (T.Rule U n) := by
 have localMatch (a b) : ∃ (f : V → W) (g : W → V),
     T.view n a=U.view n b →
     (∀ x, T.child a x → U.child b (f x) ∧ g (f x)=x ∧ T.view n x=U.view n (f x)) ∧
     (∀ y, U.child b y → T.child a (g y) ∧ f (g y)=y ∧ T.view n (g y)=U.view n y) := by
   by_cases e : T.view n a=U.view n b
   · have c := childViews (promote _ _ _ e (Nat.le_trans (T.sizeBound a) h))
     obtain ⟨f,g,p,q⟩ := assign a b c (T.distinct a (fun k => k=1)) (U.distinct b (fun k => k=1))
     refine ⟨f,g,fun _ => ?_⟩
     simp only [←T.kid,←U.kid]
     exact ⟨p,q⟩
   · exact ⟨fun _ => b,fun _ => a,fun z => False.elim (e z)⟩
 let f (a b) := (localMatch a b).choose
 let g (a b) := (localMatch a b).choose_spec.choose
 exact ⟨f,g,fun a b e => ((localMatch a b).choose_spec.choose_spec e).1,
            fun a b e => ((localMatch a b).choose_spec.choose_spec e).2⟩

end Tree
end
end Distance
