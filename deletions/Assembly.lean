import ChildMatch
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n : Nat}

theorem childNotTop {x y} (e : T.child x y) : ¬ T.top y := by
 intro h; have := h x; have := e.2; omega

theorem childUnique {x u v} (p : T.child u x) (q : T.child v x) : u=v := by
 have a := p.2
 have b := q.2
 exact T.downhill x u v (by rw [T.sym]; exact p.1) (by rw [T.sym]; exact q.1) (by omega) (by omega)

structure Plan (T : Tree V) (U : Tree W) (n : Nat) where
 initial : Match V W
 good : ∀ x, T.view n x=U.view n (initial.f x)
 centers : ∀ x, T.top x ↔ U.top (initial.f x)
 rule : T.Rule U n

namespace Plan
variable (P : T.Plan U n)

inductive Link : V → W → Prop
 | start (x) : T.top x → Link x (P.initial.f x)
 | step {a b} : Link a b → ∀ x, T.child a x → Link x (P.rule.go a b x)

variable {P} {x x' : V} {y y' : W}

theorem Link.label (e : P.Link x y) : T.view n x=U.view n y := by
 induction e with
 | start a _ => exact P.good a
 | step _ v h ih => exact (P.rule.left _ _ ih v h).2.2

theorem Link.top (e : P.Link x y) : T.top x ↔ U.top y := by
 cases e with
 | start => exact P.centers _
 | step r _ h =>
   have t := (P.rule.left _ _ r.label _ h).1
   exact iff_of_false (childNotTop h) (childNotTop t)

theorem Link.next (e : P.Link x y) (h : T.child x x') :
 ∃ z, U.child y z ∧ P.Link x' z :=
 ⟨_,(P.rule.left _ _ e.label x' h).1,.step e x' h⟩

theorem Link.prev (e : P.Link x y) (h : U.child y y') :
 ∃ z, T.child x z ∧ P.Link z y' := by
 obtain ⟨a,b,_⟩ := P.rule.right _ _ e.label _ h
 have t := Link.step e _ a
 rw [b] at t
 exact ⟨_,a,t⟩

theorem Link.functional (e : P.Link x y) (f : P.Link x y') : y=y' := by
 induction e generalizing y' with
 | start x h =>
   cases f with
   | start => rfl
   | step _ _ c => exact False.elim (childNotTop c h)
 | step u z a ih =>
   cases f with
   | start _ h => exact False.elim (childNotTop a h)
   | step v _ b =>
     obtain rfl := childUnique a b
     rw [ih v]

theorem Link.inverse (e : P.Link x y) (f : P.Link x' y) : x=x' := by
 induction e generalizing x' with
 | start x h =>
   have t := (P.centers x).mp h
   have u : T.top x' := f.top.mpr t
   have v : P.initial.f x = P.initial.f x' := f.functional (.start x' u)
   have := congrArg P.initial.g v
   rwa [P.initial.left,P.initial.left] at this
 | @step a b u z h ih =>
   have k := P.rule.left _ _ u.label z h
   have l : ¬ T.top x' := fun r => childNotTop k.1 (f.top.mp r)
   have aux {s t} (q : P.Link s t) (r : ¬ T.top s) :
       ∃ i j, P.Link i j ∧ U.child j t ∧ P.rule.back i j t=s := by
     cases q with
     | start _ e => contradiction
     | step v _ g =>
       have m := P.rule.left _ _ v.label _ g
       exact ⟨_,_,v,m.1,m.2.1⟩
   obtain ⟨i,j,v,w,t⟩ := aux f l
   obtain rfl := childUnique k.1 w
   obtain rfl := ih v
   exact k.2.1.symm.trans t

variable (P)
theorem covers (x) : ∃ y, P.Link x y := by
 induction k : T.ecc x using Nat.strongRecOn generalizing x with
 | ind k ih =>
   by_cases h : T.top x
   · exact ⟨_,.start x h⟩
   obtain ⟨z,a,b⟩ := T.findParent x h
   obtain ⟨w,e⟩ := ih (T.ecc z) (by omega) z rfl
   exact ⟨_,.step e x ⟨(T.sym _ _).trans a,b⟩⟩

theorem onto (y) : ∃ x, P.Link x y := by
 induction k : U.ecc y using Nat.strongRecOn generalizing y with
 | ind k ih =>
   by_cases h : U.top y
   · have g := (P.centers (P.initial.g y)).mpr (by rwa [P.initial.right])
     have z := Link.start (P:=P) _ g
     rw [P.initial.right] at z
     exact ⟨_,z⟩
   obtain ⟨z,a,b⟩ := U.findParent y h
   obtain ⟨w,e⟩ := ih (U.ecc z) (by omega) z rfl
   obtain ⟨t,_,f⟩ := e.prev (y':=y) ⟨(U.sym _ _).trans a,b⟩
   exact ⟨_,f⟩

def glued : Match V W where
 f x := (P.covers x).choose
 g y := (P.onto y).choose
 left x := (P.onto _).choose_spec.inverse (P.covers x).choose_spec
 right y := (P.covers _).choose_spec.functional (P.onto y).choose_spec

theorem links (x) : P.Link x (P.glued.f x) := (P.covers x).choose_spec

theorem branches (x z) : T.child x z ↔ U.child (P.glued.f x) (P.glued.f z) := by
 constructor
 · intro h
   obtain ⟨y,t,e⟩ := (P.links x).next h
   rwa [←e.functional (P.links z)]
 · intro h
   obtain ⟨y,t,e⟩ := (P.links x).prev h
   rwa [←e.inverse (P.links z)]

end Plan
end
end Distance.Tree
