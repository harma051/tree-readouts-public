import Assembly
namespace Distance.Tree
variable {V W : Type} (T : Tree V) (U : Tree W)

theorem edge (x z) :
 T.d x z=1 ↔ T.child x z ∨ T.child z x ∨ T.top x ∧ T.top z ∧ x≠z := by
 have a := T.lip x z
 have b := T.lip z x
 rw [T.sym z x] at b
 constructor
 · intro e
   rcases Nat.lt_trichotomy (T.ecc x) (T.ecc z) with l|l|l
   · exact Or.inl ⟨e,by omega⟩
   · exact Or.inr (.inr ⟨T.tied e l,T.tied ((T.sym _ _).trans e) l.symm,
       fun h => by have := (T.zero x z).mpr h; omega⟩)
   · exact Or.inr (.inl ⟨(T.sym _ _).trans e,by omega⟩)
 · rintro (h|h|⟨h,k,l⟩)
   · exact h.1
   · exact (T.sym _ _).trans h.1
   · exact T.centers h k l

def Isomorphic := ∃ m : Match V W, ∀ x z, T.d x z=1 ↔ U.d (m.f x) (m.f z)=1

variable {T U} {n : Nat}

theorem Plan.isomorphism (P : T.Plan U n) : T.Isomorphic U := by
 refine ⟨P.glued,?_⟩
 intro x z
 have h : P.glued.f x ≠ P.glued.f z ↔ x≠z := by
   constructor
   · intro a b; subst z; exact a rfl
   · intro a b
     have u := congrArg P.glued.g b
     rw [P.glued.left,P.glued.left] at u; exact a u
 rw [T.edge,U.edge,P.branches,P.branches,(P.links x).top,(P.links z).top,h]

/-- Every finite tree with at most 2^n vertices is identified among trees by
    n+2 rounds of distance-based color refinement from uniform colors. -/
theorem reconstruct (h : T.nodes.length≤2^n) (c : T.Same U (n+2)) :
 T.Isomorphic U := by
 obtain ⟨m,z⟩ := c
 obtain ⟨r⟩ := T.build U n h
 have p : T.Plan U n := ⟨m,fun x => projects (z x),respectsTop m (fun x => (z x).radius),r⟩
 exact p.isomorphism

#print axioms promote
#print axioms reconstruct
end Distance.Tree
