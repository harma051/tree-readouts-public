import Leading
namespace Distance.Tree
variable {V W : Type} (T : Tree V) (U : Tree W)

/-- Distance refinement with eccentricity supplied at initialization. -/
def EC : Nat → V → W → Prop
 | 0,x,y => T.ecc x=U.ecc y
 | n+1,x,y => EC n x y ∧ ∃ m : Match V W, ∀ z,
      T.d x z=U.d y (m.f z) ∧ EC n z (m.f z)

def Alike (n : Nat) := ∃ m : Match V W, ∀ x, T.EC U n x (m.f x)

variable {T U} {n : Nat} {x : V} {y : W}

theorem EC.ecc (e : T.EC U n x y) : T.ecc x=U.ecc y := by
 induction n with
 | zero => exact e
 | succ n ih => exact ih e.1

theorem EC.weaken (e : T.EC U n x y) : T.Color U n x y := by
 induction n generalizing x y with
 | zero => trivial
 | succ n ih =>
   obtain ⟨p,m,z⟩ := e
   exact ⟨ih p,m,fun i => ⟨(z i).1,ih (z i).2⟩⟩

theorem record (e : T.EC U n x y) : T.shade n x=U.shade n y := by
 induction n generalizing x y with
 | zero => exact e.ecc
 | succ n ih =>
   obtain ⟨u,m,h⟩ := e
   rw [shade,shade,Prod.mk.injEq]
   refine ⟨ih u,funext fun i => ?_⟩
   have p : ((T.chart x i).map m.f).Perm (U.chart y i) := by
     refine m.maps (List.Nodup.sublist List.filter_sublist T.once)
       (List.Nodup.sublist List.filter_sublist U.once) ?_
     intro v
     rw [T.chartMem,U.chartMem,u.ecc,(h v).1,(h v).2.ecc]
   have w := p.map (U.shade n)
   rw [List.map_map,show U.shade n ∘ m.f=T.shade n from funext fun z => (ih (h z).2).symm] at w
   exact bagEq.mpr w

theorem initialized (h : T.nodes.length<price n) (c : T.Alike U n) :
 T.Isomorphic U := by
 obtain ⟨m,z⟩ := c
 exact fromLabels h m (fun x => record (z x))

#print axioms initialized
end Distance.Tree
