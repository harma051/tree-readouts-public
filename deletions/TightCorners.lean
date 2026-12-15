import TightExchange
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n : Nat}
 {x a : V} {y b : W}

theorem diagonalBound (m : Match V W) (e : ∀ v, T.Color U (n+2) v (m.f v))
 (ne : ¬T.Isomorphic U) (h : T.nodes.length=price (n+2)) (t : T.top x)
 (u : U.top y) (s : U.top b) (f : y≠b)
 (v) (i : v∈T.corner U m x y) :
 price (n+1) ≤ (T.woods true n (T.corner U m x y)).length ∧
 ((T.woods true n (T.corner U m x y)).length ≤ price (n+1) →
   (T.corner U m x y).length=2 ∧ 2*T.size v=price (n+1) ∧ (1≤n →
   ∀ w∈T.corner U m x y, T.tone true n w=T.tone true n v)) := by
 obtain ⟨a,r,d,z,_,_⟩ := balancedCenters ⟨m,e⟩ ne h t
 have o : x≠a := by intro j; have := (T.zero x a).mpr j; omega
 have p := diagonal m e t r o u s f (centerTone m e ne h t s)
 have left : T.band (T.corner U m x y) (T.ecc x+1) := fun _ g => (inCorner.mp g).1.2.symm
 have right : T.band (T.corner U m a b) (T.ecc x+1) := by
   intro w j
   rw [←(inCorner.mp j).1.2,Nat.le_antisymm (t a) (r x)]
 have no : ∀ j∈T.corner U m x y, ∀ w∈T.corner U m a b,
     ¬(T.bundle true n j).Perm (T.bundle true n w) := by
   intro j l w q eq
   have g := inCorner.mp l
   have k := inCorner.mp q
   have same := toneChild g.1 k.1 (toneRecover z) eq
   have out : w∉T.flank x := fun a' => (otherSide t r o).mp
     (flankMem.mp (childOnSide k.1)).1 (flankMem.mp a').1
   exact (otherSide u s f).mp k.2
     ((sideRigid m e ne h t u (childOnSide g.1) out same).mp g.2)
 cases n with
 | succ n =>
   have g := tightExchange left right p no v i
   exact ⟨g.1,fun h => ⟨(g.2 h).1,(g.2 h).2.1,fun _ => (g.2 h).2.2⟩⟩
 | zero =>
   have root := toneRecover (full:=true) z
   have rad : T.radial x=T.radial a := congrArg Prod.snd (toneHue root)
   have L : T.field false (T.ecc x+1) (32*T.radial x) (T.corner U m x y) :=
     fun _ j => ⟨left _ j,T.radialStep (inCorner.mp j).1⟩
   have R : T.field false (T.ecc x+1) (32*T.radial x) (T.corner U m a b) :=
     fun _ j => ⟨right _ j,(T.radialStep (inCorner.mp j).1).trans (by rw [rad])⟩
   have ext : T.Exterior T true (T.corner U m x y) (T.corner U m a b) := by
     intro j l w q eq rich
     exact childShell (inCorner.mp l).1 (inCorner.mp q).1 (toneE root)
       (seedShell (toneSeed root) rich) eq
   have cost : (if (T.corner U m x y).length=2 ∧
       (false=false → ∀ w∈T.corner U m x y, T.size w=9) then 18 else 19)≤
       (T.woods true 0 (T.corner U m x y)).length :=
     seedRoots L R ext p (twoChildren m e ne h t u s f) no
   rw [show price 1=18 from rfl]
   split at cost
   next hit =>
     have nine := hit.2 rfl v i
     exact ⟨cost,fun _ => ⟨hit.1,by omega,by omega⟩⟩
   next => exact ⟨by omega,fun h => False.elim (by omega)⟩

/-- The transport of the children themselves splits each half into two
    minimum exchanges, even if the matching scrambles descendants. -/
theorem tightCorner (m : Match V W) (e : ∀ v, T.Color U (n+2) v (m.f v))
 (ne : ¬T.Isomorphic U) (h : T.nodes.length=price (n+2)) (t : T.top x)
 (u : U.top y) (s : U.top b) (f : y≠b) :
 (T.corner U m x y).length=2 ∧
 (T.woods true n (T.corner U m x y)).length=price (n+1) ∧
 ∀ v∈T.corner U m x y, 2*T.size v=price (n+1) ∧ (1≤n →
   ∀ w∈T.corner U m x y, T.tone true n w=T.tone true n v) := by
 obtain ⟨_,_,_,_,_,half⟩ := balancedCenters ⟨m,e⟩ ne h t
 have a := twoChildren m e ne h t u s f
 have c := twoChildren m e ne h t s u (Ne.symm f)
 obtain ⟨v,i⟩ : ∃ v, v∈T.corner U m x y := by cases g : T.corner U m x y <;> simp_all
 obtain ⟨w,j⟩ : ∃ w, w∈T.corner U m x b := by cases g : T.corner U m x b <;> simp_all
 have l := diagonalBound m e ne h t u s f v i
 have r := (diagonalBound m e ne h t s u (Ne.symm f) w j).1
 have len := (List.Perm.flatMap_right (T.bundle true n) (cornerSplit T m x u s f)).length_eq
 rw [List.flatMap_append,List.length_append] at len
 have total := T.trimToneLen (full:=true) n x
 have z : (T.woods true n (T.corner U m x y)).length=price (n+1) := by
   rw [price] at h
   unfold woods at total l r ⊢
   omega
 exact ⟨(l.2 (Nat.le_of_eq z)).1,z,fun a p =>
   ((diagonalBound m e ne h t u s f a p).2 (Nat.le_of_eq z)).2⟩

#print axioms tightCorner
end
end Distance.Tree
