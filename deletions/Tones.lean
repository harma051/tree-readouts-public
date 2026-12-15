import SeedCost
namespace Distance
noncomputable section
open Classical

/-- The base remembers eccentricity and a single evaluation of the distance
    polynomial, optionally with the entire distance row. Later levels record histograms along the ancestor chain. -/
def Tone : Nat → Type
 | 0 => (Nat × Nat) × (Nat → Nat)
 | n+1 => Nat × (Nat → Tone n → Nat)

def altitude : (n : Nat) → Tone n → Nat
 | 0,z => z.1.1
 | _+1,z => z.1

def clipTone (k n : Nat) (z : Tone (n+1)) : Tone (n+1) :=
 (k,fun j => if j≤k then z.2 j else fun _ => 0)

namespace Tree
variable {full : Bool}
variable {V W : Type} (T : Tree V) {U : Tree W}

def tone (full : Bool) : (n : Nat) → V → Tone n
 | 0,x => T.seed full x
 | n+1,x => (T.ecc x,fun i => bag ((T.chart x i).map (tone full n)))

def bundle (full : Bool) (n x) := (T.sub x).map (T.tone full n)
def woods (full : Bool) (n) (l : List V) := l.flatMap (T.bundle full n)

theorem toneHeight (n x) : altitude n (T.tone full n x)=T.ecc x := by cases n <;> rfl

theorem toneClip {x p} (e : T.below p x) (n) :
 clipTone (T.ecc p) n (T.tone full (n+1) x) = T.tone full (n+1) p := by
 rw [tone,clipTone,tone]
 congr 1
 funext j
 by_cases a : j≤T.ecc p
 · simp only [if_pos a,T.belowChart e a]
 · rw [if_neg a,T.above p j (by omega)]
   funext z; simp [bag]

variable {T} {n : Nat} {x : V} {y : W}

theorem toneE (e : T.tone full n x=U.tone full n y) : T.ecc x=U.ecc y := by
 rw [←T.toneHeight (full:=full) n,←U.toneHeight (full:=full) n,e]

theorem toneLocal (e : T.tone full (n+1) x=U.tone full (n+1) y) :
 (T.bundle full n x).Perm (U.bundle full n y) := by
 rw [tone,tone,Prod.mk.injEq] at e
 have b := congrFun e.2 (T.ecc x)
 rw [T.ownChart,e.1,U.ownChart] at b
 exact bagEq.mp b

theorem toneSize (e : T.tone full (n+1) x=U.tone full (n+1) y) : T.size x=U.size y := by
 have z := (toneLocal e).length_eq
 simp only [bundle,List.length_map] at z
 exact z

/-- The old label is the unique entry at minimum eccentricity. -/
theorem bundleHead (a : T.ecc x=U.ecc y) (p : (T.bundle full n x).Perm (U.bundle full n y)) :
 T.tone full n x=U.tone full n y := by
 have u : T.tone full n x ∈ T.bundle full n x := List.mem_map.mpr ⟨x,T.subMem.mpr (T.own _),rfl⟩
 obtain ⟨z,b,h⟩ := List.mem_map.mp (p.mem_iff.mp u)
 have := toneE h
 have w := U.subMem.mp b
 unfold below at w
 obtain rfl := (U.zero y z).mp (by omega)
 exact h.symm

theorem toneOld (e : T.tone full (n+1) x=U.tone full (n+1) y) :
 T.tone full n x=U.tone full n y := bundleHead (toneE e) (toneLocal e)

theorem toneSeed (e : T.tone full n x=U.tone full n y) : T.seed full x=U.seed full y := by
 induction n with
 | zero => exact e
 | succ n ih => exact ih (toneOld e)

theorem toneHue (e : T.tone full n x=U.tone full n y) : T.hue x=U.hue y :=
 congrArg Prod.fst (toneSeed e)

theorem toneShade (e : T.tone full n x=U.tone full n y) : T.shade n x=U.shade n y := by
 induction n generalizing x y with
 | zero => exact toneE e
 | succ n ih =>
   rw [shade,shade,Prod.mk.injEq]
   refine ⟨ih (toneOld e),funext fun i => ?_⟩
   rw [tone,tone,Prod.mk.injEq] at e
   exact bagEq.mpr (mapped (bagEq.mp (congrFun e.2 i)) _ _ (fun _ _ _ _ e => ih e))

theorem toneChild {p q} (a : T.child p x) (b : U.child q y)
 (k : T.tone full (n+1) p=U.tone full (n+1) q)
 (h : (T.bundle full n x).Perm (U.bundle full n y)) :
 T.tone full (n+1) x=U.tone full (n+1) y := by
 have z := toneE k
 have w : T.ecc x=U.ecc y := by rw [←a.2,←b.2,z]
 rw [tone,tone,Prod.mk.injEq] at k ⊢
 refine ⟨w,funext fun i => ?_⟩
 have := a.2
 by_cases t : i≤T.ecc p
 · rw [T.inheritChart a t,U.inheritChart b (by omega)]
   exact congrFun k.2 i
 by_cases v : i=T.ecc x
 · rw [v,T.ownChart,w,U.ownChart]
   exact bagEq.mpr h
 rw [T.above x i (by omega),U.above y i (by omega),List.map_nil,List.map_nil]

theorem toneRecover (e : T.Color U (n+1) x y) : T.tone full n x=U.tone full n y := by
 induction n generalizing x y with
 | zero =>
   apply seedEq (T.hueEq e)
   intro _
   obtain ⟨_,m,h⟩ := e
   have v := (m.maps T.once U.once (fun _ => iff_of_true (T.all _) (U.all _))).map (U.d y)
   rw [List.map_map,show U.d y ∘ m.f=T.d x from funext fun z => (h z).1.symm] at v
   exact v
 | succ n ih =>
   obtain ⟨u,m,h⟩ := e
   rw [tone,tone,Prod.mk.injEq]
   refine ⟨u.radius,funext fun i => ?_⟩
   have p : ((T.chart x i).map m.f).Perm (U.chart y i) := by
     refine m.maps (List.Nodup.sublist List.filter_sublist T.once)
       (List.Nodup.sublist List.filter_sublist U.once) ?_
     intro v
     rw [T.chartMem,U.chartMem,u.radius,(h v).1,(h v).2.radius]
   have w := p.map (U.tone full n)
   rw [List.map_map,show U.tone full n ∘ m.f=T.tone full n from funext fun z => (ih (h z).2).symm] at w
   exact bagEq.mpr w

end Tree
end
end Distance
