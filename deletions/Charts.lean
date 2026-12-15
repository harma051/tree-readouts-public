import DistanceColors
namespace Distance
noncomputable section
open Classical

def Label : Nat → Type
 | 0 => Nat
 | n+1 => Label n × (Nat → Label n → Nat)

def height : (n : Nat) → Label n → Nat
 | 0,z => z
 | n+1,z => height n z.1

/-- Truncate a vertex's recorded chain of ancestors to eccentricity k. -/
def ancestor (k : Nat) : (n : Nat) → Label n → Label n
 | 0,_ => k
 | n+1,z => (ancestor k n z.1,fun j => if j≤k then z.2 j else fun _ => 0)

namespace Tree
variable {V W : Type} (T : Tree V) (U : Tree W)

def chart (x : V) (i : Nat) :=
 T.nodes.filter (fun z => decide (2*i + T.d x z ≤ T.ecc x+T.ecc z))

theorem chartMem {x i z} : z∈T.chart x i ↔ 2*i+T.d x z≤T.ecc x+T.ecc z := by
 simp [chart,T.all]

theorem ownChart (x) : T.chart x (T.ecc x)=T.sub x := by
 unfold chart sub part
 apply List.filter_congr
 intro z _
 have := T.lip x z
 simp only [decide_eq_decide,below,and_true]
 omega

theorem above (x i) (h : T.ecc x<i) : T.chart x i=[] := by
 cases e : T.chart x i with
 | nil => rfl
 | cons z t =>
   have a := T.chartMem.mp (show z∈T.chart x i from e.symm ▸ List.mem_cons_self)
   have := T.lip x z; omega

theorem direction {p x} (h : T.child p x) (y) :
 T.d x y=T.d p y+1 ∨ T.below x y := by
 by_cases e : p=y
 · subst y; left; rw [T.sym,(T.zero p p).mpr rfl,h.1]
 obtain ⟨z,k,l⟩ := T.step p y e
 by_cases u : x=z
 · subst z
   have := T.lip x y
   have b := T.uphill p x h.1 (by have := h.2; omega) y l
   right; unfold below; omega
 rcases T.split p y x z h.1 k u with r|r
 · exact Or.inl r
 · omega

theorem inheritChart {p x} (h : T.child p x) {i} (a : i ≤ T.ecc p) :
 T.chart x i=T.chart p i := by
 unfold chart
 apply List.filter_congr
 intro z _
 have := h.2
 have := T.tri p x z
 have := h.1
 simp only [decide_eq_decide]
 rcases T.direction h z with u|u
 · omega
 · unfold below at u; omega

theorem belowChart {p x} (h : T.below p x) {i} (a : i≤T.ecc p) :
 T.chart x i=T.chart p i := by
 induction k : T.d p x using Nat.strongRecOn generalizing p with
 | ind k ih =>
   by_cases b : p=x
   · subst p; rfl
   obtain ⟨z,e,t⟩ := T.decompose h b
   have := e.2
   have := (T.descendant e t).2
   exact (ih (T.d z x) (by omega) t (by omega) rfl).trans (T.inheritChart e a)

def shade : (n : Nat) → V → Label n
 | 0,x => T.ecc x
 | n+1,x => (shade n x,fun i => bag ((T.chart x i).map (shade n)))

def cluster (n x) := (T.sub x).map (T.shade n)

theorem heightShade (n x) : height n (T.shade n x)=T.ecc x := by
 induction n with
 | zero => rfl
 | succ _ ih => exact ih

theorem cutShade {x p} (e : T.below p x) (n) :
 ancestor (T.ecc p) n (T.shade n x) = T.shade n p := by
 induction n with
 | zero => rfl
 | succ n ih =>
   rw [shade,ancestor,shade,ih]
   congr 1
   funext j
   by_cases a : j≤T.ecc p
   · simp only [if_pos a,T.belowChart e a]
   · rw [if_neg a,T.above p j (by omega)]
     funext z; simp [bag]

variable {T U} {n : Nat} {x : V} {y : W}

theorem equalE (e : T.shade n x=U.shade n y) : T.ecc x=U.ecc y := by
 rw [←T.heightShade n,←U.heightShade n,e]

theorem old (e : T.shade (n+1) x=U.shade (n+1) y) : T.shade n x=U.shade n y :=
 congrArg (Prod.fst : Label n × (Nat → Label n → Nat) → Label n) e

theorem localEq (e : T.shade (n+1) x=U.shade (n+1) y) :
 (T.cluster n x).Perm (U.cluster n y) := by
 have a := equalE e
 rw [shade,shade,Prod.mk.injEq] at e
 have b := congrFun e.2 (T.ecc x)
 rw [T.ownChart,a,U.ownChart] at b
 exact bagEq.mp b

theorem sizeEq (e : T.shade (n+1) x=U.shade (n+1) y) : T.size x=U.size y := by
 have z := (localEq e).length_eq
 simp only [cluster,List.length_map] at z
 exact z

theorem childEq {p q} (a : T.child p x) (b : U.child q y)
 (k : T.shade (n+1) p=U.shade (n+1) q)
 (u : T.shade n x=U.shade n y) (h : (T.cluster n x).Perm (U.cluster n y)) :
 T.shade (n+1) x=U.shade (n+1) y := by
 have z := equalE k
 have w := equalE u
 rw [shade,shade,Prod.mk.injEq] at k ⊢
 refine ⟨u,funext fun i => ?_⟩
 have := a.2
 by_cases t : i≤T.ecc p
 · have m := congrFun k.2 i
   rw [T.inheritChart a t,U.inheritChart b (by omega)]
   exact m
 by_cases v : i=T.ecc x
 · rw [v,T.ownChart,w,U.ownChart]
   exact bagEq.mpr h
 rw [T.above x i (by omega),U.above y i (by omega),List.map_nil,List.map_nil]

theorem recover (e : T.Color U (n+1) x y) : T.shade n x=U.shade n y := by
 induction n generalizing x y with
 | zero => exact e.radius
 | succ n ih =>
   obtain ⟨u,m,h⟩ := e
   rw [shade,shade,Prod.mk.injEq]
   refine ⟨ih u,funext fun i => ?_⟩
   have p : ((T.chart x i).map m.f).Perm (U.chart y i) := by
     refine m.maps (List.Nodup.sublist List.filter_sublist T.once)
       (List.Nodup.sublist List.filter_sublist U.once) ?_
     intro v
     rw [T.chartMem,U.chartMem,u.radius,(h v).1,(h v).2.radius]
   have w := p.map (U.shade n)
   rw [List.map_map,show U.shade n ∘ m.f=T.shade n from funext fun z => (ih (h z).2).symm] at w
   exact bagEq.mpr w
end Tree
end
end Distance
