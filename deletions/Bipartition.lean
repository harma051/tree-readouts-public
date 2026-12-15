import UniqueOrbit
import FourPoint
import Eighteen
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {x y : V} {z : W} {n : Nat}

/-- Number of vertices in the bipartition class of x, including x. -/
def population (T : Tree V) (x : V) := (T.nodes.map (fun v => T.d x v%2)).count 0

theorem samePopulation (e : T.Color U (n+1) x z) : T.population x=U.population z := by
 obtain ⟨_,m,h⟩ := e
 exact counts (T:=T) (U:=U) m (fun i => T.d x i%2) (fun i => U.d z i%2)
   (fun i => by simp only [(h i).1]) 0

theorem oppositePopulation (d : T.d x y%2≠0) :
 T.population x+T.population y=T.nodes.length := by
 unfold population
 generalize T.nodes=l
 induction l with
 | nil => rfl
 | cons v l ih =>
   have e := T.offParity x y v
   rw [List.map_cons,List.map_cons,List.count_cons,List.count_cons,List.length_cons]
   simp only [beq_iff_eq]
   split <;> split <;> omega

theorem populationParity (h : 2*T.population x≠T.nodes.length) :
 T.d x y%2=0 ↔ T.population x=T.population y := by
 constructor
 · intro e
   have f : (fun v => T.d x v%2)=(fun v => T.d y v%2) := by
     funext v
     have := T.offParity x y v
     omega
   unfold population; rw [f]
 · intro g
   apply Classical.byContradiction
   intro d
   have := oppositePopulation d
   omega

/-- For unequal bipartition classes, a histogram match already pins
    down which center each vertex descends from, even in round one. -/
theorem preserveHalf (m : Match V W) (f : ∀ v, T.Color U (n+1) v (m.f v))
 (t : T.top x) (h : 2*T.population x≠T.nodes.length) (v) :
 T.below x v ↔ U.below (m.f x) (m.f v) := by
 have len := (m.maps T.once U.once (fun i => iff_of_true (T.all i) (U.all _))).length_eq
 rw [List.length_map] at len
 have b : 2*U.population (m.f x)≠U.nodes.length := by rwa [←samePopulation (f x),←len]
 have g : T.d x v%2=0 ↔ U.d (m.f x) (m.f v)%2=0 := by
   rw [populationParity h,populationParity b,samePopulation (f x),samePopulation (f v)]
 have u := (respectsTop m (fun i => (f i).radius) _).mp t
 have := (f v).radius
 have := (f x).radius
 have := t v
 have := u (m.f v)
 constructor
 · intro a
   apply Classical.byContradiction
   intro b
   have := centerDistance u _ b
   unfold below at a
   omega
 · intro b
   apply Classical.byContradiction
   intro a
   have := centerDistance t _ a
   unfold below at b
   omega

theorem centerPersists (m : Match V W) (f : ∀ v, T.Color U (n+1) v (m.f v))
 (t : T.top x) (h : 2*T.population x≠T.nodes.length) :
 T.Color U (n+2) x (m.f x) := by
 have p := fullHistogram (T:=T) (U:=U) (n:=n) ⟨m,f⟩
 have u := (respectsTop m (fun i => (f i).radius) _).mp t
 have q := m.maps (show (T.sub x).Nodup from T.distinct _ _)
   (show (U.sub (m.f x)).Nodup from U.distinct _ _)
   (fun v => by rw [T.subMem,U.subMem,preserveHalf m f t h])
 have g := q.map (U.tone true n)
 rw [List.map_map,show U.tone true n ∘ m.f=T.tone true n from
    funext fun v => (toneRecover (full:=true) (f v)).symm] at g
 exact fullColor (topContext p t u (f x).radius g)

theorem minimumBipartition (c : T.Same U (n+1)) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price (n+1)) (v) : 2*T.population v=T.nodes.length := by
 obtain ⟨x,t,_⟩ := T.hasTop v
 have bal : 2*T.population x=T.nodes.length := by
   apply Classical.byContradiction
   intro g
   obtain ⟨m,f⟩ := c
   exact disjointAtMinimum ⟨m,f⟩ ne h _ _ (centerPersists m f t g)
 by_cases d : T.d v x%2=0
 · by_cases e : 2*T.population v=T.nodes.length
   · exact e
   rw [(populationParity e).mp d,bal]
 have := oppositePopulation d
 omega

#print axioms centerPersists
#print axioms minimumBipartition
end
end Distance.Tree
