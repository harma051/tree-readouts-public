import RowSharp
import MinimumCenters
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat} {x : V} {y : W}

theorem previousHist (c : T.Color U (n+1) x y) : T.Same U n := by
 obtain ⟨_,m,h⟩ := c
 exact ⟨m,fun z => (h z).2⟩

theorem rowProjection
 (g : Gap k (T.nodes.map (T.tone true n)) (U.nodes.map (U.tone true n))) (x : V) (y : W) :
 Gap k (T.inputRow n x) (U.inputRow n y) := by
 obtain ⟨p,u⟩ := g
 exact ⟨p ∘ Prod.snd,by rwa [projectHits,projectHits,T.readAll,U.readAll]⟩

/-- A split between two specified vertices forces a sharp dichotomy.
    If the old histograms agree we pay twice the minimum. If they differ
    then the previous global split itself accounts for one copy. -/
theorem rowDichotomy (c : T.Color U (n+2) x y) (s : ¬T.Color U (n+3) x y) :
 (T.Same U (n+2) ∧ Gap (2*price (n+1)) (T.inputRow (n+1) x) (U.inputRow (n+1) y)) ∨
 (¬T.Same U (n+2) ∧ Gap (price (n+1)) (T.inputRow (n+1) x) (U.inputRow (n+1) y)) := by
 by_cases p : T.Same U (n+2)
 · exact .inl ⟨p,rowVariationAcross p c s⟩
 · exact .inr ⟨p,rowProjection (variation (previousHist c) p) _ _⟩

/-- For unique centers of equal eccentricity the distance is a function
    of the old color. All surviving color matches survive as input entries. -/
theorem centeredBudget (tx : T.top x) (ox : ∀ v, T.top v → v=x)
 (ty : U.top y) (oy : ∀ v, U.top v → v=y) (e : T.ecc x=U.ecc y)
 (keep : T.Retains U (n+1) k) {d}
 (gap : Gap d (T.inputRow n x) (U.inputRow n y)) : d+k≤T.nodes.length := by
 obtain ⟨I,s,f,g,h,a,b,c⟩ := keep
 obtain ⟨_,q⟩ := keepPart a T.once (fun _ _ => T.all _)
 obtain ⟨_,z⟩ := keepPart b U.once (fun _ _ => U.all _)
 have i := q.map (T.coloredRow (T.tone true n) x)
 have j := z.map (U.coloredRow (U.tone true n) y)
 rw [List.map_append] at i j
 have r : ((s.map f).map (T.coloredRow (T.tone true n) x)).Perm
     ((s.map g).map (U.coloredRow (U.tone true n) y)) := by
   rw [List.map_map,List.map_map]
   apply List.Perm.of_eq
   apply List.map_congr_left
   intro v u
   have l : T.below x (f v) := T.subMem.mp (by rw [centerSub tx ox]; exact T.all _)
   have m : U.below y (g v) := U.subMem.mp (by rw [centerSub ty oy]; exact U.all _)
   have := (c v u).radius
   unfold below at l m
   exact Prod.ext (show T.d x (f v)=U.d y (g v) by omega) (toneRecover (c v u))
 simpa only [List.length_map,h,inputRow] using gap.budget i j r

/-- At every possible order, centers can realize exactly the smaller
    of the two costs. The trees themselves split one round earlier. -/
theorem sharpAfterSplit (n N : Nat) (h : price (n+1)<N) :
 ∃ (V W : Type) (T : Tree V) (U : Tree W) (x : V) (y : W),
 T.nodes.length=N ∧ U.nodes.length=N ∧ T.top x ∧ U.top y ∧
 ¬T.Same U (n+2) ∧ T.Color U (n+2) x y ∧ ¬T.Color U (n+3) x y ∧
 ∀ k, Gap k (T.inputRow (n+1) x) (U.inputRow (n+1) y) ↔ k≤price (n+1) := by
 obtain ⟨m,rfl⟩ : ∃ m, N=price (n+1)+(m+1) := ⟨N-price (n+1)-1,by omega⟩
 obtain ⟨V,W,T,U,a,b,⟨x,t,o⟩,⟨y,u,l⟩,⟨j,e⟩,s,g⟩ := Piece.padded n m
 have p : T.Same U (n+1) := ⟨j,fun v => (e v).weaken⟩
 obtain ⟨w,c⟩ := uniqueCenterMatch t o p
 have d := c.radius
 have ty : U.top w := by
   intro v
   have q := (e (j.g v)).weaken.radius
   rw [j.right] at q
   rw [←d,←q]
   exact t _
 obtain rfl := l w ty
 refine ⟨V,W,T,U,x,w,a,b,t,u,s,c,fun z => s (previousHist z),fun k => ?_⟩
 constructor
 · intro v; have := centeredBudget t o u l d g v; omega
 · intro v
   obtain ⟨f,r⟩ := rowProjection (variation p s) x w
   exact ⟨f,by omega⟩

/-- With no constraint on the two old histograms, this is the exact
    feasibility criterion for an upper bound B on unmatched inputs. -/
theorem exactAcrossRows (n N B : Nat) :
 (∃ (V W : Type) (T : Tree V) (U : Tree W) (x : V) (y : W),
 T.nodes.length=N ∧ U.nodes.length=N ∧ T.Color U (n+2) x y ∧ ¬T.Color U (n+3) x y ∧
 ¬Gap (B+1) (T.inputRow (n+1) x) (U.inputRow (n+1) y)) ↔
 price (n+1)<N ∧ price (n+1)≤B := by
 constructor
 · rintro ⟨V,W,T,U,x,y,a,_,c,s,no⟩
   have g : Gap (price (n+1)) (T.inputRow (n+1) x) (U.inputRow (n+1) y) := by
     rcases rowDichotomy c s with ⟨_,p,h⟩|⟨_,h⟩
     · exact ⟨p,by omega⟩
     · exact h
   constructor
   · obtain ⟨_,u⟩ := keepPart (show [x].Nodup by simp) T.once (fun _ _ => T.all _)
     obtain ⟨_,v⟩ := keepPart (show [y].Nodup by simp) U.once (fun _ _ => U.all _)
     have l := u.map (T.coloredRow (T.tone true (n+1)) x)
     have r := v.map (U.coloredRow (U.tone true (n+1)) y)
     rw [List.map_append] at l r
     have z := g.budget l r (by simp [coloredRow,(T.zero x x).mpr rfl,
       (U.zero y y).mpr rfl,toneRecover (full:=true) c])
     simp only [inputRow,List.length_map,List.length_singleton] at z
     omega
   · obtain ⟨p,h⟩ := g
     exact Nat.le_of_not_lt fun t => no ⟨p,by omega⟩
 · rintro ⟨h,u⟩
   obtain ⟨V,W,T,U,x,y,a,b,_,_,_,c,s,q⟩ := sharpAfterSplit n N h
   exact ⟨V,W,T,U,x,y,a,b,c,s,fun z => by have := (q _).mp z; omega⟩

#print axioms exactAcrossRows
#print axioms rowDichotomy
#print axioms sharpAfterSplit
end
end Distance.Tree
