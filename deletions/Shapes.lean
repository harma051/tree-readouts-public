import Five
namespace Distance.Piece
open Classical
noncomputable section
variable {P Q : Piece} {n k : Nat}

/-- A rooted shape truncated at depth n, represented using multisets. -/
def Shape : Nat → Type
 | 0 => Unit
 | n+1 => Shape n → Nat

def starts (P : Piece) := P.nodes.filter fun z => decide (P.ht z=0)
def buds (P : Piece) (x : P.V) :=
 P.nodes.filter fun z => decide (P.d x z=1 ∧ P.ht z=P.ht x+1)

def shape (P : Piece) : (n : Nat) → P.V → Shape n
 | 0,_ => ()
 | n+1,x => bag ((P.buds x).map (P.shape n))

def tops (P : Piece) (n : Nat) := P.starts.map (P.shape n)

theorem shapeMatch (p : P.Basic) (q : Q.Basic) {x y} (a : P.C Q n x y) :
 P.shape n x=Q.shape n y := by
 induction n generalizing x y with
 | zero => rfl
 | succ n ih =>
   have h := a.depth
   obtain ⟨_,m,e⟩ := a
   have g : ((P.buds x).map m.f).Perm (Q.buds y) := by
     refine m.maps (List.Nodup.sublist List.filter_sublist p.once)
       (List.Nodup.sublist List.filter_sublist q.once) ?_
     intro z; simp only [buds,List.mem_filter,p.all,q.all,h,(e z).1,(e z).2.depth]
   rw [shape,shape]
   apply bagEq.mpr
   have v := g.map (Q.shape n)
   rw [List.map_map,show Q.shape n ∘ m.f=P.shape n from funext fun z => (ih (e z).2).symm] at v
   exact v

theorem topMatch (p : P.Basic) (q : Q.Basic) (a : P.Fits Q n) :
 (P.tops n).Perm (Q.tops n) := by
 obtain ⟨m,e⟩ := a
 have g : (P.starts.map m.f).Perm Q.starts := by
   refine m.maps (List.Nodup.sublist List.filter_sublist p.once)
     (List.Nodup.sublist List.filter_sublist q.once) ?_
   intro z; simp only [starts,List.mem_filter,p.all,q.all,(e z).depth]
 have v := g.map (Q.shape n)
 rw [List.map_map,show Q.shape n ∘ m.f=P.shape n from funext fun z => (shapeMatch p q (e z)).symm] at v
 exact v

theorem shapeLeft (P Q : Piece) (pos : 1≤k) (n x) :
 (P.mix Q k).shape n (.inl x)=P.shape n x := by
 induction n generalizing x with
 | zero => rfl
 | succ n ih =>
   have w : (P.mix Q k).buds (.inl x)=(P.buds x).map Sum.inl := by
     simp only [buds,mix,List.filter_append,List.filter_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
     have z (v) : ¬ (P.ht x+Q.ht v+k=1 ∧ Q.ht v=P.ht x+1) := by omega
     simp [z]
   rw [shape,w,List.map_map,shape,show (P.mix Q k).shape n ∘ Sum.inl=P.shape n from funext ih]

theorem shapeRight (P Q : Piece) (pos : 1≤k) (n y) :
 (P.mix Q k).shape n (.inr y)=Q.shape n y := by
 induction n generalizing y with
 | zero => rfl
 | succ n ih =>
   have w : (P.mix Q k).buds (.inr y)=(Q.buds y).map Sum.inr := by
     simp only [buds,mix,List.filter_append,List.filter_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
     have z (v) : ¬ (Q.ht y+P.ht v+k=1 ∧ P.ht v=Q.ht y+1) := by omega
     simp [z]
   rw [shape,w,List.map_map,shape,show (P.mix Q k).shape n ∘ Sum.inr=Q.shape n from funext ih]

theorem shapeSome (P : Piece) (n x) : P.plant.shape n (some x)=P.shape n x := by
 induction n generalizing x with
 | zero => rfl
 | succ n ih =>
   have w : P.plant.buds (some x)=(P.buds x).map some := by
     simp [buds,plant,List.filter_cons,List.filter_map,Function.comp_def]
   rw [shape,w,List.map_map,shape,show P.plant.shape n ∘ some=P.shape n from funext ih]

theorem plantTops (P : Piece) (n) : P.plant.tops (n+1)=[bag (P.tops n)] := by
 have w : P.plant.buds none=P.starts.map some := by
   simp [buds,starts,plant,List.filter_cons,List.filter_map,Function.comp_def]
 have z : P.plant.starts=[none] := by
   simp [starts,plant,List.filter_cons,List.filter_map,Function.comp_def]
 rw [tops,z,List.map_singleton,shape,w,List.map_map,show P.plant.shape n ∘ some=P.shape n from
    funext (P.shapeSome n)]
 rfl

theorem mixTops (P Q : Piece) (pos : 1≤k) (n) :
 (P.mix Q k).tops n=P.tops n ++ Q.tops n := by
 have w : (P.mix Q k).starts=P.starts.map Sum.inl ++ Q.starts.map Sum.inr := by
   simp [starts,mix,List.filter_map,Function.comp_def]
 rw [tops,w,List.map_append,List.map_map,List.map_map,show (P.mix Q k).shape n ∘ Sum.inl=P.shape n from
   funext (P.shapeLeft Q pos n),show (P.mix Q k).shape n ∘ Sum.inr=Q.shape n from
   funext (P.shapeRight Q pos n)]
 rfl

#print axioms topMatch
end
end Distance.Piece
