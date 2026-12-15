import ParityBound
namespace Distance.Tree
open Classical Profile
noncomputable section
variable {V : Type} {T : Tree V} {x y : V}

def six (j : Nat) : List Edge :=
 [(j+1,j+4),(j+2,j+5),(j+4,j+1),(j+3,j+2),(j+4,j+3),(j+5,j+4)]

theorem sixBalance (j : Nat) : Balanced (six j) := by
 change [j+1,j+2,j+4,j+3,j+4,j+5].Perm [j+4,j+5,j+1,j+2,j+3,j+4]
 have p : [j+4,j+3,j+4,j+5].Perm [j+4,j+5,j+3,j+4] :=
   (List.perm_append_comm (l₁:=[j+3,j+4]) (l₂:=[j+5])).cons _
 exact ((p.cons _).cons _).trans
   ((List.perm_append_comm (l₁:=[j+1,j+2]) (l₂:=[j+4,j+5])).append_right [j+3,j+4])

theorem sixOutside {j a b : Nat} (h : (a,b)∈six j) : 2*j+3<a+b := by
 simp [six] at h
 omega

theorem sixRows {j : Nat} {l : List V} (n : T.nodes.length=2*j+10)
 (d : T.d x y=2*j+3) (a : l.Nodup) (e : l.map (T.coords x y)=six j) :
 ((T.sides x y).map (T.coords x y)).Perm (six j) := by
 have r : ∀ v∈l, v∈T.sides x y := by
   intro v i
   have h : T.coords x y v∈six j := e ▸ List.mem_map.mpr ⟨_,i,rfl⟩
   have z := sixOutside h
   simp [sides,T.all,line,d,Ne.symm (Nat.ne_of_lt z)]
 obtain ⟨s,p⟩ := keepPart a
   (show (T.sides x y).Nodup from List.Nodup.sublist List.filter_sublist T.once) r
 have k := (T.axisRows x y).length_eq
 simp only [List.length_map,List.length_range] at k
 have z : (T.axis x y ++ T.sides x y).Perm T.nodes := List.filter_append_perm _ _
 have f := z.length_eq
 rw [List.length_append,p.length_eq,List.length_append] at f
 have g := congrArg List.length e
 rw [List.length_map,show (six j).length=6 from rfl] at g
 obtain rfl := List.eq_nil_of_length_eq_zero (show s.length=0 by omega)
 rw [List.append_nil] at p
 rw [←e]; exact p.map _

theorem sixTie {j : Nat} (h : ((T.sides x y).map (T.coords x y)).Perm (six j)) :
 T.Color T 1 x y := by
 have w : (T.axis x y ++ T.sides x y).Perm T.nodes := List.filter_append_perm _ _
 have e := ((h.map Prod.fst).trans (sixBalance j)).trans (h.map Prod.snd).symm
 have v := (T.axisFlip x y).map Prod.fst
 rw [List.map_map,List.map_map] at e v
 have p : (T.nodes.map (T.d x)).Perm (T.nodes.map (T.d y)) := by
   apply (w.map _).symm.trans
   apply List.Perm.trans _ (w.map _)
   rw [List.map_append,List.map_append]
   exact (show ((T.axis x y).map (T.d x)).Perm ((T.axis x y).map (T.d y)) from v).append e
 obtain ⟨f,g,a,b⟩ := assign x y p T.once T.once
 exact ⟨trivial,⟨f,g,fun i => (a _ (T.all i)).2.1,fun i => (b _ (T.all i)).2.1⟩,
   fun i => ⟨(a _ (T.all i)).2.2,trivial⟩⟩

theorem sixSplit {j : Nat} (h : ((T.sides x y).map (T.coords x y)).Perm (six j))
 (d : T.d x y=2*j+3) : ¬ T.Color T 2 x y := by
 intro t
 obtain ⟨z,_,k⟩ := List.mem_map.mp (h.mem_iff.mpr
   (show (j+2,j+5)∈six j by simp [six]))
 obtain ⟨a,b⟩ := Prod.mk.inj k
 have rad := t.radius
 obtain ⟨_,m,w⟩ := t.init
 have r := (w z).1
 have p : T.ecc z=T.ecc (m.f z) := (w z).2
 have u := T.nearer rad (show T.d x z<T.d y z by omega)
 have far : T.d x (m.f z)=j+5 := by
   by_cases g : T.d y (m.f z)<T.d x (m.f z)
   · have c := T.nearer rad.symm g
     rw [T.sym y x] at c; omega
   by_cases f : T.d y (m.f z)=T.d x (m.f z)
   · have := T.offParity x y (m.f z); omega
   have := T.nearer rad (show T.d x (m.f z)<T.d y (m.f z) by omega)
   omega
 have i : m.f z∈T.sides x y := by simp [sides,T.all,line]; omega
 have q := h.mem_iff.mp (List.mem_map.mpr ⟨_,i,rfl⟩)
 simp [six,coords] at q
 omega

end
end Distance.Tree
