import TotalVariation
namespace Distance.Examples
open Tree Piece

/-- Three paths of lengths 2,2,3 meeting at one vertex. -/
def tripod := tree (edgeOK.forest edgeOK) edgeOK

/-- Two central vertices each bearing one edge and one leaf. -/
def doubleFork := tree (edgeOK.forest singleton) (edgeOK.forest singleton)

def matchL : Fin 5 → ((stick.mix stick 2).linked stick).V
 | 0 => .inl none
 | 1 => .inl (some (.inl none))
 | 2 => .inl (some (.inl (some ())))
 | 3 => .inl (some (.inr none))
 | 4 => .inl (some (.inr (some ())))

def matchR : Fin 5 → ((stick.mix leaf 2).linked (stick.mix leaf 2)).V
 | 0 => .inl none
 | 1 => .inl (some (.inl none))
 | 2 => .inl (some (.inl (some ())))
 | 3 => .inr (some (.inl none))
 | 4 => .inr (some (.inl (some ())))

/-- The four-unit continuation of the overlap formula to r=0 fails. -/
theorem boundary :
 tripod.Same doubleFork 0 ∧ ¬tripod.Same doubleFork 1 ∧ tripod.Retains doubleFork 1 5 ∧
 tripod.nodes.length=8 ∧ doubleFork.nodes.length=8 ∧ 8<price 0+5 := by
 have p : (tripod.nodes.map (fun _ => ())).Perm (doubleFork.nodes.map (fun _ => ())) :=
   .refl _
 obtain ⟨f,g,a,b⟩ := assign (.inl none) (.inl none) p tripod.once doubleFork.once
 refine ⟨⟨⟨f,g,fun x => (a _ (tripod.all x)).2.1,fun y => (b _ (doubleFork.all y)).2.1⟩,
   fun _ => trivial⟩,?_,?_,rfl,rfl,by decide⟩
 · rintro ⟨m,h⟩
   have e := counts (T:=tripod) (U:=doubleFork) m tripod.deg doubleFork.deg
     (fun x => (h x).degree) 2
   exact absurd e (by decide +kernel)
 · refine ⟨Fin 5,[0,1,2,3,4],matchL,matchR,rfl,?_,?_,?_⟩
   · simp [matchL,linked,plant,mix,stick,leaf]
   · simp [matchR,linked,plant,mix,stick,leaf]
   intro i _
   have h : ∀ j, tripod.rowCode (matchL j)=doubleFork.rowCode (matchR j) := by decide +kernel
   obtain ⟨s,t,u,v⟩ := assign (matchL i) (matchR i) (sortedPerm (h i)) tripod.once doubleFork.once
   exact ⟨trivial,⟨s,t,fun x => (u _ (tripod.all x)).2.1,fun y => (v _ (doubleFork.all y)).2.1⟩,
     fun x => ⟨(u _ (tripod.all x)).2.2,trivial⟩⟩

#print axioms boundary
end Distance.Examples
