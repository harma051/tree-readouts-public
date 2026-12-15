import UniqueOrbit
namespace Distance.Catalog

/-- The second base-32 digit is the child count at the component root.
    At a proper descendant it has one extra unit for the parent. -/
def slim (b : Nat) (z : Row) :=
 decide (z.2/32%32 ≤ b+(if z.1=1 then 0 else 1))

def thin (b : Nat) (x : Code) := x.rows.all (slim b)
def stock (b n : Nat) := (trees n).filter (thin b)
def moves (b n : Nat) : List Change := (stock b n).flatMap fun x =>
 ((stock b n).filter (different x)).map (fun y => (x,y))

theorem moveMem {b n} {a : Change} (h : a∈changes n) (x : thin b a.1=true)
 (y : thin b a.2=true) : a∈moves b n := by
 obtain ⟨u,i,j⟩ := List.mem_flatMap.mp h
 obtain ⟨v,k,rfl⟩ := List.mem_map.mp j
 exact List.mem_flatMap.mpr ⟨u,List.mem_filter.mpr ⟨i,x⟩,List.mem_map.mpr
   ⟨v,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨(List.mem_filter.mp k).1,y⟩,
     (List.mem_filter.mp k).2⟩,rfl⟩⟩
end Distance.Catalog

namespace Distance.Tree
open Classical Catalog
noncomputable section
variable {V : Type} (T : Tree V) {x : V} {b : Nat}

theorem downDigit (x) : T.down x%1024=(1+32*(T.kids x).length)%1024 := by
 have h (l : List V) : (l.map T.down).sum%32=l.length%32 := by
   induction l with
   | nil => rfl
   | cons a l ih =>
     rw [List.map_cons,List.sum_cons,List.length_cons]
     have := T.downStep a
     omega
 rw [T.downStep]
 have := h (T.kids x)
 omega

theorem slimRows (cap : ∀ v, T.deg v≤b+1) (small : T.size x<T.nodes.length)
 (z) (h : z∈T.rowsOf x) : slim b z=true ∧ (z.1=1 ∨ z.1%32=0) := by
 induction eqn : T.size x using Nat.strongRecOn generalizing x z with
 | ind n ih =>
   have a := hasRoom small
   have := cap x
   have m := T.downDigit x
   have root := T.downStep x
   rcases List.mem_cons.mp ((T.growRows x).mem_iff.mp h) with rfl|g
   · simp [slim]; omega
   obtain ⟨v,u,rfl⟩ := List.mem_map.mp g
   obtain ⟨y,i,j⟩ := List.mem_flatMap.mp u
   have t := T.smaller i
   obtain ⟨w,p⟩ := ih _ (by omega : T.size y<n) (by omega) v j rfl
   unfold slim at w
   have e : 32*v.1≠1 := by omega
   simp only [slim,liftRow,decide_eq_true_eq,if_neg e] at w ⊢
   refine ⟨?_,.inr (by omega)⟩
   rcases p with p|p
   · rw [p] at w ⊢
     simp only [if_pos] at w
     omega
   · have s : 32*v.1*T.down x%1024=0 := by
       have eq : v.1=32*(v.1/32) := by omega
       rw [eq,←Nat.mul_assoc,show 32*32=1024 from rfl, Nat.mul_assoc]
       exact Nat.mul_mod_right _ _
     split at w <;> omega

theorem thinEntry (cap : ∀ v, T.deg v≤b+1) (small : T.size x<T.nodes.length) :
 thin b (T.entry x)=true := by
 apply List.all_eq_true.mpr
 intro z h
 exact (T.slimRows cap small _ ((T.catalogued x).2.2.mem_iff.mp h)).1
end
end Distance.Tree
