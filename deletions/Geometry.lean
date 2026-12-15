import Bags
namespace Distance

/-- Finite tree metric in units of one edge. For every destination there is
    a step towards it, and at most one neighbor fails to go farther away. -/
structure Tree (V : Type) where
 nodes : List V
 once : nodes.Nodup
 all : ∀ v, v ∈ nodes
 d : V → V → Nat
 zero : ∀ x y, d x y=0 ↔ x=y
 sym : ∀ x y, d x y=d y x
 tri : ∀ x y z, d x z ≤ d x y + d y z
 step : ∀ x y, x ≠ y → ∃ z, d x z=1 ∧ d z y + 1=d x y
 split : ∀ x y u v, d x u=1 → d x v=1 → u≠v →
   d u y=d x y+1 ∨ d v y=d x y+1

namespace Tree
variable {V : Type} (T : Tree V)

def ecc (x : V) := (T.nodes.map (T.d x)).foldr max 0

theorem far (x : V) : ∃ y, T.d x y=T.ecc x ∧ ∀ z, T.d x z≤T.ecc x := by
 have aux (l : List V) :
     let r := (l.map (T.d x)).foldr max 0
     (∃ y, T.d x y=r) ∧ ∀ z∈l, T.d x z≤r := by
   induction l with
   | nil => exact ⟨⟨x,(T.zero x x).mpr rfl⟩,by simp⟩
   | cons a l ih =>
     obtain ⟨⟨y,e⟩,k⟩ := ih
     simp only [List.map_cons,List.foldr_cons]
     constructor
     · by_cases b : T.d x a ≤ T.d x y
       · exact ⟨y,by omega⟩
       · exact ⟨a,by omega⟩
     intro z hz
     rcases List.mem_cons.mp hz with rfl|u
     · omega
     have := k z u; omega
 obtain ⟨⟨y,e⟩,k⟩ := aux T.nodes
 exact ⟨y,e,fun z => k z (T.all _)⟩

theorem lip (x y : V) : T.ecc y ≤ T.ecc x + T.d x y := by
 obtain ⟨z,e,_⟩ := T.far y
 obtain ⟨_,_,k⟩ := T.far x
 have := k z
 have := T.tri y x z
 rw [T.sym y x] at this; omega

theorem downhill (x u v : V) (a : T.d x u=1) (b : T.d x v=1)
 (h : T.ecc u≤T.ecc x) (k : T.ecc v≤T.ecc x) : u=v := by
 obtain ⟨y,e,_⟩ := T.far x
 obtain ⟨_,_,f⟩ := T.far u
 obtain ⟨_,_,g⟩ := T.far v
 by_cases p : u=v
 · exact p
 have := f y
 have := g y
 rcases T.split x y u v a b p with l|l <;> omega

def top (x : V) := ∀ y, T.ecc x ≤ T.ecc y

theorem uphill (x y : V) (a : T.d x y=1) (b : T.ecc x≤T.ecc y) (z)
 (e : T.d y z+1=T.d x z) :
 T.ecc y+T.d y z ≤ T.ecc z := by
 induction k : T.d y z generalizing x y with
 | zero =>
   have := (T.zero y z).mp k; subst y; omega
 | succ k ih =>
   obtain ⟨w,r,s⟩ := T.step y z (fun u => by have := (T.zero y z).mpr u; omega)
   have l := T.sym y x
   have t : T.ecc y<T.ecc w := by
     by_cases p : T.ecc w≤T.ecc y
     · obtain rfl := T.downhill y x w (by omega) r b p; omega
     · omega
   have := ih y w r (by omega) s (by omega)
   omega

theorem findParent (x : V) (h : ¬ T.top x) :
 ∃ y, T.d x y=1 ∧ T.ecc y+1=T.ecc x := by
 unfold top at h
 obtain ⟨z,k⟩ := Classical.not_forall.mp h
 obtain ⟨y,r,s⟩ := T.step x z (by intro e; subst z; omega)
 have u := T.lip y x
 rw [T.sym y x] at u
 by_cases t : T.ecc x≤T.ecc y
 · have := T.uphill x y r t z s; omega
 · exact ⟨y,r,by omega⟩

theorem centers {x y} (p : T.top x) (q : T.top y) (e : x≠y) : T.d x y=1 := by
 obtain ⟨z,r,s⟩ := T.step x y e
 have := T.uphill x z r (p z) y s
 have := q z; omega

theorem tied {x y} (e : T.d x y=1) (p : T.ecc x=T.ecc y) : T.top x := by
 apply Classical.byContradiction; intro h
 obtain ⟨z,r,s⟩ := T.findParent x h
 obtain rfl := T.downhill x y z e r (by omega) (by omega)
 omega

def child (x y) := T.d x y=1 ∧ T.ecc x+1=T.ecc y
def below (x y) := T.ecc x + T.d x y = T.ecc y

theorem decompose {x y} (e : T.below x y) (ne : x≠y) :
 ∃ z, T.child x z ∧ T.below z y := by
 obtain ⟨z,r,s⟩ := T.step x y ne
 have := T.lip x z
 have := T.lip z y
 unfold below at *
 exact ⟨z,⟨r,by omega⟩,by omega⟩

theorem descendant {x z y} (e : T.child x z) (h : T.below z y) :
 T.below x y ∧ T.d z y+1=T.d x y := by
 have := T.lip x y
 have := T.tri x z y
 unfold below at *
 obtain ⟨_,_⟩ := e
 constructor <;> omega

theorem disjoint {x y z v} (u : T.child x y) (w : T.child x z) (n : y≠z)
 (h : T.below y v) (k : T.below z v) : False := by
 have := (T.descendant u h).2
 have := (T.descendant w k).2
 rcases T.split x v y z u.1 w.1 n with l|l <;> omega

end Tree
end Distance
