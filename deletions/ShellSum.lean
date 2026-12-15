import PairRows
import Leading

namespace Distance
namespace Catalog
variable {A : Type}

theorem byPart (l : List A) (p : A→Bool) (f g w : A→Nat) (a b : Nat)
 (e : ∀ x∈l, f x + a*(if p x then w x else 0) = b*g x) :
 (l.map f).sum + a*((l.filter p).map w).sum = b*(l.map g).sum := by
 induction l with
 | nil => simp
 | cons x l ih =>
   have h := e x List.mem_cons_self
   have t := ih (fun i u => e i (by simp [u]))
   simp only [List.filter_cons,List.map_cons,List.sum_cons,Nat.mul_add]
   split <;> rename_i z <;> simp [z,Nat.mul_add] at h t ⊢ <;> omega

theorem flatLength (l : List A) {B : Type} (f : A → List B) :
 (l.flatMap f).length=(l.map (fun x => (f x).length)).sum := by
 induction l with
 | nil => rfl
 | cons x l ih => simp only [List.flatMap_cons,List.map_cons,List.sum_cons,List.length_append,ih]

theorem digit (l : List A) (f : A→Nat) :
 (l.map (fun z => 32^f z)).sum%31=l.length%31 := by
 have h (i : Nat) : 32^i%31=1 := by
   induction i with
   | zero => rfl
   | succ i ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
 induction l with
 | nil => rfl
 | cons x l ih =>
   rw [List.map_cons,List.sum_cons,Nat.add_mod,h,ih,List.length_cons,Nat.add_comm l.length,
       Nat.add_mod 1 l.length]
end Catalog

namespace Tree
open Classical Catalog
noncomputable section
variable {V W : Type} (T : Tree V)

def radial (x) := (T.nodes.map (fun z => 32^T.d x z)).sum
def down (x) := ((T.sub x).map (fun z => 32^T.d x z)).sum
def hue (x) := (T.ecc x,T.radial x)
def sky (k) := (T.nodes.map (fun z => 32^(T.ecc z-k))).sum

theorem downMod (x) : T.down x%31=T.size x%31 := digit _ _

theorem skyEq {U : Tree W} (e : (T.nodes.map T.hue).Perm (U.nodes.map U.hue)) (k) :
 T.sky k=U.sky k := by
 have a := sumPerm e (fun z => 32^(z.1-k))
 rw [List.map_map,List.map_map] at a; exact a

theorem radialStep {p x} (h : T.child p x) :
 T.radial x+1023*T.down x=32*T.radial p := by
 unfold radial down sub part
 apply byPart
 intro z _
 simp only [decide_eq_true_eq,and_true]
 split
 · rename_i a
   rw [←(T.descendant h a).2,Nat.pow_succ]; omega
 · rename_i a
   rw [(T.direction h z).resolve_right a,Nat.pow_succ]
   omega

theorem radialTop {x} (h : T.top x) :
 T.radial x+31*T.down x=32*T.sky (T.ecc x) := by
 unfold radial down sub part sky
 apply byPart
 intro z _
 simp only [decide_eq_true_eq,and_true]
 have hz := h z
 split
 · rename_i a
   rw [show T.ecc z-T.ecc x=T.d x z by unfold below at a; omega]
   omega
 · rename_i a
   obtain ⟨y,t,p⟩ := T.climb x rfl z hz
   have g : T.top y := fun w => t.symm ▸ h w
   have u := T.centers h g (by intro e; subst y; contradiction)
   have v := T.tri x y z
   have w := T.lip x z
   unfold below at p a
   rw [show T.d x z=T.ecc z-T.ecc x+1 by omega,Nat.pow_succ]
   omega

theorem downStep (x) : T.down x=1+32*((T.kids x).map T.down).sum := by
 unfold down
 rw [sumPerm (T.allBelow x),List.map_cons,List.sum_cons,(T.zero x x).mpr rfl,Nat.pow_zero]
 apply congrArg (1+·)
 have e (y) (v : y∈T.kids x) :
     ((T.sub y).map (fun z => 32^T.d x z)).sum=32*T.down y := by
   have g (s : List V) (p : ∀ z∈s, T.below y z) :
       (s.map (fun z => 32^T.d x z)).sum=32*(s.map (fun z => 32^T.d y z)).sum := by
     induction s with
     | nil => simp
     | cons a s ih =>
       rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
         ←(T.descendant (T.kid.mp v) (p a List.mem_cons_self)).2,Nat.pow_succ,
         ih (fun z u => p z (by simp [u])),Nat.mul_add]
       omega
   exact g _ (fun _ i => T.subMem.mp i)
 generalize f : T.kids x=l
 have g : ∀ y∈l, ((T.sub y).map (fun z => 32^T.d x z)).sum=32*T.down y :=
   fun y v => e y (by rwa [f])
 clear f
 induction l with
 | nil => simp
 | cons y l ih =>
   rw [List.flatMap_cons,List.map_append,sumCat,g _ List.mem_cons_self,ih
     (fun z u => g z (by simp [u])),List.map_cons,List.sum_cons,Nat.mul_add]
   rfl

theorem hueEq {U : Tree W} {x y} (e : T.Color U 1 x y) : T.hue x=U.hue y := by
 have t := e.radius
 obtain ⟨_,m,h⟩ := e
 have v := sumPerm (m.maps T.once U.once (fun z => iff_of_true (T.all _) (U.all _)))
   (fun z => 32^U.d y z)
 rw [List.map_map] at v
 have eq : (fun z => 32^U.d y z) ∘ m.f = (fun z => 32^T.d x z) := by
   funext z; simp only [Function.comp_apply,(h z).1]
 rw [eq] at v
 exact Prod.ext t v
end
end Tree
end Distance
