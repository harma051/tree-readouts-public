import Thresholds
namespace Distance.Tree
open Classical
noncomputable section

variable {V : Type} {T : Tree V} {x y a b : V} {n : Nat}

def swapAt (u v z : V) := if z=u then v else if z=v then u else z

theorem swapTwice (u v z : V) : swapAt u v (swapAt u v z)=z := by
 by_cases e : z=u
 · subst z; by_cases g : u=v <;> simp [swapAt,g]
 by_cases g : z=v
 · subst z; simp [swapAt,e]
 simp [swapAt,e,g]

theorem swapMaps {p : V → Prop} (e : p a) (f : p b) (z) (g : p z) : p (swapAt a b z) := by
 unfold swapAt; split
 · exact f
 · split <;> assumption

theorem swapLabel {A : Type} {f : V → A} (e : f a=f b) (z) :
 f (swapAt a b z)=f z := by
 unfold swapAt; split
 · rename_i h; rw [h,e]
 · split
   · rename_i h; rw [h,e]
   · rfl

/-- A system of local bijections with a specified path alignment. -/
def Aligned (R : T.Rule T n) (x y : V) :=
 ∀ a b u v, T.view n a=T.view n b → T.child a u → T.child b v →
    T.below u x → T.below v y → T.view n u=T.view n v → R.go a b u=v

theorem align (R : T.Rule T n) (x y : V) : ∃ S : T.Rule T n, Aligned S x y := by
 have localRule (a b : V) : ∃ (f : V → V) (g : V → V),
     T.view n a=T.view n b →
     (∀ u, T.child a u → T.child b (f u) ∧ g (f u)=u ∧ T.view n u=T.view n (f u)) ∧
     (∀ v, T.child b v → T.child a (g v) ∧ f (g v)=v ∧ T.view n (g v)=T.view n v) ∧
     ∀ u v, T.child a u → T.child b v → T.below u x → T.below v y →
       T.view n u=T.view n v → f u=v := by
   by_cases want : ∃ u v, T.child a u ∧ T.child b v ∧ T.below u x ∧ T.below v y ∧
          T.view n u=T.view n v
   · obtain ⟨u,v,h,i,s,t,w⟩ := want
     let tau := swapAt (R.go a b u) v
     refine ⟨tau ∘ R.go a b,R.back a b ∘ tau,?_⟩
     intro e
     have g := R.left a b e u h
     have ok (z) (k : T.child b z) : T.child b (tau z) := swapMaps g.1 i z k
     have eq (z) : T.view n (tau z)=T.view n z := swapLabel (g.2.2.symm.trans w) z
     refine ⟨?_,?_,?_⟩
     · intro z k
       obtain ⟨p,q,r⟩ := R.left a b e z k
       exact ⟨ok _ p,by simp only [Function.comp_apply,tau,swapTwice,q],r.trans (eq _).symm⟩
     · intro z k
       obtain ⟨p,q,r⟩ := R.right a b e _ (ok z k)
       exact ⟨p,by simp only [Function.comp_apply,q]; exact swapTwice _ _ _,r.trans (eq _)⟩
     · intro j k l m d c _
       have eu : u=j := T.uniqueAbove s d (h.2.symm.trans l.2)
       have ev : v=k := T.uniqueAbove t c (i.2.symm.trans m.2)
       subst j k
       simp [tau,swapAt]
   · exact ⟨R.go a b,R.back a b,fun e => ⟨R.left a b e,R.right a b e,
       fun u v h i s t w => False.elim (want ⟨u,v,h,i,s,t,w⟩)⟩⟩
 let f (a b) := (localRule a b).choose
 let g (a b) := (localRule a b).choose_spec.choose
 have laws (a b) := (localRule a b).choose_spec.choose_spec
 exact ⟨⟨f,g,fun a b e => (laws a b e).1,fun a b e => (laws a b e).2.1⟩,
    fun a b u v e => (laws a b e).2.2 u v⟩

end
end Distance.Tree
