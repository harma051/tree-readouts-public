import UniformBound
import OrbitBound

namespace Distance.Catalog
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- If two disjoint branches together have at most nine vertices, even
    one shared tag forces their entire records to agree. -/
def apart (bi : Bool) (a b : Code) : Bool :=
 (tags bi a).all fun v => !(tags bi b).contains v

def testSmall (n m : Nat) : Bool :=
 (trees n).all fun a => (trees m).all fun b =>
    copy a b || (apart false a b && apart true a b)

theorem smallCheck : ((List.range 9).all fun i =>
 ((List.range (8-i)).all fun j => testSmall (i+1) (j+1)))=true := by decide +kernel

theorem shared {n m : Nat} {a b : Code} {bi : Bool} {z : Row}
 (u : a∈trees n) (v : b∈trees m) (p : 0<n) (q : 0<m) (h : n+m≤9)
 (i : z∈tags bi a) (j : z∈tags bi b) : copy a b=true := by
 have t := List.all_eq_true.mp (List.all_eq_true.mp smallCheck (n-1)
   (List.mem_range.mpr (by omega))) (m-1) (List.mem_range.mpr (by omega))
 rw [Nat.sub_add_cancel p,Nat.sub_add_cancel q] at t
 have w := List.all_eq_true.mp (List.all_eq_true.mp t a u) b v
 rcases Bool.or_eq_true_iff.mp w with e|e
 · exact e
 have s := Bool.and_eq_true_iff.mp e
 have r : apart bi a b=true := by cases bi; exact s.1; exact s.2
 have g := List.all_eq_true.mp r z i
 simp [j] at g
end Distance.Catalog

namespace Distance.Tree
open Classical Catalog
noncomputable section
variable {V : Type} {T : Tree V} {x y a b : V}

/-- Equal endpoint hues pin down the two ancestors in a common field. -/
theorem sharedBundle {bi k c} (h : T.nodes.length≤9) (e : T.hue x=T.hue y)
 (u : T.below a x) (v : T.below b y)
 (p : T.site bi k c a) (q : T.site bi k c b) :
 (T.bundle false 0 a).Perm (T.bundle false 0 b) := by
 by_cases ne : a=b
 · subst b; exact .refl _
 have left := (allTags p).mem_iff.mpr (List.mem_map.mpr
   ⟨T.hue x,List.mem_map.mpr ⟨x,T.subMem.mpr u,rfl⟩,rfl⟩)
 have right := (allTags q).mem_iff.mpr (List.mem_map.mpr
   ⟨T.hue y,List.mem_map.mpr ⟨y,T.subMem.mpr v,rfl⟩,rfl⟩)
 rw [e] at left
 have := room (p.1.trans q.1.symm) ne
 have := T.trimLen 0 a
 have := T.trimLen 0 b
 have same := copyRows p q (shared (T.catalogued a).1 (T.catalogued b).1
   (by omega) (by omega) (by omega) left right)
 have r := same.map (fun z => (z,fun _ : Nat => 0))
 unfold stripRows at r
 rw [List.map_map,List.map_map] at r
 exact r

theorem traceTone (agree : ∀ {a b : V} {bi k c}, T.below a x → T.below b y →
 T.site bi k c a → T.site bi k c b → (T.bundle false 0 a).Perm (T.bundle false 0 b))
 (u : T.below a x) (v : T.below b y) (eq : T.ecc a=T.ecc b) :
 T.tone false 1 a=T.tone false 1 b := by
 induction m' : T.ecc a using Nat.strongRecOn generalizing a b with
 | ind m ih =>
   have same : T.top a ↔ T.top b := by simp only [top,eq]
   by_cases z : T.top a
   · have w := same.mp z
     exact topContext (.refl _) z w eq (agree u v
       (topField z eq _ (T.inRow.mpr eq)) (topField w rfl _ (T.inRow.mpr rfl)))
   obtain ⟨i,l,t⟩ := T.findParent a z
   obtain ⟨j,g,f⟩ := T.findParent b (mt same.mpr z)
   have p : T.child i a := ⟨(T.sym i a).trans l,t⟩
   have q : T.child j b := ⟨(T.sym j b).trans g,f⟩
   have r := (T.descendant p u).1
   have s := (T.descendant q v).1
   have k := ih (T.ecc i) (by omega) r s (by omega) rfl
   have a' : T.radial i=T.radial j := congrArg Prod.snd (toneHue k)
   exact toneChild p q k (agree (bi:=false) (k:=T.ecc b) (c:=32*T.radial j)
     u v ⟨eq,(T.radialStep p).trans (by rw [a'])⟩ ⟨rfl,T.radialStep q⟩)

theorem smallTone (h : T.nodes.length≤9) (e : T.hue x=T.hue y)
 (u : T.below a x) (v : T.below b y) (eq : T.ecc a=T.ecc b) :
 T.tone false 1 a=T.tone false 1 b :=
 traceTone (fun f g p q => sharedBundle h e f g p q) u v eq

theorem smallOrbit (h : T.nodes.length≤9) (e : T.hue x=T.hue y) : T.Orbit x y := by
 have t := smallTone h e (T.own x) (T.own y) (congrArg Prod.fst e)
 have le : T.nodes.length<price 1 := by change T.nodes.length<18; omega
 obtain ⟨R⟩ := T.build T _ (Nat.le_trans (Nat.le_of_lt le) (capacity 1))
 have p : T.nodes.length<2*(price 0+1) := by change T.nodes.length<10; omega
 exact pathOrbit R (toneE t) (fun _ _ u v z => fullView le _ (twins p (along (toneShade t) u v z)))

#print axioms smallOrbit
end
end Distance.Tree
