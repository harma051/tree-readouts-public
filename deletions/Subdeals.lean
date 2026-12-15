import Deals
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l r : List V} {x y : V} {z w : W}

theorem groupField (e : T.tone true (n+1) x=T.tone true (n+1) y)
 (level : T.ecc x=k) (p : ∀ u∈l, T.child x u) (q : ∀ v∈r, T.child y v) :
 ∃ c, T.field false (k+1) c l ∧ T.field false (k+1) c r ∧ T.Exterior T true l r := by
 have rad : T.radial x=T.radial y := congrArg Prod.snd (toneHue e)
 refine ⟨32*T.radial x,?_,?_,?_⟩
 · intro u v
   exact ⟨by rw [←(p u v).2,level],T.radialStep (p u v)⟩
 · intro u v
   exact ⟨by rw [←(q u v).2,←toneE e,level],(T.radialStep (q u v)).trans (by rw [rad])⟩
 · intro u a v b eq rich
   exact childShell (p u a) (q v b) (toneE e) (seedShell (toneSeed e) rich) eq

namespace Grid
variable (G : Grid T U (T.tone true (n+1)) (U.tone true (n+1)) x y z w)

theorem step (e : G.Linked) (level : T.ecc x=k)
 (xy : T.tone true (n+1) x=T.tone true (n+1) y)
 (xw : T.tone true (n+1) x=U.tone true (n+1) w) :
 price (n+1)≤(T.woods true n G.a).length ∧
 ((T.woods true n G.a).length≤price (n+1) → Deal T T n (k+1) G.a G.d) := by
 have p (u) (v : u∈G.a) := T.kid.mp (G.row.mem_iff.mpr (List.mem_append_left _ v))
 have q (u) (v : u∈G.d) := T.kid.mp (G.row'.mem_iff.mpr (List.mem_append_right _ v))
 obtain ⟨c,a,b,ext⟩ := groupField xy level p q
 have left : T.band G.a (k+1) := fun _ h => (a _ h).1
 have right : T.band G.d (k+1) := fun _ h => (b _ h).1
 have eq : (T.woods true n G.a).Perm (T.woods true n G.d) := by
   have h := toneKids (l:=[x]) (r:=[w]) (full:=true) (n:=n) (T:=T) (U:=U) (by simp [xw])
   simp only [children,List.flatMap_singleton] at h
   have m := transport G.col' (T.bundle true n) (U.bundle true n) (fun _ _ _ _ t => toneLocal t)
   have j := (G.row.trans List.perm_append_comm).flatMap_right (T.bundle true n)
   rw [List.flatMap_append] at m j
   exact peel ((j.symm.trans h).trans m.symm) (.refl _)
 have no : ∀ u∈G.a, ∀ v∈G.d, ¬(T.bundle true n u).Perm (T.bundle true n v) :=
   fun u i v j h => G.apart e u i v j (toneChild (p _ i) (q _ j) xy h)
 have len := (toneImmediate left right eq).length_eq
 simp only [List.length_map] at len
 have many := twoLeft (G.live e) len eq no
 have bound : price (n+1)≤(T.woods true n G.a).length :=
   toneCharge T T n a b ext eq many no
 exact ⟨bound,fun h => ⟨left,right,eq,many,no,Nat.le_antisymm h bound,fun _ => ⟨_,a,b,ext⟩⟩⟩

theorem descend (H : Deal T U (n+1) k [x,y] [z,w]) (e : G.Linked) (f : G.flip.Linked) :
 Deal T T n (k+1) G.a G.d ∧ Deal T T n (k+1) G.b G.c := by
 have p := H.pair.2.2 x (by simp) z (by simp)
 have q := H.pair.2.2 y (by simp) z (by simp)
 have r := H.pair.2.2 x (by simp) w (by simp)
 have a := G.step e (H.left _ (by simp)) (p.1.trans q.1.symm) r.1
 have b := G.flip.step f (H.left _ (by simp)) (p.1.trans q.1.symm) p.1
 have len := (G.row.flatMap_right (T.bundle true n)).length_eq
 rw [List.flatMap_append,List.length_append] at len
 have j : (T.woods true n G.a).length + (T.woods true n G.b).length + 1 = 2*price (n+1)+1 :=
   (congrArg (·+1) len.symm).trans ((T.trimToneLen (full:=true) n x).trans p.2)
 change price (n+1)≤(T.woods true n G.b).length ∧
   ((T.woods true n G.b).length≤price (n+1) → Deal T T n (k+1) G.b G.c) at b
 exact ⟨a.2 (by omega),b.2 (by omega)⟩

theorem transfer (G : Grid T U (T.tone true (n+1)) (U.tone true (n+1)) x y z w)
 (a : Deal T T n (k+1) G.a G.d) (b : Deal T T n (k+1) G.b G.c) (i) :
 ((G.a++G.c).map (T.twig i)).Perm ((U.kids z).map (U.twig i)) ∧
 ((G.b++G.d).map (T.twig i)).Perm ((U.kids w).map (U.twig i)) := by
 have small {l : List V} (h : (T.woods true n l).length=price (n+1))
     (v) (j : v∈l) : T.size v≤price (n+1) := by
   obtain ⟨u,p⟩ := extract j
   unfold woods at h
   rw [(p.flatMap_right _).length_eq,List.flatMap_cons,List.length_append,T.bundleLen] at h
   omega
 constructor
 · apply mapped G.col
   intro v j u _ e
   apply shortTwig e
   rcases List.mem_append.mp j with t|t
   · exact small a.size _ t
   · exact small (b.same.length_eq.symm.trans b.size) _ t
 · apply mapped G.col'
   intro v j u _ e
   apply shortTwig e
   rcases List.mem_append.mp j with t|t
   · exact small b.size _ t
   · exact small (a.same.length_eq.symm.trans a.size) _ t
end Grid
end
end Distance.Tree
