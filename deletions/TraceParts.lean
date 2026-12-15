import Central
namespace Distance

def Tree.trace {V : Type} (T : Tree V) (n : Nat) :=
 total T.nodes (fun x => T.walks x x n)

namespace Piece
open Series
variable {P Q R S : Piece}

theorem cutPlant (P : Piece) (f : P.plant.V → Int) :
 total P.plant.nodes f=f none+total P.nodes (fun x => f (some x)) := by
 simp only [total,plant,List.map_cons,List.sum_cons,List.map_map]; rfl

theorem sections (l : (P.mix Q 2).Sound) (r : (R.mix S 2).Sound) (n) :
 (tree l r).trace n =
 ((tree l r).walks (.inl none) (.inl none) n+
   ((onLeft l r).fst.subtrace n+(onLeft l r).snd.subtrace n))+
 ((tree l r).walks (.inr none) (.inr none) n+
   ((onRight l r).fst.subtrace n+(onRight l r).snd.subtrace n)) := by
 unfold Tree.trace
 change total ((P.box Q).mix (R.box S) 1).nodes _=_
 rw [cutSum]
 unfold box
 rw [cutPlant,cutPlant,cutSum,cutSum]
 rfl

def via (P : Piece) (f : Seq) := later (later (conv P.weighted f))

theorem parts (p : P.Sound) (q : Q.Sound)
 (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (m : (P.mix Q 2).Sound) (n) :
 (tree l r).trace n-(tree m m).trace n =
 leftGap l r m n+rightGap l r m n+
 ((P.via (leftGap l r m) n+Q.via (rightGap l r m) n)+
  (P.via (leftGap l r m) n+Q.via (rightGap l r m) n)) := by
 have a := (onLeft l r).fst.contribution (onLeft m m).fst p n
 have b := (onLeft l r).snd.contribution (onRight m m).fst p n
 have c := (onRight l r).fst.contribution (onLeft m m).snd q n
 have d := (onRight l r).snd.contribution (onRight m m).snd q n
 have y (i) : (tree m m).walks (.inr none) (.inr none) i=(tree m m).walks (.inl none) (.inl none) i :=
   (swapCopies (P.mix Q 2).plant 1).preserves m m (.inr none) i
 have v : (fun k => (tree l r).walks (.inl none) (.inl none) k-(tree m m).walks (.inr none) (.inr none) k)=
    leftGap l r m := by funext k; rw [y]; rfl
 have w : (fun k => (tree l r).walks (.inr none) (.inr none) k-(tree m m).walks (.inr none) (.inr none) k)=
    rightGap l r m := by funext k; rw [y]; rfl
 change _=P.via (leftGap l r m) n at a
 change _=Q.via (rightGap l r m) n at c
 change _=P.via (fun k => (tree l r).walks (.inl none) (.inl none) k-
    (tree m m).walks (.inr none) (.inr none) k) n at b
 change _=Q.via (fun k => (tree l r).walks (.inr none) (.inr none) k-
    (tree m m).walks (.inr none) (.inr none) k) n at d
 rw [v] at b
 rw [w] at d
 rw [sections,sections,y n]
 have e : leftGap l r m n=(tree l r).walks (.inl none) (.inl none) n-
    (tree m m).walks (.inl none) (.inl none) n := rfl
 have h : rightGap l r m n=(tree l r).walks (.inr none) (.inr none) n-
    (tree m m).walks (.inl none) (.inl none) n := rfl
 omega

#print axioms parts
end Piece
end Distance
