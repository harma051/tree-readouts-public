import MarkStep
namespace Distance.Piece
open Tree

/-- Two rooted forests, each missing its common parent. -/
structure Pair (n : Nat) (P Q : Piece) : Prop where
 left : P.Sound
 right : Q.Sound
 high : P.Tall (n+1)
 deep : Q.Tall (n+1)
 sizeL : P.nodes.length=price n
 sizeR : Q.nodes.length=price n
 agree : P.Fits Q n
 oneL : P.one (n+1)
 noneR : Q.noneGood (n+1)

def startL := (leaf.mix leaf 2).plant.mix leaf 2
def startR := leaf.plant.mix leaf.plant 2

theorem start : Pair 0 startL startR := by
 have single : leaf.one 0 := ⟨(),⟨rfl,trivial⟩,fun _ _ => rfl⟩
 have h : leaf.Tall 0 := ⟨fun _ => Nat.le_refl _,(),rfl⟩
 have unmarked : leaf.noneGood 1 := by
   rintro x ⟨_,i,j,ne,_⟩; exact ne rfl
 have q := noMark single.noPair
 refine ⟨((singleton.forest singleton).planted.forest singleton),
   singleton.planted.forest singleton.planted,?_,h.planted.mixed h.planted 2,rfl,rfl,?_,
   (justOne single.double).left unmarked (by decide),q.mix q (by decide)⟩
 · have t := (h.mixed h 2).planted
   obtain ⟨a,x,u⟩ := t
   refine ⟨?_,.inl x,u⟩
   rintro (y|y)
   · exact a y
   · exact Nat.zero_le _
 · let f : startL.V → startR.V
     | .inl none => .inl none
     | .inl (some (.inl u)) => .inl (some u)
     | .inl (some (.inr u)) => .inr (some u)
     | .inr _ => .inr none
   let g : startR.V → startL.V
     | .inl none => .inl none
     | .inl (some u) => .inl (some (.inl u))
     | .inr (some u) => .inl (some (.inr u))
     | .inr none => .inr ()
   exact ⟨⟨f,g,by rintro ((_ | (_|_))|_) <;> rfl,
     by rintro ((_ | _)|(_ | _)) <;> rfl⟩,by rintro ((_ | (_|_))|_) <;> rfl⟩

variable {P Q : Piece} {n : Nat}

theorem Pair.orders (a : Pair n P Q) (k) :
 (P.parallel Q k).nodes.length=price (n+1) ∧
 (P.crossed Q k).nodes.length=price (n+1) := by
 simp only [parallel,crossed,box,mix,plant,List.length_cons,List.length_append,
   List.length_map,a.sizeL,a.sizeR,price]
 omega

theorem Pair.more (a : Pair n P Q) : Pair (n+1) (P.parallel Q 2) (P.crossed Q 2) := by
 have l := (a.left.forest a.left).planted
 have r := (a.right.forest a.right).planted
 have c := (a.left.forest a.right).planted
 have t := (a.high.mixed a.deep 2).planted
 have m := a.oneL.more a.noneR (by decide : 1≤2)
 exact ⟨l.forest r,c.forest c,((a.high.mixed a.high 2).planted.mixed
    (a.deep.mixed a.deep 2).planted 2),t.mixed t 2,(a.orders 2).1,(a.orders 2).2,
    a.agree.arrange 2,m.1,m.2⟩

theorem pairs (n : Nat) : ∃ P Q, Pair n P Q := by
 induction n with
 | zero => exact ⟨_,_,start⟩
 | succ n ih =>
   obtain ⟨P,Q,p⟩ := ih
   exact ⟨_,_,p.more⟩

#print axioms pairs
end Distance.Piece
