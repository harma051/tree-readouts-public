import Tuning
import Alphabet
namespace Deletion.Codes
open Tree Signal Hierarchy Mixed

variable {x y : Tree} {q : Nat} {i : Int}

def pieces (x y : Tree) (a b c d : Bool) :=
 tune (node (Messages.component x y a b) (Messages.component x y c d))

def tile (x y : Tree) (s : Symbol) :=
 pieces x y (unpack s).1.1 (unpack s).1.2 (unpack s).2.1 (unpack s).2.2

theorem tileSize (h : vertices x=vertices y) (s) :
 vertices (tile x y s) = 32*(vertices x+1)+7 := by
 have u := Messages.cellSize h (unpack s).1.1 (unpack s).1.2
 have v := Messages.cellSize h (unpack s).2.1 (unpack s).2.2
 simp only [tile,pieces,tune,vertices,show vertices tip=3 by rfl,show vertices leaf=1 by rfl]
 omega

theorem tileZero (g : Good q x y i) (s) :
 atZero (tile x y s) = mul (factor i) unitV := tunedZero g _ _ _ _

theorem testAdjustSum (u v : Triple) :
 test (adjust (plus u v)) = test (adjust u)+test (adjust v) := by
 rw [adjustValue,adjustValue,adjustValue]
 simp only [plus]
 omega

theorem margins (g : Good q x y i) (h : 0<q) (late a b c d e f k l : Bool)
 (u : late=true → a=e ∧ c=k) :
 let n := Messages.index late q
 let r := fun s t => (Messages.digit late (s,t)).toNat
 Agree n (pieces x y a b c d) (pieces x y e f k l) ∧
 test (gap n (pieces x y a b c d) (pieces x y e f k l)) =
 ((↑(r a b + r c d) : Int) - ↑(r e f + r k l))*(16*Messages.power i*Messages.gain late x y q) := by
 dsimp only
 obtain ⟨p,v⟩ := Messages.block g.small h late a b e f (fun z => (u z).1)
 obtain ⟨r,w⟩ := Messages.block g.small h late c d k l (fun z => (u z).2)
 have m := chain (lhs p (Messages.component x y c d)) (rhs r _)
 refine ⟨tuneAgree m,?_⟩
 unfold pieces
 rw [tuneGap m,twoChanges p r,Messages.scaleCell g,Messages.scaleCell g,
     testAdjustSum,adjustOne,adjustOne,v,w]
 simp only [Int.natCast_add,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,
   Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
 omega

def level : Stage → Nat → Nat
 | .row,q => 2*q
 | .col,q => 3*q
 | .link,q => 5*q

def gain (j : Stage) (x y : Tree) (i : Int) (q : Nat) :=
 match j with
 | .row => 16*Messages.power i*Messages.big x y q
 | .col => 16*Messages.power i*Messages.fine x y q
 | .link => last x y q

theorem live (g : Good q x y i) (h : 0<q) (j) : gain j x y i q ≠ 0 := by
 have s := Int.mul_ne_zero (show (16:Int)≠0 by decide) (Messages.powerNZ g)
 cases j
 · exact Int.mul_ne_zero s (Messages.nonzero g h).1
 · exact Int.mul_ne_zero s (Messages.nonzero g h).2
 · exact (lastGap g h).2

theorem tileLaw (g : Good q x y i) (h : 0<q) (j : Stage) (s t : Symbol)
 (u : j≠.row → paint .row s=paint .row t) (v : j=.link → paint .col s=paint .col t) :
 Agree (level j q) (tile x y s) (tile x y t) ∧
 test (gap (level j q) (tile x y s) (tile x y t)) =
 ((paint j s : Int)-paint j t)*gain j x y i q := by
 cases j
 · exact margins g h false (unpack s).1.1 (unpack s).1.2 (unpack s).2.1 (unpack s).2.2
     (unpack t).1.1 (unpack t).1.2 (unpack t).2.1 (unpack t).2.2 (by simp)
 · exact margins g h true (unpack s).1.1 (unpack s).1.2 (unpack s).2.1 (unpack s).2.2
     (unpack t).1.1 (unpack t).1.2 (unpack t).2.1 (unpack t).2.2 (fun _ => sorted s t (u (by decide)))
 · have p := (lastGap g h).1
   rcases options s t (u (by decide)) (v rfl) with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact ⟨by intro a b _; simp [diff],by simp [gap,coeffDiff,minus,test]⟩
   · refine ⟨p,?_⟩
     change last x y q = (1-0)*last x y q
     simp
   · constructor
     · change Agree _ (tune (arrangement x y true)) (tune (arrangement x y false))
       intro a b e
       have z := p a b e
       unfold diff at z ⊢
       omega
     · change Messages.point (5*q) (diff (deck (tune (arrangement x y true))) (deck (tune (arrangement x y false)))) =
         (0-1)*Messages.point (5*q) (diff (deck (tune (arrangement x y false))) (deck (tune (arrangement x y true))))
       rw [Messages.pointMinus,Messages.pointMinus]; omega

end Deletion.Codes
