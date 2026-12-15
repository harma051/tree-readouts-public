import Trees
namespace Deletion
open Tree
def one (f : Obs) : Obs := fun x => if x.size=1 then f x else 0

def cut1 : Tree → Func
 | nil => fun _ => 0
 | node a b => fun f =>
    f (erase (full a) (full b)) +
    cut1 a (fun x => f (keep x (full b))) +
    cut1 b (fun y => f (keep (full a) y))

theorem splitOne (t) (f : Obs) : deck t (one f) = cut1 t f := by
 induction t generalizing f with
 | nil => rfl
 | node a b ih ig =>
   have p (x) : deck b (both (one f) x) =
      one (fun x => f (keep x (full b))) x +
      low 0 (fun x => f (erase x (full b)) + deck b (one (fun y => f (keep x y)))) x := by
     have j := emptySet b
     by_cases hx : x.size=0
     · have e : both (one f) x = (fun y => one (fun z => f (keep x z)) y +
         low 0 (fun z => f (erase x z)) y) := by
         funext y
         simp [both,one,low,keep,erase,hx]
       rw [e,(finite b).sum]
       unfold layer at j
       rw [j]
       simp [one,low,hx,Int.add_comm]
     · have e : both (one f) x = low 0 (fun y => one (fun z => f (keep z y)) x) := by
         funext y
         simp only [both,one,low,keep,erase]
         repeat' first | split | omega | rfl | simp <;> first | omega | simp
       unfold layer at j
       rw [e,j]
       simp [low,hx]
   have j := emptySet a
   unfold layer at j
   rw [nodeDeck,join,funext p,(finite a).sum,j,ih,ig,cut1]
   dsimp only
   omega

def sCoeff (t) := mom (cut1 t)
theorem byOne (t) (f : Obs) : layer (deck t) 1 f = f (full t) + cut1 t f := by
 rw [←splitOne,←emptySet t f]
 unfold layer
 rw [←(finite t).sum]
 apply congrArg (deck t)
 funext x
 simp only [low,one]
 repeat' first | split | omega | rfl | simp <;> omega

theorem firstCoeff : coeff (diff (deck X) (deck Y)) 1 = minus (sCoeff X) (sCoeff Y) := by
 have e : layer (diff (deck X) (deck Y)) 1 = diff (cut1 X) (cut1 Y) := by
   funext f
   change layer (deck X) 1 f - layer (deck Y) 1 f = cut1 X f - cut1 Y f
   rw [byOne,byOne,roots]
   omega
 rw [coeff,e]; rfl
theorem seed : reduce (coeff (diff (deck X) (deck Y)) 1) = Threshold.h := by
 rw [firstCoeff,reduceMinus]
 have a : reduce (sCoeff X)=(1,3,2) := by decide +kernel
 have b : reduce (sCoeff Y)=(1,0,2) := by decide +kernel
 rw [a,b]
 exact Threshold.initial.2
end Deletion
