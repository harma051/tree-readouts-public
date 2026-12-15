import Alphabet
import Simultaneous
namespace Deletion.Codes
open Tree Signal Hierarchy

/-- Local data sufficient for decoding any number of consecutive symbols. -/
structure Reader (T : Symbol → Tree) (scale : Int) (atLevel : Stage → Nat)
 (strength : Stage → Int) : Prop where
 commonZero : ∀ a, atZero (T a)=mul scale unitV
 nonzero : scale ≠ 0
 live : ∀ j, strength j ≠ 0
 law : ∀ (j : Stage) (s t : Symbol),
   (j≠.row → paint .row s=paint .row t) → (j=.link → paint .col s=paint .col t) →
   Agree (atLevel j) (T s) (T t) ∧
   test (gap (atLevel j) (T s) (T t)) =
   ((paint j s : Int)-paint j t)*strength j

variable {T : Symbol → Tree} {scale : Int} {atLevel : Stage → Nat} {strength : Stage → Int}

def line (T : Symbol → Tree) : Word → Tree
 | [] => leaf
 | a::s => node (line T s) (T a)

theorem size {width : Nat} (h : ∀ a, vertices (T a)+1=width) (s : Word) :
 vertices (line T s) = 1 + s.length*width := by
 induction s with
 | nil => simp [line,leaf,vertices]
 | cons u s ih =>
   rw [line,vertices,ih,List.length_cons,Nat.succ_mul s.length]
   have := h u
   omega

theorem common (g : Reader T scale atLevel strength) (s : Word) :
 atZero (line T s) = mul ((16*scale)^s.length) lineV := by
 induction s with
 | nil => rw [line,zeroFull]; rfl
 | cons u s ih =>
   rw [line,zeroNode,ih,g.commonZero,mulBil,show bil lineV unitV=mul 16 lineV by rfl,mulMul,
      List.length_cons,Int.pow_succ,Int.mul_assoc,Int.mul_comm scale 16]

theorem send (g : Reader T scale atLevel strength) {s t : Word} (j : Stage)
 (len : s.length=t.length) (u : before j s t) :
 Agree (atLevel j) (line T s) (line T t) ∧
 scale * readout (gap (atLevel j) (line T s) (line T t)) =
 scale^s.length * ((number j s : Int)-number j t) * strength j := by
 induction s generalizing t with
 | nil =>
   cases t with
   | nil => exact ⟨by intro f k _; simp [diff],by simp [readout,gap,coeffDiff,minus,number]⟩
   | cons => simp at len
 | cons a s ih =>
   cases t with
   | nil => simp at len
   | cons b t =>
     have e : s.length=t.length := by simpa using len
     have ur (hj : j≠.row) : paint .row a=paint .row b ∧ s.map (paint .row)=t.map (paint .row) :=
       by simpa using u.1 hj
     have uc (hj : j=.link) : paint .col a=paint .col b ∧ s.map (paint .col)=t.map (paint .col) :=
       by simpa using u.2 hj
     obtain ⟨p,v⟩ := ih e ⟨fun hj => (ur hj).2,fun hj => (uc hj).2⟩
     obtain ⟨r,w⟩ := g.law j a b (fun hj => (ur hj).1) (fun hj => (uc hj).1)
     rw [line,line]
     refine ⟨chain (lhs p _) (rhs r _),?_⟩
     rw [twoChanges p r,readSum,g.commonZero,common g,readLeft,readRight,Int.mul_add,v,w,
       number,number,
       List.length_cons,e,Int.pow_succ,mulPower]
     simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,show ((16:Nat):Int)=16 by rfl,
       Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
     omega

theorem decode (g : Reader T scale atLevel strength) {s t : Word} (j : Stage)
 (len : s.length=t.length) (u : before j s t) (ne : s.map (paint j) ≠ t.map (paint j)) :
 FirstAt (atLevel j) (endCap (line T s)) (endCap (line T t)) := by
 obtain ⟨p,v⟩ := send g j len u
 refine separate (x:=endCap _) (y:=endCap _) (lhs p _) ?_
 rw [capRead p]
 have hd : (number j s : Int) - number j t ≠ 0 := by
   intro e; exact ne (unique len (by omega))
 have hp (n : Nat) : scale^n ≠ 0 := by
   induction n with
   | zero => rw [Int.pow_zero]; decide
   | succ n ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih (g.nonzero)
 have hn := g.live j
 refine Int.mul_ne_zero (by decide) ?_
 intro eq
 rw [eq,Int.mul_zero] at v
 exact Int.mul_ne_zero (Int.mul_ne_zero (hp _) hd) hn v.symm

def stage (s t : Word) : Stage :=
 if s.map (paint .row) = t.map (paint .row) then
   if s.map (paint .col) = t.map (paint .col) then .link else .col
 else .row

theorem classify {s t : Word} (ne : s≠t) :
 before (stage s t) s t ∧ s.map (paint (stage s t)) ≠ t.map (paint (stage s t)) := by
 unfold stage
 split
 · rename_i p
   split
   · rename_i r
     have u : before .link s t := ⟨fun _ => p,fun _ => r⟩
     exact ⟨u,fun v => ne (determined u v)⟩
   · rename_i r
     exact ⟨⟨fun _ => p,by simp⟩,r⟩
 · rename_i p
   exact ⟨by simp [before],p⟩

theorem reading (g : Reader T scale atLevel strength)
 {s t : Word} (len : s.length=t.length) (ne : s≠t) :
 FirstAt (atLevel (stage s t)) (endCap (line T s)) (endCap (line T t)) := by
 obtain ⟨u,v⟩ := classify ne
 exact decode g _ len u v

#print axioms send
end Deletion.Codes
