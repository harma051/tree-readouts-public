import Width
import AnySize
namespace Deletion.Sums
open Tree Signal Hierarchy Codes AnySize

variable {x y u w : Tree} {a b : Nat} {i j : Int}

theorem align (p : Matched a x y) (r : Matched b u w) (h : a<b)
 (k : Stage) (s t : Symbol)
 (e : k≠.row → paint .row s=paint .row t) (f : k=.link → paint .col s=paint .col t) :
 Matched (atLevel a b k) (piece x y u w s) (piece x y u w t) := by
 cases k
 · have z (m n) : Matched a (branch x y u w m) (branch x y u w n) :=
     (p.pickBoth _ _).both ((r.weaken (Nat.le_of_lt h)).pickBoth _ _)
   exact ((z _ _).both (z _ _)).normalized
 · have z (m n : Bool × Bool) (v : m.1=n.1) :
     Matched b (branch x y u w m) (branch x y u w n) := by
     unfold branch; rw [v]
     exact (Matched.same _ _).both (r.pickBoth _ _)
   have v := sorted _ _ (e (by decide))
   exact ((z _ _ v.2).both (z _ _ v.1)).normalized
 · rcases options s t (e (by decide)) (f rfl) with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact Matched.same _ _
   · exact p.crossed r
   · exact (p.crossed r).flip

theorem alignedWords (p : Matched a x y) (r : Matched b u w) (h : a<b)
 (k : Stage) {s t : Word} (len : s.length=t.length) (v : before k s t) :
 Matched (atLevel a b k) (Codes.line (piece x y u w) s) (Codes.line (piece x y u w) t) := by
 induction s generalizing t with
 | nil => cases t; exact Matched.same _ _; simp at len
 | cons m s ih =>
   cases t with
   | nil => simp at len
   | cons n t =>
     have ur (hj : k≠.row) : paint .row m=paint .row n ∧ s.map (paint .row)=t.map (paint .row) :=
       by simpa using v.1 hj
     have uc (hj : k=.link) : paint .col m=paint .col n ∧ s.map (paint .col)=t.map (paint .col) :=
       by simpa using v.2 hj
     exact (ih (t:=t) (by simpa using len) ⟨fun c => (ur c).2,fun c => (uc c).2⟩).both
       (align p r h k m n (fun c => (ur c).1) (fun c => (uc c).1))

/-- Simultaneous certification of all orders, all three integer slopes
    and the matched-set experiment guarantee. -/
theorem combined (a b : Nat) (ha : 0<a) (h : a<b) :
 ∃ (T : Nat → Word → Tree) (A B : Nat) (slope : Stage → Nat → Int),
 12*(3*A+5) = 65*(vertices (family a false)+1) ∧
 12*(3*B+5) = 65*(vertices (family b false)+1) ∧
 (∀ k s, vertices (T k s) = 6+s.length*(2*A+2*B+5)+k) ∧
 (∀ l d, slope l d ≠ 0) ∧
 ∀ (k : Nat) (s t : Word), s.length=t.length →
 ∀ l : Stage, before l s t →
 let n := atLevel a b l
 score n (T k s)-score n (T k t) = slope l s.length*((number l s:Int)-number l t) ∧
 (s.map (paint l)≠t.map (paint l) → certified n (T k s) (T k t)) := by
 obtain ⟨x,y,i,p,m,e,g⟩ := buildMatched a ha
 obtain ⟨u,w,j,r,o,f,z⟩ := buildMatched b (by omega)
 let P := piece x y u w
 let c (l : Stage) (d : Nat) := 16*(mass i j)^(d-1)*strength x y u w a b i j l
 have D := reader p r h
 have nz (l d) : c l d ≠ 0 :=
   Int.mul_ne_zero (Int.mul_ne_zero (by decide) (AnySize.power D.nonzero _)) (D.live _)
 refine ⟨fun k s => cap k (Codes.line P s),vertices x+1,vertices u+1,c,by omega,by omega,?_,nz,?_⟩
 · intro k s
   change vertices (cap k (Codes.line (piece x y u w) s))=_
   rw [capSize,Codes.size (pieceSize e f)]; omega
 intro k s t len l v
 obtain ⟨low,law⟩ := send D l len v
 have zero (u : s.length=0) : (number l s:Int)-number l t=0 := by
   have h : s=[] := List.eq_nil_of_length_eq_zero u
   have h' : t=[] := List.eq_nil_of_length_eq_zero (len.symm.trans u)
   rw [h,h',Int.sub_self]
 have cst := (transfer low k).trans (cancel D.nonzero zero law)
 have sm := alignedWords m o h l len v
 refine ⟨cst,fun ne => ⟨exactLevel low k ?_,((sm.extend _).extend _).protect⟩⟩
 intro eq
 have hd : (number l s:Int)-number l t≠0 := fun u => ne (Codes.unique len (by omega))
 rw [eq,Int.sub_self] at cst
 exact Int.mul_ne_zero (nz _ _) hd cst.symm

#print axioms combined
end Deletion.Sums
