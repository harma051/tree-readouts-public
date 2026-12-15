import Channels
namespace Deletion.Messages
open Tree Signal Hierarchy Expansion
abbrev Letter := Bool × Bool
abbrev Word := List Letter

def line (x y : Tree) : Word → Tree
 | [] => leaf
 | (a,b)::s => node (line x y s) (component x y a b)

variable {x y : Tree} {q : Nat} {i : Int}
theorem size (h : vertices x = vertices y) (s : Word) :
 vertices (line x y s) = 1 + s.length*(16*(vertices x+1)) := by
 induction s with
 | nil => simp [line,leaf,vertices]
 | cons u s ih =>
   obtain ⟨a,b⟩ := u
   rw [line,vertices,ih,List.length_cons,Nat.succ_mul s.length]
   have := cellSize h a b; omega

theorem common (g : Good q x y i) (s : Word) :
 atZero (line x y s) = mul ((16*power i)^s.length) lineV := by
 induction s with
 | nil => rw [line,zeroFull]; rfl
 | cons u s ih =>
   obtain ⟨a,b⟩ := u
   rw [line,zeroNode,ih,scaleCell g,mulBil,show bil lineV unitV=mul 16 lineV by rfl,mulMul,
      List.length_cons,Int.pow_succ,Int.mul_assoc,Int.mul_comm (power i) 16]

def digit (late : Bool) (u : Letter) := if late then u.2 else u.1
def index (late : Bool) (q : Nat) := if late then 3*q else 2*q
def gain (late : Bool) (x y : Tree) (q : Nat) :=
 if late then fine x y q else big x y q

def agrees (late : Bool) (s t : Word) : Prop :=
 late=true → s.map Prod.fst=t.map Prod.fst

theorem directed (p : Agree q x y) (h : 0<q) (a b : Bool) :
 point (2*q) (deck (component x y a b)) =
 point (2*q) (deck (component x y a false)) := by
 cases b with
 | false => rfl
 | true =>
   have l := lowEqual p (fineEq a)
   have e (f : Obs) : layer (diff (deck (component x y a true)) (deck (component x y a false))) (2*q) f=0 := by
     have r := l (low (2*q) f) (fun _ => 0) (fun t ht => if_neg (by omega))
     exact r.trans (Finite.minus (finite _) (finite _)).zero
   apply Int.sub_eq_zero.mp
   rw [←pointMinus]
   simp only [point,test,coeff,mom,e]; omega

theorem block (p : Agree q x y) (h : 0<q) (late a b c d : Bool)
 (u : late=true → a=c) :
 Agree (index late q) (component x y a b) (component x y c d) ∧
 test (gap (index late q) (component x y a b) (component x y c d)) =
 ((↑(digit late (a,b)).toNat : Int)-(digit late (c,d)).toNat)*gain late x y q := by
 cases late
 · refine ⟨lowEqual p (coarseEq _ _ _ _),?_⟩
   change point (2*q) (diff _ _) = _ * test (gap (2*q) _ _)
   rw [pointMinus,directed p h a b,directed p h c d]
   have z : big x y q = point (2*q) (deck (component x y true false)) -
       point (2*q) (deck (component x y false false)) := pointMinus _ _ _
   change _ = _ * big x y q
   rw [z]
   cases a <;> cases c <;> simp [digit] <;> omega
 · obtain rfl := u rfl
   have v := invariant p h a
   change point (3*q) (diff _ _) = _ at v
   rw [pointMinus] at v
   have f : Agree (3*q) (component x y a true) (component x y a false) := lowEqual p (fineEq a)
   have back : Agree (3*q) (component x y a false) (component x y a true) := by
     intro i j e; have k := f i j e; unfold diff at *; omega
   constructor
   · cases b <;> cases d
     · intro i j _; simp [diff]
     · exact back
     · exact f
     · intro i j _; simp [diff]
   · change point (3*q) (diff _ _) = _ * fine x y q
     rw [pointMinus]
     cases b <;> cases d <;> simp [digit] <;> omega

theorem send (g : Good q x y i) (h : 0<q) {s t : Word} (late : Bool)
 (len : s.length=t.length) (u : agrees late s t) :
 Agree (index late q) (line x y s) (line x y t) ∧
 power i * readout (gap (index late q) (line x y s) (line x y t)) =
 (power i)^s.length * ((digits (s.map (digit late)) : Int)-digits (t.map (digit late))) * gain late x y q := by
 induction s generalizing t with
 | nil =>
   cases t with
   | nil => exact ⟨by intro f k _; simp [diff],by simp [readout,gap,coeffDiff,minus,digits]⟩
   | cons => simp at len
 | cons j s ih =>
   cases t with
   | nil => simp at len
   | cons k t =>
     obtain ⟨a,b⟩ := j
     obtain ⟨c,d⟩ := k
     have e : s.length=t.length := by simpa using len
     have z (hl : late=true) : a=c ∧ s.map Prod.fst = t.map Prod.fst := by simpa using u hl
     obtain ⟨p,v⟩ := ih e (fun hl => (z hl).2)
     obtain ⟨r,w⟩ := block g.small h late a b c d (fun hl => (z hl).1)
     rw [line,line]
     refine ⟨chain (lhs p _) (rhs r _),?_⟩
     rw [twoChanges p r,readSum,scaleCell g,common g,readLeft,readRight,Int.mul_add,v,w,
       List.map_cons,List.map_cons,digits,digits,List.length_map,List.length_map,
       List.length_cons,e,Int.pow_succ,mulPower]
     simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,show ((16:Nat):Int)=16 by rfl,
       Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
     omega

theorem decode (g : Good q x y i) (h : 0<q) {s t : Word} (late : Bool)
 (len : s.length=t.length) (u : agrees late s t) (ne : s.map (digit late) ≠ t.map (digit late)) :
 FirstAt (index late q) (endCap (line x y s)) (endCap (line x y t)) := by
 obtain ⟨p,v⟩ := send g h late len u
 refine separate (x:=endCap _) (y:=endCap _) (lhs p _) ?_
 rw [capRead p]
 have hd : (digits (s.map (digit late)) : Int) - digits (t.map (digit late)) ≠ 0 := by
   intro e; exact ne (unique (by simp [len]) (by omega))
 have hp (n : Nat) : (power i)^n ≠ 0 := by
   induction n with
   | zero => rw [Int.pow_zero]; decide
   | succ n ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih (powerNZ g)
 have hn : gain late x y q ≠ 0 := by
   cases late
   · exact (nonzero g h).1
   · exact (nonzero g h).2
 refine Int.mul_ne_zero (by decide) ?_
 intro eq
 rw [eq,Int.mul_zero] at v
 exact Int.mul_ne_zero (Int.mul_ne_zero (hp _) hd) hn v.symm

theorem determined {s t : Word}
 (p : s.map Prod.fst=t.map Prod.fst) (r : s.map Prod.snd=t.map Prod.snd) : s=t := by
 induction s generalizing t with
 | nil => cases t <;> simp_all
 | cons a s ih =>
   cases t with
   | nil => simp at p
   | cons b t =>
     simp only [List.map_cons,List.cons.injEq] at *
     exact ⟨Prod.ext p.1 r.1,ih p.2 r.2⟩

/-- All 4^d words have the same order. The first coordinate of the
    letters is revealed at 2q, the second at 3q given a fixed first word. -/
theorem twoMessages (q : Nat) (h : 0<q) :
 ∃ (encode : Word → Tree) (width : Nat),
 12*(3*width+5) = 65*(vertices (family q false)+1) ∧
 (∀ s, vertices (encode s) = 7+s.length*(16*width)) ∧
 ∀ (s t : Word), s.length=t.length → s≠t →
 FirstAt (if s.map Prod.fst=t.map Prod.fst then 3*q else 2*q) (encode s) (encode t) := by
 obtain ⟨x,y,i,g,e,z⟩ := buildGood q h
 refine ⟨fun s => endCap (line x y s),vertices x+1,by omega,?_,?_⟩
 · intro s
   change vertices (endCap (line x y s)) = _
   rw [endCap,vertices,size e,show vertices bulb=5 by rfl]; omega
 · intro s t len ne
   split
   · rename_i u
     exact decode g h true len (fun _ => u) (fun v => ne (determined u v))
   · rename_i u
     exact decode g h false len (fun l => False.elim (Bool.false_ne_true l)) u

#print axioms send
#print axioms twoMessages
end Deletion.Messages
