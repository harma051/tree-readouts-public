import ForcedWalks
import OneMore

namespace Distance.Series
open Tree
variable {A B C X Y : Seq} {j : Nat} {c d : Int}

/-- Matching linear terms and a difference of order j imply
    matching quadratic sums through degree 2j-1. -/
theorem quadratic (pos : 0<j) (h : First (fun i => A i-C i) j c)
 (u : First (fun i => A i+B i-(C i+C i)) (j+j) d) (n : Nat) (l : n<j+j) :
 conv A A n+conv B B n=conv C C n+conv C C n := by
 have g : First (fun i => B i-C i) j (-c) := by
   constructor
   · intro k w
     have := h.1 k w
     have := u.1 k (by omega)
     dsimp only at *
     omega
   · have := h.2
     have := u.1 j (by omega)
     dsimp only at *
     omega
 have z (D : Seq) (b : Int) (e : First (fun i => D i-C i) j b) :
     conv D D n-conv C D n-(conv D C n-conv C C n)=0 := by
   have a := (lead _ _ e e).1 n l
   rw [diff,comm D,comm C,diff,diff] at a
   rw [comm C D] at *
   omega
 have lin0 := zeroL _ C u.1 l
 rw [diff] at lin0
 have x := lin A B C 1 n
 have y := lin C C C 1 n
 simp only [Int.one_mul] at x y
 have := z _ _ h
 have := z _ _ g
 rw [comm C A,comm C B] at *
 omega

theorem feedback (pos : 0<j) (h : First (fun i => A i-C i) j c)
 (u : First (fun i => A i+B i-(C i+C i)) (j+j) d)
 (v : ∀ k<j+j, X k=Y k) (n : Nat) (l : n<j+j) :
 conv A (conv A X) n+conv B (conv B X) n=
 conv C (conv C Y) n+conv C (conv C Y) n := by
 rw [←assoc,←assoc,←assoc]
 have e : conv (fun i => conv A A i+conv B B i) X n=
     conv (fun i => conv C C i+conv C C i) Y n :=
   sameConv (fun i b => quadratic pos h u i (by omega)) (fun i b => v i (by omega))
 have a := lin (conv A A) (conv B B) X 1 n
 have b := lin (conv C C) (conv C C) Y 1 n
 simp only [Int.one_mul] at a b
 rw [←a,←b,e]
end Distance.Series

namespace Distance.Piece
open Tree Series
variable {P Q : Piece}

theorem plantedStep (p : P.Sound) (z x k) :
 (rooted p).walks z x (k+1)=P.plant.input x (fun y => (rooted p).walks z y k) := by
 rw [Tree.walks]
 apply congrArg (total P.plant.nodes)
 funext y
 unfold Tree.adj
 change (if P.plant.d x y=1 then 1 else 0)*_ = _
 split <;> simp

def atRootBlock (p : P.Sound) : Block P (rooted p) where
 atV x := some x
 center := none
 inj := fun _ _ h => Option.some.inj h
 apart := by intro x h; cases h
 update := by intro z x k; rw [plantedStep,offRoot]

theorem rootOutput (p : P.Sound) : (atRootBlock p).row=P.plant.output := by
 have v (k : Nat) (x : P.plant.V) : (rooted p).walks none x k=P.plant.pulse x k := by
   induction k generalizing x with
   | zero =>
     cases x with
     | none => rw [Tree.walks,if_pos (((rooted p).zero _ _).mpr rfl)]; rfl
     | some x => rw [Tree.walks,if_neg (mt ((rooted p).zero _ _).mp (by simp))]; rfl
   | succ k ih => rw [plantedStep,pulse,funext ih]
 funext k
 exact (v k none).trans (P.readRoot (fun x => P.plant.pulse x k)).symm

theorem mixOutput (P Q : Piece) (n : Nat) :
 (P.mix Q 2).output n=P.output n+Q.output n := by
 have l (n : Nat) (x : P.V) : (P.mix Q 2).pulse (.inl x) n=P.pulse x n := by
   induction n generalizing x with
   | zero => rfl
   | succ n ih => rw [pulse,leftInput,pulse,funext ih]
 have r (n : Nat) (x : Q.V) : (P.mix Q 2).pulse (.inr x) n=Q.pulse x n := by
   induction n generalizing x with
   | zero => rfl
   | succ n ih => rw [pulse,rightInput,pulse,funext ih]
 unfold output roots
 rw [cutSum]
 simp only [l,r]
 rfl

variable {i : Nat} {c : Int}

abbrev forkRoot (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) :=
 atRootBlock (l.planted.forest r.planted)

theorem Lead.rootPair (e : P.Lead Q i c)
 (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (m : (P.mix Q 2).Sound) :
 let D := forkRoot l r
 let E := atRootBlock (m.planted.forest m.planted)
 (First (fun k => D.row k-E.row k) (i+2+(i+2)+2) (c*c+c*c)) ∧
 (First (fun k => D.fst.child.row k-E.fst.child.row k) (i+2) c) ∧
 (First (fun k => D.fst.child.row k-E.fst.child.row k+
   (D.snd.child.row k-E.fst.child.row k)) (i+2+(i+2)) (c*c+c*c)) := by
 let D := forkRoot l r
 let E := atRootBlock (m.planted.forest m.planted)
 let A := (P.box P).output
 let B := (Q.box Q).output
 let C := (P.box Q).output
 have a : First (fun k => A k-C k) (i+2) c := e.plus.raise.output l.planted m.planted
 have u : First (fun k => A k+B k-(C k+C k)) (i+2+(i+2)) (c*c+c*c) := by
   have t := e.more.output (l.planted.forest r.planted) (m.planted.forest m.planted)
   simp only [parallel,crossed,mixOutput] at t
   exact t
 have t : First (fun k => D.row k-E.row k) (i+2+(i+2)+2) (c*c+c*c) := by
   unfold D E forkRoot
   rw [rootOutput,rootOutput]
   exact e.more.raise.output (l.planted.forest r.planted).planted (m.planted.forest m.planted).planted
 have v (k) (h : k<i+2+(i+2)+2) : D.row k=E.row k := Int.sub_eq_zero.mp (t.1 k h)
 refine ⟨t,e.plus.localGap l m D.fst E.fst (fun k h => v _ (by omega)),?_⟩
 have z (k) (h : k≤i+2+(i+2)) :
     D.fst.child.row k-E.fst.child.row k+(D.snd.child.row k-E.fst.child.row k)=
     A k+B k-(C k+C k) := by
   rw [D.fst.decompose,D.snd.decompose,E.fst.decompose]
   change A k+later (later (conv A (conv A D.row))) k-
     (C k+later (later (conv C (conv C E.row))) k)+
     (B k+later (later (conv B (conv B D.row))) k-
     (C k+later (later (conv C (conv C E.row))) k))=_
   match k with
   | 0 | 1 => simp only [later]; omega
   | k+2 =>
     simp only [later]
     have w := feedback (by omega : 0<i+2) a u (X:=D.row) (Y:=E.row)
       (fun n g => v n (by omega)) k (by omega)
     omega
 exact ⟨fun k h => (z k (by omega)).trans (u.1 k h),(z _ (by omega)).trans u.2⟩

theorem rootSections {R S : Piece} (l : (P.mix Q 2).Sound) (r : (R.mix S 2).Sound)
 (n : Nat) :
 let D := atRootBlock (l.planted.forest r.planted)
 (rooted (l.planted.forest r.planted)).trace n =
 D.row n+((D.fst.child.row n+(D.fst.child.fst.subtrace n+D.fst.child.snd.subtrace n))+
 (D.snd.child.row n+(D.snd.child.fst.subtrace n+D.snd.child.snd.subtrace n))) := by
 unfold Tree.trace
 change total ((P.box Q).mix (R.box S) 2).plant.nodes _=_
 rw [cutPlant,cutSum]
 unfold box
 rw [cutPlant,cutPlant,cutSum,cutSum]
 rfl

def rootDiff (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (m : (P.mix Q 2).Sound) :=
 let D := forkRoot l r
 let E := atRootBlock (m.planted.forest m.planted)
 fun k => D.fst.child.row k-E.fst.child.row k

def otherDiff (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (m : (P.mix Q 2).Sound) :=
 let D := forkRoot l r
 let E := atRootBlock (m.planted.forest m.planted)
 fun k => D.snd.child.row k-E.fst.child.row k

theorem rootParts (p : P.Sound) (q : Q.Sound)
 (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (m : (P.mix Q 2).Sound) (n : Nat) :
 let D := forkRoot l r
 let E := atRootBlock (m.planted.forest m.planted)
 let f := rootDiff l r m
 let g := otherDiff l r m
 (rooted (l.planted.forest r.planted)).trace n-(rooted (m.planted.forest m.planted)).trace n =
 D.row n-E.row n+(f n+g n)+((P.via f n+Q.via g n)+(P.via f n+Q.via g n)) := by
 let D := forkRoot l r
 let E := atRootBlock (m.planted.forest m.planted)
 have y : E.snd.child.row=E.fst.child.row := by
   funext k
   rw [E.snd.decompose,E.fst.decompose]
   rfl
 have a := D.fst.child.fst.contribution E.fst.child.fst p n
 have b := D.fst.child.snd.contribution E.snd.child.fst p n
 have c := D.snd.child.fst.contribution E.fst.child.snd q n
 have d := D.snd.child.snd.contribution E.snd.child.snd q n
 change _=P.via (rootDiff l r m) n at a
 change _=Q.via (otherDiff l r m) n at c
 change _=P.via (fun k => D.fst.child.row k-E.snd.child.row k) n at b
 change _=Q.via (fun k => D.snd.child.row k-E.snd.child.row k) n at d
 rw [y] at b d
 dsimp only [rootDiff,otherDiff] at a c ⊢
 rw [rootSections l r,rootSections m m]
 change D.row n+((D.fst.child.row n+_)+(D.snd.child.row n+_))-
     (E.row n+((E.fst.child.row n+_)+(E.snd.child.row n+_)))=_
 rw [y]
 simp only [D,E,forkRoot] at a b c d ⊢
 omega

theorem Lead.vertexGap (e : P.Lead Q i c) (p : P.Sound) (q : Q.Sound)
 (l : (P.mix P 2).Sound) (r : (Q.mix Q 2).Sound) (m : (P.mix Q 2).Sound) :
 First (fun k => (rooted (l.planted.forest r.planted)).trace k-
   (rooted (m.planted.forest m.planted)).trace k)
   (i+2+(i+2)) ((↑(i+2+(i+2) : Nat) : Int)*c*c) := by
 let f := rootDiff l r m
 let g := otherDiff l r m
 obtain ⟨w,a,u⟩ := e.rootPair l r m
 have v : First (fun n => P.via f n+Q.via g n) (i+2+(i+2)) ((((i:Int)+1)*c)*c) :=
   interior (e.weighted p q) a u
 constructor
 · intro n z
   have A := w.1 n (by omega)
   have B := u.1 n z
   have C := v.1 n z
   dsimp only [f,g,rootDiff,otherDiff] at A B C ⊢
   rw [rootParts p q l r m]
   dsimp only [rootDiff,otherDiff]
   rw [A,B,C]
   rfl
 · have A := w.1 (i+2+(i+2)) (by omega)
   have B := u.2
   have C := v.2
   dsimp only [f,g,rootDiff,otherDiff] at A B C ⊢
   rw [rootParts p q l r m]
   dsimp only [rootDiff,otherDiff]
   rw [A,B,C]
   have t : (↑(i+2+(i+2) : Nat) : Int)=((i:Int)+1)+((i:Int)+1)+1+1 := by omega
   rw [t]
   simp only [Int.add_mul,Int.one_mul]
   omega

#print axioms Lead.vertexGap
end Distance.Piece
