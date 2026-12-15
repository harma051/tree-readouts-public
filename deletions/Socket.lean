import TraceResult
namespace Distance
namespace Series
open Tree

theorem sameConv {f g h k : Seq} {n : Nat}
 (a : ∀ i≤n, f i=g i) (b : ∀ i≤n, h i=k i) :
 conv f h n=conv g k n := by
 induction n generalizing f g with
 | zero => rw [conv,conv,a _ (by omega),b _ (by omega)]
 | succ n ih =>
   rw [conv,conv.eq_2 g,a _ (by omega),b _ (by omega)]
   exact congrArg (_+·) (ih (fun i e => a (i+1) (by omega)) (fun i e => b i (by omega)))

end Series
namespace Piece
open Series Tree
variable {P Q : Piece} {V W : Type} {T : Tree V} {U : Tree W}

def Block.child (A : Block P.plant T) : Block P T where
 atV x := A.atV (some x)
 center := A.atV none
 inj := fun _ _ h => Option.some.inj (A.inj _ _ h)
 apart := fun _ h => by have := A.inj _ _ h; cases this
 update := by
   intro z x k
   rw [A.update,offRoot]
   exact Int.zero_add _

theorem Lead.raise {i c} (e : P.Lead Q i c) :
 P.plant.Lead Q.plant (i+2) c := by
 intro t
 obtain ⟨d,a,b,h,g,p,q⟩ := e t
 let u := d-t*t*a
 let v := d-t*t*b
 have w := q.raise.scale u
 rw [Int.mul_comm u] at w
 refine ⟨_,_,_,(h.cut _).prod (h.cut _),?_,p.raise.scale v,w⟩
 rw [←Int.sub_mul,Int.mul_comm (v-_)]
 have eq : v-(d-t*t*a)=t*t*(a-b) := by unfold v; rw [Int.mul_sub]; omega
 rw [eq]
 exact g.shift.scale h

def Block.row (A : Block P T) := T.walks A.center A.center

theorem Block.solve (A : Block P T) (z : V) (a : Int)
 (init : ∀ x, T.walks z (A.atV x) 0=a*P.pulse x 0) (x k) :
 T.walks z (A.atV x) k=a*P.pulse x k+
   later (conv (P.pulse x) (T.walks z A.center)) k := by
 induction k generalizing x with
 | zero => rw [later,Int.add_zero,init]
 | succ k ih =>
   let g := T.walks z A.center
   have v : P.input x (fun y => T.walks z (A.atV y) k)=
       a*P.input x (fun y => P.pulse y k)+P.input x (fun y => later (conv (P.pulse y) g) k) := by
     rw [←P.times]
     unfold input
     rw [←totalAdd]
     apply congrArg (total _)
     funext y
     split
     · exact ih y
     · omega
   have b : P.source x (T.walks z A.center k)=P.pulse x 0*g k := by
     rw [pulse]; unfold source g; split <;> simp
   rw [A.update,v,pulse,later,b]
   change _=_+conv (P.pulse x) g k
   cases k with
   | zero =>
     have t : P.input x (fun y => later (conv (P.pulse y) g) 0)=0 :=
       noOutput _ _ (fun y => by simp [later])
     rw [t,conv]; omega
   | succ k => rw [conv,convInput]; simp only [later]; omega

theorem Block.decompose (A : Block P.plant T) (n : Nat) :
 A.child.row n=P.plant.output n+
   later (later (conv P.plant.output (conv P.plant.output A.row))) n := by
 have z : P.plant.output=P.plant.pulse none :=
   funext fun i => P.readRoot _
 have e : T.walks (A.atV none) A.center=later (conv (P.plant.pulse none) A.row) := by
   funext k
   rw [T.reverseWalk,A.solve A.center 0 (by
     intro x
     rw [Tree.walks,if_neg (mt (T.zero _ _).mp (A.apart x)),Int.zero_mul]),Int.zero_mul,Int.zero_add]
   rfl
 have start : ∀ x, T.walks (A.atV none) (A.atV x) 0=1*P.plant.pulse x 0 := by
   rintro (_|x)
   · rw [Tree.walks,if_pos ((T.zero _ _).mpr rfl)]; rfl
   · rw [Tree.walks,if_neg (mt (T.zero _ _).mp (by intro h; have := A.inj _ _ h; cases this))]
     exact (Int.one_mul 0).symm
 change T.walks (A.atV none) (A.atV none) n=_
 rw [A.solve _ _ start,Int.one_mul,e,shift,z]

theorem Lead.localGap {i c} (e : P.Lead Q i c) (p : P.Sound) (q : Q.Sound)
 (A : Block P.plant T) (B : Block Q.plant U)
 (h : ∀ n<i+1, A.row n=B.row n) :
 First (fun k => A.child.row k-B.child.row k) (i+2) c := by
 have g := e.raise.output p.planted q.planted
 have eq (k) (u : k≤i+2) :
     A.child.row k-B.child.row k=P.plant.output k-Q.plant.output k := by
   rw [A.decompose,B.decompose]
   have a (n) (b : n<i+2) := Int.sub_eq_zero.mp (g.1 n b)
   match k with
   | 0 | 1 => simp [later]
   | n+2 =>
     simp only [later]
     have t : conv P.plant.output (conv P.plant.output A.row) n=
              conv Q.plant.output (conv Q.plant.output B.row) n :=
       sameConv (fun j w => a _ (by omega)) (fun j w =>
         sameConv (fun z r => a _ (by omega)) (fun z r => h _ (by omega)))
     rw [t]; omega
 exact ⟨fun n u => (eq n (by omega)).trans (g.1 n u),(eq _ (by omega)).trans g.2⟩

#print axioms Lead.localGap
end Piece
end Distance
