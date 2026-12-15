import MomentRange
namespace Distance.Piece
open Tree
variable {P Q R S : Piece} {i j : Nat} {a b : Int}

/-- The same length which detects a closed rectangle becomes the
    response order of its two-root forest for the next step. -/
theorem Lead.mixed (e : P.Lead Q i a) (g : R.Lead S j b) :
 (P.rectangle Q R S 2).Lead (P.rectangle Q S R 2) (i+2+(j+2)) (a*b+a*b) := by
 intro t
 obtain ⟨d,x,y,v,w,o,h,k,p,q,u,s⟩ := commonSource e g t
 let A := d-t*t*(x+v)
 let B := d-t*t*(y+w)
 let C := d-t*t*(x+w)
 let D := d-t*t*(y+v)
 have X : B=D+t*t*(v-w) := by unfold B D; simp only [Int.mul_add,Int.mul_sub];omega
 have I : C=A+t*t*(v-w) := by unfold C A; simp only [Int.mul_add,Int.mul_sub];omega
 have J : D=A+t*t*(x-y) := by unfold D A; simp only [Int.mul_add,Int.mul_sub];omega
 have L : sourceOne t A := o.cut _
 have M : sourceOne t B := o.cut _
 have N : sourceOne t C := o.cut _
 have O : sourceOne t D := o.cut _
 have l : (P.box R).Response t A d := (p.sum u).raise
 have r : (Q.box S).Response t B d := (q.sum s).raise
 have f : (P.box S).Response t C d := (p.sum s).raise
 have z : (Q.box R).Response t D d := (q.sum u).raise
 have la := l.scale B
 have fa := f.scale D
 rw [Int.mul_comm B A] at la
 rw [Int.mul_comm D C] at fa
 have left := (la.sum (r.scale A)).scale (C*D)
 have right := (fa.sum (z.scale C)).scale (A*B)
 rw [Int.mul_comm (A*B) (C*D)] at right
 refine ⟨_,_,_,(N.prod O).prod (L.prod M),?_,left,right⟩
 have bal : D+C=B+A := by omega
 have diff := exchangeDet t d A B C D _ _ I J X
 unfold det2 at diff
 have eq : C*D*(B*d+A*d)-A*B*(D*d+C*d)=d*(A*((t*t*(x-y))*(t*t*(v-w)))+
     B*((t*t*(x-y))*(t*t*(v-w)))) := by
   rw [←Int.add_mul B A,←Int.add_mul D C,bal,
     show t*t*(x-y)*(t*t*(v-w))=C*D-A*B by omega]
   simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
   omega
 rw [eq]
 exact (((h.shift.prod k.shift).scale L).add ((h.shift.prod k.shift).scale M)).scale o

def stem (P : Piece) : Nat → Piece
 | 0 => P
 | n+1 => (stem P n).plant

def ports (n : Nat) := if n=0 then 2 else 1

variable {k D n x y N J : Nat}

theorem stemSize (P : Piece) (m : Nat) : (P.stem m).nodes.length=P.nodes.length+m := by
 induction m with
 | zero => rfl
 | succ m ih => simp [stem,plant,ih,Nat.add_assoc]

theorem stemSound (p : P.Sound) (m : Nat) : (P.stem m).Sound := by
 induction m with
 | zero => exact p
 | succ m ih => exact ih.planted

theorem stemTall (p : P.Tall k) (m : Nat) : (P.stem m).Tall (k+m) := by
 induction m with
 | zero => exact p
 | succ m ih => exact ih.planted

theorem stemCap (p : P.Capacity 2 D) (s : 2≤D) (m : Nat) :
 (P.stem m).Capacity (ports m) D := by
 induction m with
 | zero => exact p
 | succ m ih =>
   rw [stem,ports,if_neg (by omega)]
   exact ih.planted (by unfold ports; split <;> omega)

theorem stemFits (p : P.Fits Q n) (m : Nat) : (P.stem m).Fits (Q.stem m) n := by
 induction m with
 | zero => exact p
 | succ m ih => exact ih.plant

theorem Lead.stem (e : P.Lead Q i a) (m : Nat) :
 (P.stem m).Lead (Q.stem m) (i+2*m) a := by
 induction m with
 | zero => simpa [Piece.stem]
 | succ m ih => rw [show i+2*(m+1)=i+2*m+2 by omega]; exact ih.raise

theorem stemHeight (p : P.Tall k) (q : Q.Tall k) (x y : Nat) :
 ((P.stem x).mix (Q.stem y) 2).Tall (k+max x y) := by
 obtain ⟨a,v,c⟩ := stemTall p x
 obtain ⟨b,w,d⟩ := stemTall q y
 constructor
 · rintro (z|z)
   · exact Nat.le_trans (a z) (by omega)
   · exact Nat.le_trans (b z) (by omega)
 · by_cases h : x≤y
   · exact ⟨.inr w,d.trans (by omega)⟩
   · exact ⟨.inl v,c.trans (by omega)⟩

structure Stage (D n N J : Nat) (P Q : Piece) : Prop where
 l : P.Sound
 r : Q.Sound
 tall : ∃ k, P.Tall k ∧ Q.Tall k
 left : P.Capacity 2 D
 right : Q.Capacity 2 D
 sizeL : P.nodes.length=N
 sizeR : Q.nodes.length=N
 fits : P.Fits Q n
 lead : P.Lead Q J (amount n)

theorem baseStage (s : 2≤D) : Stage D 0 4 4 startL startR := by
 have p : leaf.Capacity 1 D := ⟨rfl,fun _ => by simp [leaf]⟩
 have q := p.planted (by omega)
 exact ⟨start.left,start.right,⟨_,start.high,start.deep⟩,
   ((p.mix p).planted s).mix p,q.mix q,rfl,rfl,start.agree,firstLead⟩

def cost (N x y : Nat) := 4*N+2+2*(x+y)
def lengthAt (J x y : Nat) := 2*J+4+2*(x+y)

theorem Stage.more (e : Stage D n N J P Q) (s : 2≤D) (ok : ports x+ports y≤D) :
 Stage D (n+1) (cost N x y) (lengthAt J x y)
   ((P.stem x).rectangle (Q.stem x) (P.stem y) (Q.stem y) 2)
   ((P.stem x).rectangle (Q.stem x) (Q.stem y) (P.stem y) 2) := by
 have l := stemSound e.l x
 have r := stemSound e.r x
 have t := stemSound e.l y
 have u := stemSound e.r y
 have A := stemCap e.left s x
 have B := stemCap e.right s x
 have C := stemCap e.left s y
 have F := stemCap e.right s y
 obtain ⟨k,p,q⟩ := e.tall
 refine ⟨(l.forest t).planted.forest (r.forest u).planted,
   (l.forest u).planted.forest (r.forest t).planted,
   ⟨_,(stemHeight p p x y).planted.mixed (stemHeight q q x y).planted 2,
    (stemHeight p q x y).planted.mixed (stemHeight q p x y).planted 2⟩,
   ((A.mix C).planted ok).mix ((B.mix F).planted ok),
   ((A.mix F).planted ok).mix ((B.mix C).planted ok),?_,?_,
   (stemFits e.fits x).rectangle (stemFits e.fits y) 2,?_⟩
 · simp only [rectangle,box,mix,plant,List.length_append,List.length_cons,List.length_map,
     stemSize,e.sizeL,e.sizeR,cost];omega
 · simp only [rectangle,box,mix,plant,List.length_append,List.length_cons,List.length_map,
     stemSize,e.sizeL,e.sizeR,cost];omega
 · have a : amount (n+1)=amount n*amount n+amount n*amount n := by
     have := Nat.two_pow_pos (n+1)
     unfold amount
     rw [show 2^(n+1+1)-1=(2^(n+1)-1)+(2^(n+1)-1)+1 by rw [Nat.pow_succ _ (n+1)]; omega,
       Int.pow_succ,powers]
     omega
   rw [a,show lengthAt J x y=J+2*x+2+(J+2*y+2) by unfold lengthAt; omega]
   exact (e.lead.stem x).mixed (e.lead.stem y)

def DelayedAt (D r N L : Nat) :=
 ∃ (V W : Type) (T : Tree V) (U : Tree W),
 T.nodes.length=N ∧ U.nodes.length=N ∧
 (∀ x, T.deg x≤D+1) ∧ (∀ y, U.deg y≤D+1) ∧
 T.Alike U r ∧ T.Same U r ∧ ¬T.Isomorphic U ∧
 (let c := (2:Int)^(2^r-1:Nat)
  First (fun i => T.trace i-U.trace i) L ((↑L : Int)*c*c))

theorem Stage.close (e : Stage D n N J P Q) (s : 2≤D) (ok : ports x+ports y≤D) :
 DelayedAt D (n+1) (cost N x y) (lengthAt J x y) := by
 have l := (stemSound e.l x).forest (stemSound e.l y)
 have r := (stemSound e.r x).forest (stemSound e.r y)
 have t := (stemSound e.l x).forest (stemSound e.r y)
 have u := (stemSound e.r x).forest (stemSound e.l y)
 have A := stemCap e.left s x
 have B := stemCap e.right s x
 have C := stemCap e.left s y
 have F := stemCap e.right s y
 obtain ⟨k,p,q⟩ := e.tall
 have h := fitsIff l r t u (stemHeight p p x y) (stemHeight q q x y)
   (stemHeight p q x y) (stemHeight q p x y)
 have c := (h _).mpr ((stemFits e.fits x).rectangle (stemFits e.fits y) 1)
 have w := mixedTrace (e.lead.stem x) (e.lead.stem y)
   (stemSound e.l x) (stemSound e.r x) (stemSound e.l y) (stemSound e.r y) l r t u
 rw [show J+2*x+2+(J+2*y+2)=lengthAt J x y by unfold lengthAt; omega] at w
 refine ⟨_,_,tree l r,tree t u,?_,?_,
   cappedLe ok l r (A.mix C) (B.mix F),cappedLe ok t u (A.mix F) (B.mix C),
   c,?_,fromTrace w (by unfold lengthAt;omega) (amountPos _) (amountPos _),w⟩
 · change (((P.stem x).mix (P.stem y) 2).linked ((Q.stem x).mix (Q.stem y) 2)).nodes.length=_
   simp only [linked,mix,plant,List.length_append,List.length_cons,List.length_map,
     stemSize,e.sizeL,e.sizeR,cost];omega
 · change (((P.stem x).mix (Q.stem y) 2).linked ((Q.stem x).mix (P.stem y) 2)).nodes.length=_
   simp only [linked,mix,plant,List.length_append,List.length_cons,List.length_map,
     stemSize,e.sizeL,e.sizeR,cost];omega
 · obtain ⟨m,f⟩ := c
   exact ⟨m,fun z => (f z).weaken⟩

#print axioms Lead.mixed
#print axioms Stage.more
#print axioms Stage.close
end Distance.Piece
