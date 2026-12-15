import Transfer
namespace Distance.Piece
open Classical

variable {P Q : Piece}

theorem extra (P : Piece) (k : Nat) (f : P.plant.V → Int) :
 total P.plant.nodes (fun i => if k+P.plant.ht i+1=1 then f i else 0)=
 (if k=0 then f none else 0) := by
 have e : total P.nodes (fun i => if k+P.plant.ht (some i)+1=1 then f (some i) else 0)=0 :=
   noOutput _ _ (fun _ => if_neg (by simp [plant]))
 change (if k+0+1=1 then f none else 0)+
    ((P.nodes.map some).map (fun i => if k+P.plant.ht i+1=1 then f i else 0)).sum=_
 rw [List.map_map]; unfold total at e
 simp only [Function.comp_def,e]; simp

theorem inputL (P Q : Piece) (w : (P.linked Q).V → Int) x :
 (P.linked Q).input (.inl x) w=P.plant.input x (fun y => w (.inl y))+
    P.plant.source x (w (.inr none)) := by
 unfold input linked
 rw [cutSum]
 exact congrArg (_+·) (Q.extra (P.plant.ht x) fun i => w (.inr i))

theorem inputR (P Q : Piece) (w : (P.linked Q).V → Int) x :
 (P.linked Q).input (.inr x) w=Q.plant.source x (w (.inl none))+
    Q.plant.input x (fun y => w (.inr y)) := by
 unfold input linked
 rw [cutSum]
 exact congrArg (·+_) (P.extra (Q.plant.ht x) fun i => w (.inl i))

theorem forceBoth (p : P.Sound) (q : Q.Sound) (f : (P.linked Q).V → Int) (z t b)
 (h : ∀ i, f i=(if i=z then b else 0)+t*(P.linked Q).input i f) :
 (tree p q).Forced z t b f := by
 intro i
 have t : (tree p q).evolve f 1 i = (P.linked Q).input i f := by
   rw [Tree.evolve]
   apply congrArg (total (P.linked Q).nodes)
   funext x
   unfold Tree.adj
   change (if (P.linked Q).d i x=1 then 1 else 0)*f x=_
   split <;> simp
 rw [t,Tree.walks,h i]
 simp only [(tree p q).zero]
 by_cases e : i=z
 · subst z; simp
 · simp [e,Ne.symm e]

theorem injected {t b c a d : Int}
 (l : P.plant.Response t b a) (r : Q.plant.Response t c d) :
 ∃ f : (P.linked Q).V → Int, f (.inl none)=a ∧ f (.inr none)=d ∧
   ∀ x, f x=((if x=.inl none then b-t*d else 0)+(if x=.inr none then c-t*a else 0))+
     t*(P.linked Q).input x f := by
 obtain ⟨f,u,h⟩ := l
 obtain ⟨g,v,k⟩ := r
 rw [P.readRoot] at u
 rw [Q.readRoot] at v
 refine ⟨Sum.elim f g,u,v,?_⟩
 rintro (x|x)
 · rw [inputL]
   cases x with
   | none =>
     rw [if_pos rfl,if_neg (by intro e; cases e)]
     change f none=(b-t*d+0)+t*(P.plant.input none f+g none)
     rw [v]
     have e := h none
     change f none=b+t*P.plant.input none f at e
     rw [Int.mul_add,Int.add_zero]; omega
   | some x =>
     rw [if_neg (by intro e; cases e),if_neg (by intro e; cases e)]
     have e := h (some x)
     simpa [source,plant] using e
 · rw [inputR]
   cases x with
   | none =>
     rw [if_neg (by intro e; cases e),if_pos rfl]
     change g none=(0+(c-t*a))+t*(f none+Q.plant.input none g)
     rw [u]
     have e := k none
     change g none=c+t*Q.plant.input none g at e
     rw [Int.mul_add,Int.zero_add]; omega
   | some x =>
     rw [if_neg (by intro e; cases e),if_neg (by intro e; cases e)]
     simpa [source,plant] using k (some x)

/-- The first difference in the two central return sequences is the
    first difference of the two forest responses, delayed by two steps. -/
theorem Lead.diag {i c} (e : P.Lead Q i c) (p : P.Sound) (q : Q.Sound) :
 Tree.First (fun j => (tree p q).walks (.inl none) (.inl none) j -
    (tree p q).walks (.inr none) (.inr none) j) (i+2) c := by
 apply Tree.probe
 intro t _
 obtain ⟨d,a,b,odd,gap,l,r⟩ := e t
 let u := d-t*t*a
 let v := d-t*t*b
 have L : P.plant.Response t u d := l.raise
 have R : Q.plant.Response t v d := r.raise
 obtain ⟨f,s,_,h⟩ := injected (P:=P) (Q:=Q) (L.scale v) (R.scale (t*d))
 obtain ⟨g,_,w,z⟩ := injected (P:=P) (Q:=Q) (L.scale (t*d)) (R.scale u)
 let k := u*v-t*(t*d*d)
 have F : (tree p q).Forced (.inl none) t k f := by
   apply forceBoth
   intro x
   have zero : t*d*v-t*(v*d)=0 := by rw [Int.mul_assoc,Int.mul_comm d v,Int.sub_self]
   simpa only [zero,ite_self,Int.add_zero,Int.mul_comm v u,k] using h x
 have G : (tree p q).Forced (.inr none) t k g := by
   apply forceBoth
   intro x
   have zero : t*d*u-t*(u*d)=0 := by rw [Int.mul_assoc,Int.mul_comm d u,Int.sub_self]
   simpa only [zero,ite_self,Int.zero_add,k] using z x
 have one : Tree.sourceOne t k := by
   unfold k
   rw [Int.mul_assoc t d d,←Int.mul_assoc t t]
   exact ((odd.cut _).prod (odd.cut _)).cut _
 refine ⟨k,one,f,g,F,G,?_⟩
 rw [s,w,←Int.sub_mul,Int.mul_comm (v-u),show v-u=t*t*(a-b) by
   unfold u v; rw [Int.mul_sub]; omega]
 exact gap.shift.scale odd

#print axioms Lead.diag
end Distance.Piece
