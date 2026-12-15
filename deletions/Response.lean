import Probe
namespace Distance

theorem factor {V : Type} (l : List V) (a : Int) (f g : V → Int)
 (e : ∀ v, f v=a*g v) : total l f=a*total l g := by
 induction l with
 | nil => simp [total]
 | cons v l ih =>
   unfold total at *
   simp only [List.map_cons,List.sum_cons,e,ih,Int.mul_add]

theorem noOutput {V : Type} (l : List V) (f : V → Int)
 (e : ∀ v, f v=0) : total l f=0 := by
 induction l with
 | nil => rfl
 | cons v l ih =>
   unfold total at *
   simp only [List.map_cons,List.sum_cons,e,ih,Int.add_zero]

namespace Piece
variable (P Q : Piece)

def source (x : P.V) (b : Int) : Int := if P.ht x=0 then b else 0
def input (x : P.V) (w : P.V→Int) :=
 total P.nodes (fun i => if P.d x i=1 then w i else 0)
def roots (w : P.V→Int) :=
 total P.nodes (fun i => if P.ht i=0 then w i else 0)

/-- Feed b to each component root. Read out the sum a at the roots. -/
def Response (t b a : Int) :=
 ∃ w : P.V→Int, P.roots w=a ∧ ∀ x, w x=P.source x b+t*P.input x w

theorem times (x : P.V) (w : P.V→Int) (k : Int) :
 P.input x (fun v => k*w v)=k*P.input x w := by
 apply factor; intro v; split <;> simp

theorem scaleRoots (w : P.V→Int) (k : Int) :
 P.roots (fun v => k*w v)=k*P.roots w := by
 apply factor; intro v; split <;> simp

theorem cutSum (f : Sum P.V Q.V → Int) (k) :
 total (P.mix Q k).nodes f =
 total P.nodes (fun i => f (.inl i))+total Q.nodes (fun i => f (.inr i)) := by
 have app (l r : List Int) : (l++r).sum=l.sum+r.sum := by
   induction l with
   | nil => simp
   | cons a l ih => simp [ih,Int.add_assoc]
 simp only [total,mix,List.map_append,List.map_map,app]; rfl

theorem leftInput (f : Sum P.V Q.V → Int) x :
 (P.mix Q 2).input (.inl x) f=P.input x (fun i => f (.inl i)) := by
 unfold input
 rw [P.cutSum]
 have z : total Q.nodes (fun i => if (P.mix Q 2).d (.inl x) (.inr i)=1 then f (.inr i) else 0)=0 :=
   noOutput _ _ (fun i => if_neg (by simp [mix]))
 rw [z,Int.add_zero]; rfl

theorem rightInput (f : Sum P.V Q.V → Int) x :
 (P.mix Q 2).input (.inr x) f=Q.input x (fun i => f (.inr i)) := by
 unfold input
 rw [P.cutSum]
 have z : total P.nodes (fun i => if (P.mix Q 2).d (.inr x) (.inl i)=1 then f (.inl i) else 0)=0 :=
   noOutput _ _ (fun i => if_neg (by simp [mix]))
 rw [z,Int.zero_add]; rfl

def plusRoot (a : Int) (w : P.V→Int) : Option P.V→Int
 | none => a
 | some v => w v

theorem readRoot (f : Option P.V → Int) : P.plant.roots f=f none := by
 have e : P.plant.roots f=f none + total P.nodes
   (fun i => if P.plant.ht (some i)=0 then f (some i) else 0) := by
   simp only [roots,total,plant,List.map_cons,List.sum_cons,List.map_map]; rfl
 rw [e,noOutput _ _ (by intro i; simp [plant]),Int.add_zero]

theorem atRoot (f : Option P.V → Int) :
 P.plant.input none f=P.roots (fun i => f (some i)) := by
 simp [input,total,plant,roots,Function.comp_def]

theorem offRoot (f : Option P.V → Int) x :
 P.plant.input (some x) f=P.source x (f none)+P.input x (fun i => f (some i)) := by
 simp [input,total,plant,source,Function.comp_def]

variable {P Q} {a b c t : Int}

theorem seed (t : Int) : leaf.Response t 1 1 :=
 ⟨fun _ => 1,rfl,fun _ => by change 1=1+t*0; omega⟩

theorem Response.scale (p : P.Response t b a) (k : Int) : P.Response t (k*b) (k*a) := by
 obtain ⟨w,r,h⟩ := p
 refine ⟨fun v => k*w v,(P.scaleRoots w k).trans (congrArg (k*·) r),?_⟩
 intro v
 simp only [P.times,h v]
 simp only [source,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
 split <;> simp [Int.mul_comm]

theorem Response.sum (p : P.Response t b a) (q : Q.Response t b c) :
 (P.mix Q 2).Response t b (a+c) := by
 obtain ⟨w,r,h⟩ := p
 obtain ⟨v,s,t⟩ := q
 refine ⟨Sum.elim w v,?_,?_⟩
 · unfold roots; rw [P.cutSum]; exact (congrArg (· + Q.roots v) r).trans (congrArg (a+·) s)
 · rintro (i|i)
   · rw [leftInput]; exact h i
   · rw [rightInput]; exact t i

theorem Response.raise (p : P.Response t b a) : P.plant.Response t (b-t*t*a) b := by
 obtain ⟨w,r,h⟩ := p
 refine ⟨P.plusRoot b (fun v => t*w v),P.readRoot _,?_⟩
 rintro (_|x)
 · rw [atRoot]
   change b=b-t*t*a+t*P.roots (fun v => t*w v)
   rw [scaleRoots,r,Int.mul_assoc]; omega
 · rw [offRoot]
   change t*w x=0+t*(P.source x b+P.input x (fun v => t*w v))
   rw [times,h,Int.zero_add]

end Piece
end Distance
