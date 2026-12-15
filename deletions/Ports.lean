import Marks
import Twin
namespace Deletion
open Tree

def within : (t : Tree) → Mask t → Mask t → Prop
 | nil,_,_ => True
 | node a b,i,m => (i.1=true → m.1=true) ∧ within a i.2.1 m.2.1 ∧ within b i.2.2 m.2.2

def Val : Tree → Type
 | nil => Unit
 | node a b => Int × Val a × Val b

def root : (t : Tree) → Val t → Int
 | nil,_ => 0
 | node _ _,x => x.1

/-- Adjacency action, with an extra input from the parent of the root. -/
def tick : (t : Tree) → Val t → Int → Val t
 | nil,_,_ => ()
 | node a b,x,p =>
   (p + root a x.2.1 + root b x.2.2, tick a x.2.1 x.1, tick b x.2.2 x.1)

def dot : (t : Tree) → Val t → Val t → Int
 | nil,_,_ => 0
 | node a b,x,y => x.1*y.1 + dot a x.2.1 y.2.1 + dot b x.2.2 y.2.2

def seven : (t : Tree) → Val t → Val t
 | nil,_ => ()
 | node a b,x => (7*x.1, seven a x.2.1, seven b x.2.2)

def flat (n : Int) : (t : Tree) → Val t
 | nil => ()
 | node a b => (n,flat n a,flat n b)

def cut : (t : Tree) → Mask t → Val t → Val t
 | nil,_,_ => ()
 | node a b,m,x => (if m.1 then 0 else x.1, cut a m.2.1 x.2.1, cut b m.2.2 x.2.2)

theorem emptyMask {t : Tree} (m : Mask t) (e : removed t m=0) :
 card t m=full t ∧ ∀ i, within t i m → i=m ∧ ∀ x, cut t i x=x := by
 induction t with
 | nil => exact ⟨rfl,fun _ _ => ⟨rfl,fun _ => rfl⟩⟩
 | node a b ha hb =>
   obtain ⟨i,l,r⟩ := m
   cases i <;> simp [removed] at e
   · have p := ha l (by omega)
     have q := hb r (by omega)
     constructor
     · simp [card,p.1,q.1,full]
     rintro ⟨j,u,v⟩ ⟨w,h,k⟩
     obtain ⟨rfl, hu⟩ := p.2 u h
     obtain ⟨rfl, hv⟩ := q.2 v k
     cases j
     · exact ⟨rfl,fun x => by simp [cut,hu,hv]; rfl⟩
     · exact absurd (w rfl) Bool.false_ne_true

/-- One directed half of a certificate. A single M handles the entire
    interval of submasks, with the same coordinate correspondence f. -/
structure Port (t u : Tree) (m : Mask t) (n : Mask u) where
 M : Val t → Val u
 f : Mask t → Mask u
 top : f m=n
 atRoot : ∀ x, root u (M x)=7*root t x
 advance : ∀ x p, M (tick t x p)=tick u (M x) (7*p)
 const : ∀ i, M (flat i t)=flat (7*i) u
 below : ∀ i, within t i m → within u (f i) n ∧ card t i=card u (f i) ∧
   ∀ x, M (cut t i x)=cut u (f i) (M x)

variable {t u : Tree} {m : Mask t} {n : Mask u}
structure Inverse (p : Port t u m n) (q : Port u t n m) : Prop where
 back : ∀ i, within t i m → q.f (p.f i)=i
 square : ∀ x, q.M (p.M x)=seven t (seven t x)
 adjoint : ∀ x y, dot u (p.M x) y=dot t x (q.M y)

structure Bridge (t u : Tree) (m : Mask t) (n : Mask u) where
 p : Port t u m n
 q : Port u t n m
 left : Inverse p q
 right : Inverse q p

def identPort (t : Tree) (m : Mask t) : Port t t m m where
 M := seven t
 f := id
 top := rfl
 atRoot := by cases t <;> intros <;> rfl
 advance := by
   clear m
   induction t with
   | nil => intros; rfl
   | node a b l r =>
     have e (v : Tree) (w : Val v) : root v (seven v w)=7*root v w := by cases v <;> rfl
     intros; simp only [seven,tick,e,l,r,Int.mul_add]
 const := by clear m; induction t <;> intros <;> simp_all [seven,flat]
 below := by
   intro i hi
   refine ⟨by assumption,rfl,?_⟩
   clear hi m
   induction t with
   | nil => intro; rfl
   | node a b l r =>
     intro x
     simp only [id,cut,seven,l,r]
     split <;> rfl

theorem identPortInv (t : Tree) (m : Mask t) : Inverse (identPort t m) (identPort t m) := by
 refine ⟨fun _ _ => rfl,fun _ => rfl,?_⟩
 change ∀ x y, dot t (seven t x) y=dot t x (seven t y)
 clear m
 induction t <;> intros <;> simp_all [dot,seven,Int.mul_left_comm,Int.mul_assoc]


variable {a b c d : Tree} {x : Mask a} {y : Mask b} {z : Mask c} {w : Mask d}

def sidePort (i : Bool) (p : Port a c x z) (r : Port b d y w) :
 Port (node a b) (node c d) (i,x,y) (i,z,w) where
 M s := (7*s.1,p.M s.2.1,r.M s.2.2)
 f s := (s.1,p.f s.2.1,r.f s.2.2)
 top := by simp only [p.top,r.top]
 atRoot _ := rfl
 advance := by
   intro h j
   simp only [tick,p.advance,r.advance,p.atRoot,r.atRoot,Int.mul_add,Int.add_assoc,Int.add_comm,Int.add_left_comm]
 const := by intro; simp only [flat,p.const,r.const]
 below := by
   rintro ⟨j,l,s⟩ ⟨hj,hl,hs⟩
   obtain ⟨l1,l2,l3⟩ := p.below l hl
   obtain ⟨s1,s2,s3⟩ := r.below s hs
   refine ⟨⟨hj,l1,s1⟩,?_,?_⟩
   · simp only [card,l2,s2]
   · intro h; simp only [cut,l3,s3]; split <;> rfl

theorem sidePortInv (i : Bool) {p : Port a c x z} {r : Port b d y w}
 {q : Port c a z x} {s : Port d b w y} (h : Inverse p q) (k : Inverse r s) :
 Inverse (sidePort i p r) (sidePort i q s) := by
 constructor
 · rintro ⟨j,l,v⟩ ⟨_,hl,hv⟩
   simp only [sidePort,h.back l hl,k.back v hv]
 · intro t; simp only [sidePort,h.square,k.square,seven]
 · intro t u; simp only [sidePort,dot,h.adjoint,k.adjoint,Int.mul_assoc,Int.mul_left_comm,
     Int.add_assoc,Int.add_comm,Int.add_left_comm]

def crossPort (i : Bool) (p : Port a c x z) (r : Port b d y w) :
 Port (node a b) (node d c) (i,x,y) (i,w,z) where
 M s := (7*s.1,r.M s.2.2,p.M s.2.1)
 f s := (s.1,r.f s.2.2,p.f s.2.1)
 top := by simp only [p.top,r.top]
 atRoot _ := rfl
 advance := by
   intro h j
   simp only [tick,p.advance,r.advance,p.atRoot,r.atRoot,Int.mul_add,Int.add_assoc,Int.add_comm,Int.add_left_comm]
 const := by intro; simp only [flat,p.const,r.const]
 below := by
   rintro ⟨j,l,s⟩ ⟨hj,hl,hs⟩
   obtain ⟨l1,l2,l3⟩ := p.below l hl
   obtain ⟨s1,s2,s3⟩ := r.below s hs
   refine ⟨⟨hj,s1,l1⟩,?_,?_⟩
   · simp only [card,l2,s2]; split <;> first | apply eraseComm | apply keepComm
   · intro h; simp only [cut,l3,s3]; split <;> rfl

theorem crossPortInv (i : Bool) {p : Port a c x z} {r : Port b d y w}
 {q : Port c a z x} {s : Port d b w y} (h : Inverse p q) (k : Inverse r s) :
 Inverse (crossPort i p r) (crossPort i s q) := by
 constructor
 · rintro ⟨j,l,v⟩ ⟨_,hl,hv⟩
   simp only [crossPort,h.back l hl,k.back v hv]
 · intro t; simp only [crossPort,h.square,k.square,seven]
 · intro t u; simp only [crossPort,dot,h.adjoint,k.adjoint,Int.mul_assoc,Int.mul_left_comm,
     Int.add_assoc,Int.add_comm,Int.add_left_comm]


theorem insideSelf (t : Tree) (i : Mask t) : within t i i := by
 induction t with
 | nil => trivial
 | node _ _ l r => exact ⟨id,l _,r _⟩

theorem dotComm (t : Tree) (i j : Val t) : dot t i j=dot t j i := by
 induction t with
 | nil => rfl
 | node a b l r => rw [dot,dot,Int.mul_comm,l,r]

end Deletion
