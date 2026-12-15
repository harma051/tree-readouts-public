import Field
namespace Deletion

inductive Tree where
 | nil
 | node (a b : Tree)
 deriving Repr, DecidableEq
open Tree

def vertices : Tree → Nat
 | nil => 0
 | node a b => vertices a + vertices b + 1

/-- Each vertex carries an independent deletion bit. -/
def Mask : Tree → Type
 | nil => Unit
 | node a b => Bool × Mask a × Mask b

def card : (t : Tree) → Mask t → Card
 | nil,_ => blank
 | node a b,s =>
   let l := card a s.2.1
   let r := card b s.2.2
   if s.1 then erase l r else keep l r

def allSets : (t : Tree) → (Mask t → Int) → Int
 | nil,f => f ()
 | node a b,f => allSets a fun l => allSets b fun r => f (false,l,r) + f (true,l,r)

def deck (t : Tree) : Func := fun f => allSets t (fun s => f (card t s))

theorem nodeDeck (a b) : deck (node a b) = join (deck a) (deck b) := rfl
theorem finite (t) : Finite (deck t) := by
 induction t with
 | nil => exact .single blank
 | node a b x y => exact x.joined y

def full : Tree → Card
 | nil => blank
 | node a b => keep (full a) (full b)

theorem count0 (t) : (full t).size=0 := by
 induction t <;> simp_all [full,keep,blank]

theorem emptySet (t) (f : Obs) : layer (deck t) 0 f = f (full t) := by
 induction t generalizing f with
 | nil => rfl
 | node a b ih ig =>
   rw [nodeDeck,leading (finite b) (base _) (base _) f,ih,ig,full]

def leaf := node nil nil
def path : Nat → Tree
 | 0 => nil
 | n+1 => node (path n) nil
def X := node (path 3) (node leaf (node (node (node leaf leaf) nil) nil))
def Y := node (node (node leaf (path 4)) nil) (node leaf leaf)

theorem roots : full X = full Y := by
 simp only [X,Y,leaf,path,full,keep,blank,Card.mk.injEq]
 repeat' first | rfl | constructor | funext z
 all_goals
   simp only [Int.sub_mul,Int.mul_sub,Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.mul_assoc]
   omega

theorem first : Starts (diff (deck X) (deck Y)) 1 := by
 intro f g h
 have aux (t) : deck t f - deck t g = f (full t) - g (full t) := by
   rw [←(finite t).sub,←emptySet t (fun x => f x - g x)]
   apply congrArg (deck t)
   funext x
   simp only [low]
   split
   · rfl
   · rw [h _ (by omega),Int.sub_self]
 have p := aux X
 rw [roots] at p
 have := aux Y
 unfold diff; omega

def family (q : Nat) (side : Bool) : Tree :=
 if _h : q<2 then if side then Y else X
 else
   let a := q/2
   let b := q-a
   node (node (family a false) (family b side))
     (node (family a true) (family b (!side)))
termination_by q
decreasing_by all_goals omega

theorem order1 (q : Nat) (side : Bool) (h : q<2) :
 vertices (family q side) = 11 := by rw [family,dif_pos h]; cases side <;> rfl

theorem build {q} (h : 2≤q) (s : Bool) : family q s =
 node (node (family (q/2) false) (family (q-q/2) s))
   (node (family (q/2) true) (family (q-q/2) (!s))) := by
 rw [family,dif_neg (by omega)]

theorem order (j q : Nat) (p : 2^j ≤ q) (u : q ≤ 2*2^j) (s : Bool) :
 vertices (family q s)+1 + 24*2^j*2^j = 36*2^j*q := by
 induction j generalizing q s with
 | zero =>
   have z : q=1 ∨ q=2 := by simp at *; omega
   rcases z with rfl|rfl
   · rw [order1 _ _ (by decide)]
   · rw [build (by decide : 2≤2)]
     simp only [vertices,order1 _ _ (by decide : 2/2<2),order1 _ _ (by decide : 2-2/2<2)]
 | succ j ih =>
   rw [Nat.pow_succ] at *
   have pos := Nat.two_pow_pos j
   have a := ih (q/2) (by omega) (by omega)
   have b := ih (q-q/2) (by omega) (by omega)
   rw [build (by omega : 2≤q) s]
   simp only [vertices]
   have h := congrArg (fun n => 36*2^j*n) (show q/2+(q-q/2)=q by omega)
   dsimp at h
   rw [Nat.mul_add] at h
   have l := a true; have r := a false; have t := b s; have w := b (!s)
   rw [show 24*(2^j*2)*(2^j*2) = 2*(2*(24*2^j*2^j)) by ac_rfl,
       show 36*(2^j*2)*q=2*(36*2^j*q) by ac_rfl]
   omega

theorem baseData : reduce (coeff (deck X) 0)=Threshold.v := by
 unfold coeff
 rw [show layer (deck X) 0 = atom (full X) from funext (emptySet X)]
 decide +kernel
