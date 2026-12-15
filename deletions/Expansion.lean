import Hierarchy
namespace Deletion.Expansion
open Threshold

/-- Slot colours 0 and 1 in a template. In a monomial the same constructors
    denote the common background and the signed change respectively. -/
inductive Shape where
 | zero
 | ink
 | branch (a b : Shape)
 deriving DecidableEq, Repr
open Shape

def fill (x y : Tree) : Shape → Tree
 | zero => y
 | ink => x
 | branch a b => Tree.node (fill x y a) (fill x y b)

def degree : Shape → Nat
 | zero => 0
 | ink => 1
 | branch a b => degree a + degree b

def code : Shape → Nat
 | zero => 0
 | ink => 1
 | branch a b => let i := code a; let j := code b; (i+j)*(i+j)+i

/-- Sorting need only preserve the meaning of each term. We compare the
    resulting trees structurally, so code collisions cannot prove equality. -/
def pair (a b : Shape) := if code a ≤ code b then branch a b else branch b a

def expand : Shape → List Shape
 | zero => [zero]
 | ink => [zero,ink]
 | branch a b => (expand a).flatMap fun u => (expand b).map (pair u)

def term (x y : Tree) : Shape → Func
 | zero => deck y
 | ink => diff (deck x) (deck y)
 | branch a b => join (term x y a) (term x y b)

def total (x y : Tree) : List Shape → Func
 | [] => fun _ => 0
 | a::l => add (term x y a) (total x y l)

variable {x y : Tree}

theorem finiteTerm (x y a) : Finite (term x y a) := by
 induction a with
 | zero => exact finite _
 | ink => exact .minus (finite _) (finite _)
 | branch _ _ p r => exact p.joined r

theorem ordered (x y a b) : term x y (pair a b) = join (term x y a) (term x y b) := by
 unfold pair; split
 · rfl
 · exact commute (finiteTerm _ _ _) (finiteTerm _ _ _)

theorem totalAppend (a b) :
 total x y (a++b) = add (total x y a) (total x y b) := by
 induction a with
 | nil => funext f; simp [total,add]
 | cons u a ih => rw [List.cons_append,total,total,ih]; funext f; exact (Int.add_assoc _ _ _).symm

theorem oneRow (a l) : total x y (l.map (pair a)) = join (term x y a) (total x y l) := by
 have h := finiteTerm x y a
 induction l with
 | nil => funext f; exact h.zero.symm
 | cons u l ih =>
   rw [List.map_cons,total,ordered,ih,total]
   funext f; exact (h.sum _ _).symm

theorem product (a b) :
 total x y (a.flatMap fun u => b.map (pair u)) = join (total x y a) (total x y b) := by
 induction a with
 | nil => rfl
 | cons u a ih => rw [List.flatMap_cons,totalAppend,oneRow,ih,total]; rfl

theorem expansion (x y t) : deck (fill x y t) = total x y (expand t) := by
 induction t with
 | zero => funext f; simp [fill,expand,total,term,add]
 | ink => funext f; simp [fill,expand,total,term,add,diff]; omega
 | branch a b l r => rw [fill,nodeDeck,expand,product,l,r]

theorem rearrange {s t} (e : List.Perm s t) : total x y s=total x y t := by
 induction e with
 | nil => rfl
 | cons a _ ih => rw [total,total,ih]
 | swap => funext f; simp [total,add]; omega
 | trans _ _ l r => exact l.trans r

variable {q k : Nat}

theorem startsTerm (p : Starts (diff (deck x) (deck y)) q) (a) :
 Starts (term x y a) (degree a*q) := by
 induction a with
 | zero => rw [degree,Nat.zero_mul]; exact base _
 | ink => rw [degree,Nat.one_mul]; exact p
 | branch a b l r => rw [degree,Nat.add_mul]; exact l.prod r

def eval (v z : V) : Shape → V
 | zero => v
 | ink => z
 | branch a b => B (eval v z a) (eval v z b)

theorem termValue (p : Starts (diff (deck x) (deck y)) q) (a) :
 reduce (coeff (term x y a) (degree a*q)) =
 eval (reduce (coeff (deck y) 0)) (reduce (coeff (diff (deck x) (deck y)) q)) a := by
 induction a with
 | zero => rw [degree,Nat.zero_mul]; rfl
 | ink => rw [degree,Nat.one_mul]; rfl
 | branch a b l r =>
   rw [degree,Nat.add_mul,term,coeffJoin (finiteTerm _ _ _) (finiteTerm _ _ _)
     (startsTerm p a) (startsTerm p b),reduceBil,l,r,eval]

def onlyLow (k : Nat) (t : Shape) := (expand t).filter fun a => decide (degree a < k)
def rest (k : Nat) (t : Shape) := (expand t).filter fun a => !(decide (degree a < k))

theorem splitExpansion (x y t k) :
 deck (fill x y t) = add (total x y (onlyLow k t)) (total x y (rest k t)) := by
 rw [expansion,←totalAppend]
 exact rearrange (List.filter_append_perm (fun a => decide (degree a < k)) (expand t)).symm

theorem above (k t) : ∀ a ∈ rest k t, k≤degree a := by
 intro a ha; simpa using (List.mem_filter.mp ha).2

theorem startsTotal (p : Starts (diff (deck x) (deck y)) q) {l}
 (h : ∀ a ∈ l, k≤degree a) : Starts (total x y l) (k*q) := by
 induction l with
 | nil => intro _ _ _; rfl
 | cons a l ih =>
   intro f g u
   have b := Nat.mul_le_mul_right q (h a (by simp))
   rw [total,add,add,startsTerm p a f g (fun c hc => u c (by omega)),
       ih (fun r hr => h r (by simp [hr])) f g u]


def readScore (v z : V) (k : Nat) : List Shape → Nat
 | [] => 0
 | a::l => ((if degree a=k then (eval v z a).1 else 0)+readScore v z k l)%5

def score (v z : V) (k : Nat) (t : Shape) := readScore v z k (rest k t)

theorem readTotal (p : Starts (diff (deck x) (deck y)) q) (hq : 0<q) {l}
 (h : ∀ a ∈ l, k≤degree a) :
 red (coeff (total x y l) (k*q)).1 =
 readScore (reduce (coeff (deck y) 0)) (reduce (coeff (diff (deck x) (deck y)) q)) k l := by
 induction l with
 | nil => rfl
 | cons a l ih =>
   rw [readScore]
   change red ((coeff (term x y a) (k*q)).1+(coeff (total x y l) (k*q)).1) = _
   rw [ra,ih (fun r hr => h r (by simp [hr]))]
   by_cases e : degree a=k
   · have f := congrArg Prod.fst (termValue p a)
     rw [e] at f
     rw [if_pos e,←f]; rfl
   · have u := h a (by simp)
     have t := Nat.mul_lt_mul_of_pos_right (show k < degree a by omega) hq
     have c := startsTerm p a (low (k*q) (fun r => r.d 2*r.d 2)) (fun _ => 0)
       (fun r hr => if_neg (by omega))
     rw [(finiteTerm _ _ _).zero] at c
     change (coeff (term x y a) (k*q)).1=0 at c
     rw [if_neg e,c]; rfl

/-- A checkable certificate of exact separation. Agreement is of full
    multiplicities. Only the strict inequality uses a modular projection. -/
theorem lift {s t : Shape} (p : Starts (diff (deck x) (deck y)) q) (hq : 0<q)
 (e : (onlyLow k s).Perm (onlyLow k t))
 (nz : score (reduce (coeff (deck y) 0)) (reduce (coeff (diff (deck x) (deck y)) q)) k s ≠
       score (reduce (coeff (deck y) 0)) (reduce (coeff (diff (deck x) (deck y)) q)) k t) :
 Hierarchy.FirstAt (k*q) (fill x y s) (fill x y t) := by
 have d : diff (deck (fill x y s)) (deck (fill x y t)) =
     diff (total x y (rest k s)) (total x y (rest k t)) := by
   rw [splitExpansion x y s k,splitExpansion x y t k,rearrange e]
   funext f; simp only [diff,add]; omega
 have r : Gap (k*q) (fill x y s) (fill x y t)
     (reduce (coeff (diff (deck (fill x y s)) (deck (fill x y t))) (k*q))) := by
   refine ⟨?_,rfl⟩
   rw [d]; exact (startsTotal p (above _ _)).minus (startsTotal p (above _ _))
 apply r.separates
 rw [d,coeffDiff]
 change red ((coeff (total x y (rest k s)) (k*q)).1 -
      (coeff (total x y (rest k t)) (k*q)).1) ≠ 0
 intro bad
 apply nz
 unfold score
 rw [←readTotal p hq (above k s),←readTotal p hq (above k t)]
 unfold red at *
 omega

theorem familyLift {s t : Shape} (q : Nat) (hq : 0<q)
 (e : (onlyLow k s).Perm (onlyLow k t))
 (nz : score v (lead q) k s ≠ score v (lead q) k t) :
 Hierarchy.FirstAt (k*q) (fill (family q false) (family q true) s)
   (fill (family q false) (family q true) t) := by
 obtain ⟨p,c⟩ := inductiveBound hq
 refine lift p hq e ?_
 rw [show reduce (coeff (deck (family q true)) 0)=v from fixed q true]
 rw [←c] at nz
 exact nz

#print axioms lift
end Deletion.Expansion
