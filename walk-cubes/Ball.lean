import Core
namespace HC
open T
def pack (a b : Nat) := (a+b)*(a+b) + a + 1
def join (a b : Nat) := pack (min a b) (max a b)

theorem packInj {a b c d : Nat} (h : pack a b = pack c d) : a=c ∧ b=d := by
 unfold pack at h
 have less (x y z w : Nat) (l : x+y < z+w) : (x+y)*(x+y)+x < (z+w)*(z+w)+z := by
   have hh := Nat.mul_le_mul l l
   simp only [Nat.succ_mul,Nat.mul_succ] at hh
   omega
 rcases Nat.lt_trichotomy (a+b) (c+d) with u|u|u
 · have := less a b c d u; omega
 · rw [u] at h; omega
 · have := less c d a b u; omega

theorem ji {a b c d : Nat} (h : join a b = join c d) : a=c ∧ b=d ∨ a=d ∧ b=c := by
 have := packInj h
 omega

theorem flip (a b : Nat) : join a b = join b a := by simp [join,Nat.min_comm,Nat.max_comm]
@[simp] theorem jp (a b : Nat) : join a b ≠ 0 := by unfold join pack; omega
@[simp] theorem pj (a b : Nat) : 0 ≠ join a b := Ne.symm (jp _ _)

def cut : Nat → T → Nat
 | 0,_ => 0
 | _+1,e => 0
 | k+1,n a b => join (cut k a) (cut k b)

theorem shrink {k m : Nat} {a b : T} (h : cut k a=cut k b) (le : m≤k) :
 cut m a=cut m b := by
 induction m generalizing a b k with
 | zero => rfl
 | succ m ih =>
   cases k with
   | zero => omega
   | succ k =>
     cases a <;> cases b <;> simp only [cut,jp,pj] at *
     rcases ji h with ⟨u,v⟩|⟨u,v⟩
     · rw [ih u (by omega),ih v (by omega)]
     · rw [ih u (by omega),ih v (by omega),flip]

def mass : Nat → T → Nat
 | 0,_ => 0
 | _+1,e => 0
 | 1,n _ _ => 1
 | k+2,n a b => mass (k+1) a + mass (k+1) b

theorem massCut {k : Nat} {a b : T} (h : cut k a=cut k b) : mass k a = mass k b := by
 induction k generalizing a b with
 | zero => rfl
 | succ k ih =>
   cases a <;> cases b <;> simp only [cut,jp,pj] at h
   · rfl
   cases k with
   | zero => rfl
   | succ k =>
     rw [mass,mass]
     rcases ji h with ⟨u,v⟩|⟨u,v⟩
     · rw [ih u,ih v]
     · rw [ih u,ih v,Nat.add_comm]

def ball (k : Nat) (s : Spot) := [cut k s.l, cut k s.r, cut k s.u]
def eqB (k : Nat) (s z : Spot) := (ball k s).Perm (ball k z)
def border (k : Nat) (s : Spot) := mass k s.l + mass k s.r + mass k s.u

theorem pair {a b c d : Nat} (h : List.Perm [a,b] [c,d]) : join a b = join c d := by
 have m := h.subset (List.mem_cons_self (a:=a) (l:=[b]))
 simp at m
 rcases m with u|u
 · subst a
   have := h.cons_inv
   simp at this
   rw [this]
 · subst a
   have hh := h.trans (List.Perm.swap _ _ [])
   have := hh.cons_inv
   simp at this
   rw [this,flip]

theorem triple {a b c d f g : Nat} (h : List.Perm [a,b,c] [d,f,g]) (p : a=d) :
 join b c = join f g := by subst a; exact pair h.cons_inv

theorem lastTwo {a b c d f g : Nat} (h : List.Perm [a,b,c] [d,f,g]) (p : c=g) :
 join a b = join d f := by
 subst c
 have q : List.Perm ([a,b]++[g]) ([d,f]++[g]) := h
 have shift (i j : Nat) : List.Perm [i,j,g] [g,i,j] :=
   (List.Perm.cons _ (List.Perm.swap _ _ [])).trans (List.Perm.swap _ _ _)
 exact pair (((shift a b).symm.trans (q.trans (shift d f))).cons_inv)

def go : T → T → T → Option Spot
 | e,_,_ => none
 | n x y,b,c => some ⟨x,y,n b c⟩

def fan (s : Spot) := [go s.l s.r s.u,go s.r s.l s.u,go s.u s.l s.r]
def front : Option Spot → T
 | none => e
 | some s => n s.l s.r

theorem recover (k : Nat) {s : Spot} {x : Option Spot} (h : x ∈ fan s) :
 ∃ b c : T, (ball k s).Perm [cut k (front x),cut k b,cut k c] ∧
   ∀ z, x=some z → z.u=n b c := by
 rcases s with ⟨a,b,c⟩
 simp only [fan,List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl
 · refine ⟨b,c,?_,?_⟩
   · cases a <;> exact .refl _
   · cases a <;> simp [go]
 · refine ⟨a,c,?_,?_⟩
   · cases b <;> exact List.Perm.swap _ _ _
   · cases b <;> simp [go]
 · refine ⟨a,b,?_,?_⟩
   · cases c <;> exact (List.Perm.cons _ (List.Perm.swap _ _ [])).trans (List.Perm.swap _ _ _)
   · cases c <;> simp [go]

theorem fanBall (k : Nat) (s : Spot) :
 (fan s).map (fun x => cut k (front x)) = ball k s := by
 rcases s with ⟨a,b,c⟩
 cases a <;> cases b <;> cases c <;> rfl
end HC
