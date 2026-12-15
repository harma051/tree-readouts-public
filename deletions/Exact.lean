import Singles
namespace Deletion
open Threshold

def data (q : Nat) (s : Bool) := deck (family q s)
def delta (q : Nat) := diff (data q false) (data q true)
def white (q : Nat) := data q true

theorem changePair {q} (p : 2≤q) :
 let a := q/2
 let b := q-a
 delta q =
 diff (join (join (delta a) (delta b)) (join (white a) (white b)))
      (join (join (delta a) (white b)) (join (white a) (delta b))) := by
 dsimp only [delta,data,white]
 rw [build p false,build p true]
 exact switch (finite _) (finite _) (finite _) (finite _)

theorem fixed (n s) : reduce (coeff (data n s) 0) = v := by
 induction n using Nat.strongRecOn generalizing s with
 | ind n ih =>
   by_cases h : n<2
   · unfold data
     rw [family,dif_pos h]
     cases s
     · exact baseData
     · change reduce (mom (layer (deck Y) 0)) = v
       have t := baseData
       unfold coeff at t
       rw [show layer (deck X) 0 = atom (full X) from funext (emptySet X),roots] at t
       rw [show layer (deck Y) 0 = atom (full Y) from funext (emptySet Y)]
       exact t
   have step {A B} (a : Finite A) (b : Finite B)
     (i : reduce (coeff A 0)=v) (j : reduce (coeff B 0)=v) :
     reduce (coeff (join A B) 0)=v := by
     rw [coeffJoin a b (base _) (base _),reduceBil,i,j]; exact initial.1
   unfold data; rw [build (by omega : 2≤n) s]
   exact step (finite _) (finite _)
     (step (finite _) (finite _) (ih _ (by omega) _) (ih _ (by omega) _))
     (step (finite _) (finite _) (ih _ (by omega) _) (ih _ (by omega) _))

theorem inductiveBound {q} (hq : 1≤q) :
 Starts (delta q) q ∧ reduce (coeff (delta q) q) = lead q := by
 induction q using Nat.strongRecOn with
 | ind q ih =>
   by_cases h : q<2
   · obtain rfl : q=1 := by omega
     unfold delta data
     rw [family,family,lead,dif_pos (by decide),dif_pos (by decide),dif_pos (by decide)]
     exact ⟨first,seed⟩
   let a := q/2
   let b := q-q/2
   obtain ⟨pa,ha⟩ := ih a (by unfold a; omega) (by unfold a; omega)
   obtain ⟨pb,hb⟩ := ih b (by unfold b; omega) (by unfold b; omega)
   have da : Finite (delta a) := .minus (finite _) (finite _)
   have db : Finite (delta b) := .minus (finite _) (finite _)
   have wa : Finite (white a) := finite _
   have wb : Finite (white b) := finite _
   have r := base (white a)
   have s := base (white b)
   have e : a+b=q := by unfold a b; omega
   have c := (pa.prod pb).prod (r.prod s)
   have d := (pa.prod s).prod (r.prod pb)
   have z := changePair (by omega : 2≤q)
   constructor
   · rw [z]
     rw [Nat.zero_add] at d
     have both := c.minus d
     rw [Nat.add_zero,e] at both
     exact both
   · rw [z,coeffDiff,lead,dif_neg h]
     have j := coeffJoin (da.joined db) (wa.joined wb) (pa.prod pb) (r.prod s)
     have k := coeffJoin (da.joined wb) (wa.joined db) (pa.prod s) (r.prod pb)
     rw [coeffJoin da db pa pb,coeffJoin wa wb r s] at j
     rw [coeffJoin da wb pa s,coeffJoin wa db r pb] at k
     simp only [Nat.zero_add,Nat.add_zero,e] at j k
     rw [j,k,bilComm (bil (coeff (delta a) a) (coeff (delta b) b)),bilComm (coeff (delta a) a) (coeff (white b) 0)]
     simp only [reduceMinus,reduceBil,ha,hb,white,fixed]
     rfl

/-- A multiset is specified by its sums against arbitrary integer test functions.
The value f = indicator of a polynomial gives its exact multiplicity. -/
def spectrum (t : Tree) (k : Nat) (f : Poly → Int) :=
 allSets t fun s => if (card t s).size=k then f (card t s).d else 0

theorem exactThreshold (q : Nat) (hq : 2≤q) :
 let x := family q false
 let y := family q true
 (∀ k<q, spectrum x k = spectrum y k) ∧ spectrum x q ≠ spectrum y q := by
 obtain ⟨p,h⟩ := inductiveBound (q:=q) (by omega)
 have g : Finite (delta q) := .minus (finite _) (finite _)
 constructor
 · intro k hk
   funext f
   have e := p (fun x => if x.size=k then f x.d else 0) (fun _ => 0)
      (fun x hx => if_neg (by omega))
   rw [g.zero] at e
   exact Int.sub_eq_zero.mp e
 · intro matchAt
   have r : (coeff (delta q) q).1 = 0 := by
     have e := p (low q (fun x => x.d 2*x.d 2))
       (fun x => if x.size=q then x.d 2*x.d 2 else 0)
       (by intro x hx; simp only [low]; split <;> split <;> first | rfl | omega)
     have z := congrFun matchAt (fun f => f 2*f 2)
     exact e.trans (Int.sub_eq_zero.mpr z)
   have t := detection q hq
   rw [←h] at t
   change red (coeff (delta q) q).1 ≠ 0 at t
   rw [r] at t; exact t rfl

#print axioms exactThreshold
#print axioms order
end Deletion
