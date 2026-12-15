import Padding
namespace Deletion
open Tree Threshold

/- Two middle vertices instead of one. Reflection exchanges the middle
   vertices, so only the unrooted polynomial, not the root minor, is fixed. -/
def blind (f : Obs) := ∀ x y : Card, x.size=y.size → x.d=y.d → f x=f y
def middle (A B : Func) := join A (join B (atom blank))

theorem reflectAtom (x y : Card) (f) (p : blind f) :
 both (both f x) y blank = both (both f y) x blank := by
 have t : f (keep x (keep y blank)) = f (keep y (keep x blank)) := by
   apply p
   · simp [keep,blank,Nat.add_comm]
   · funext z
     simp only [keep,blank,Int.mul_one,Int.mul_zero,Int.sub_zero,
       Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
     omega
 have u (x y : Card) : f (keep x (erase y blank)) = f (erase y (keep x blank)) := by
   apply p
   · simp [keep,erase,blank]; omega
   · funext z
     simp only [keep,erase,blank,Int.mul_one,Int.mul_zero,Int.sub_zero,
       Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
     simp
 have v : f (erase x (erase y blank)) = f (erase y (erase x blank)) := by
   apply p
   · simp [erase,blank]; omega
   · funext z; simp [erase,blank,Int.mul_comm]
 unfold both
 rw [t,v,u x y,u y x]
 omega

theorem reflect {X Y} (x : Finite X) (y : Finite Y) (f) (p : blind f) :
 middle X Y f = middle Y X f := by
 change X (fun a => Y (fun b => both (both f a) b blank)) = _
 rw [x.exchange y]
 exact congrArg Y (funext fun b => congrArg X (funext fun a => reflectAtom a b f p))

def moved (q : Nat) (s : Bool) :=
 let a := q/2
 let b := q-a
 node (node (family a false) (family b s))
   (node (node (family a true) (family b (!s))) nil)

def residual (a b : Nat) :=
 diff (middle (join (delta a) (delta b)) (join (white a) (white b)))
    (middle (join (delta a) (white b)) (join (white a) (delta b)))

theorem convert (q : Nat) (f) (p : blind f) :
 diff (deck (moved q false)) (deck (moved q true)) f = residual (q/2) (q-q/2) f := by
 suffices aux : ∀ X Y U W : Func, Finite X → Finite Y → Finite U → Finite W →
     diff (middle (join X U) (join Y W)) (middle (join X W) (join Y U)) f =
     diff (middle (join (diff X Y) (diff U W)) (join Y W))
      (middle (join (diff X Y) W) (join Y (diff U W))) f from
   aux _ _ _ _ (finite _) (finite _) (finite _) (finite _)
 intro X Y U W x y u w
 unfold middle
 have dl (a b c : Func) : join (diff a b) c = diff (join a c) (join b c) := rfl
 rw [distribute (.minus x y),distribute y,dl (join Y U) (join Y W),
     distribute ((Finite.minus x y).joined w)]
 simp only [dl]
 have r := reflect (y.joined w) (y.joined u) f p
 unfold middle at r
 unfold diff; omega

def midC (x y : V) :=
 Threshold.sub (B (B x y) (up (B v v))) (B (B x v) (up (B v y)))
def valid (x : V) := x=h ∨ ray k x ∨ ray l x
set_option maxHeartbeats 5000000
theorem works (x y) (i : valid x) (j : valid y) : (midC x y).1 ≠ 0 := by
 rcases i with rfl|i|i
 · rcases j with rfl|j|j
   · decide
   all_goals rcases j with rfl|rfl|rfl|rfl <;> decide
 all_goals
   rcases i with rfl|rfl|rfl|rfl <;> rcases j with rfl|j|j
   all_goals first | decide | rcases j with rfl|rfl|rfl|rfl <;> decide

theorem classified (a : Nat) : valid (lead a) := by
 by_cases ha : a<2
 · left; rw [lead,dif_pos ha]
 right
 have e := classify a (by omega)
 unfold dir at e; split at e
 · exact .inl e
 · exact .inr e


theorem residualGap (a b : Nat) (ha : 1≤a) (hb : 1≤b) :
 Starts (residual a b) (a+b) ∧ (reduce (coeff (residual a b) (a+b))).1 ≠ 0 := by
 obtain ⟨pa,ca⟩ := inductiveBound ha
 obtain ⟨pb,cb⟩ := inductiveBound hb
 have da : Finite (delta a) := .minus (finite _) (finite _)
 have db : Finite (delta b) := .minus (finite _) (finite _)
 have wa : Finite (white a) := finite _
 have wb : Finite (white b) := finite _
 have r := base (white a)
 have s := base (white b)
 have z := base (atom blank)
 have d := (pa.prod pb).prod ((r.prod s).prod z)
 have e := (pa.prod s).prod ((r.prod pb).prod z)
 have c := coeffJoin (da.joined db) ((wa.joined wb).joined (.single blank))
   (pa.prod pb) ((r.prod s).prod z)
 have g := coeffJoin (da.joined wb) ((wa.joined db).joined (.single blank))
   (pa.prod s) ((r.prod pb).prod z)
 rw [coeffJoin da db pa pb,coeffJoin (wa.joined wb) (.single _) (r.prod s) z,coeffJoin wa wb r s] at c
 rw [coeffJoin da wb pa s,coeffJoin (wa.joined db) (.single _) (r.prod pb) z,coeffJoin wa db r pb] at g
 simp only [Nat.zero_add,Nat.add_zero] at d e c g
 refine ⟨d.minus e,?_⟩
 unfold residual middle
 rw [coeffDiff,c,g]
 simp only [reduceMinus,reduceBil,ca,cb,white,fixed]
 exact works _ _ (classified a) (classified b)

theorem extra (q : Nat) (h : 2≤q) :
 (∀ s<q, multiplicity (moved q false) s = multiplicity (moved q true) s) ∧
 multiplicity (moved q false) q ≠ multiplicity (moved q true) q := by
 have e := residualGap (q/2) (q-q/2) (by omega) (by omega)
 rw [show q/2+(q-q/2)=q by omega] at e
 let D := residual (q/2) (q-q/2)
 have z : D (fun _ => 0) = 0 := by
   rw [show D = residual (q/2) (q-q/2) by rfl,←convert q _ (by intro x y _ _; rfl)]
   exact (Finite.minus (finite _) (finite _)).zero
 constructor
 · intro s hs
   apply (sameDeck _ _ _).mpr; funext f
   let w : Obs := fun r => if r.size=s then f r.d else 0
   have b : blind w := by intro x y l t; simp [w,l,t]
   have p := e.1 w (fun _ => 0) (fun x hx => if_neg (by omega))
   rw [←convert q w b] at p
   exact Int.sub_eq_zero.mp (p.trans z)
 · intro eq
   have p := e.1 (low q (fun x => x.d 2 * x.d 2))
     (fun x => if x.size=q then x.d 2*x.d 2 else 0)
     (by intro x hx; simp only [low]; split <;> split <;> first | rfl | omega)
   rw [←convert q (fun x => if x.size=q then x.d 2*x.d 2 else 0) (by intro x y h1 h2; simp only [h1,h2])] at p
   have u := congrFun ((sameDeck _ _ _).mp eq) (fun f => f 2*f 2)
   have t : (coeff D q).1 = 0 := p.trans (Int.sub_eq_zero.mpr u)
   have g : red (coeff D q).1 ≠ 0 := e.2
   rw [t] at g; exact g rfl

theorem movedOrder (q) (h : 2≤q) (s) : vertices (moved q s) = vertices (family q s)+1 := by
 rw [build h]
 simp only [moved,vertices]
 omega

theorem everyOrder (q N : Nat) (h : 2≤q) (cap : vertices (family q false)≤N) :
 ∃ x y, vertices x=N ∧ vertices y=N ∧
 (∀ s<q, multiplicity x s = multiplicity y s) ∧ multiplicity x q ≠ multiplicity y q := by
 have eq := equalOrder q (by omega)
 rcases Nat.eq_or_lt_of_le cap with m|m
 · exact ⟨_,_,m,eq.symm.trans m,deletionThreshold _ h⟩
 by_cases a : vertices (family q false)+1=N
 · refine ⟨_,_,?_,?_,extra _ h⟩ <;> rw [movedOrder _ h] <;> omega
 exact allLarger _ _ h (by omega)

#print axioms everyOrder
end Deletion
