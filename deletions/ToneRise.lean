import ToneGap
namespace Distance.Tree
open Classical
noncomputable section

variable {full : Bool}
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W}

theorem toneSeparateAt {d} (ih : ChargeAt T U full n d false) {x y} (e : T.tone full (n+1) x=U.tone full (n+1) y)
 (ne : ¬(T.bundle full (n+1) x).Perm (U.bundle full (n+1) y)) :
 Gap d (T.bundle full (n+1) x) (U.bundle full (n+1) y) := by
 have a : T.band [x] (T.ecc x) := by simp [band]
 have b : U.band [y] (T.ecc x) := by simp [band,toneE e]
 have g := toneBoost ih a b (by simp [e]) (by simp [e]) (by rwa [T.oneWoods (full:=full),U.oneWoods (full:=full)])
 rwa [T.oneWoods (full:=full),U.oneWoods (full:=full)] at g

theorem toneSeparate (ih : Charge T U full n) {x y} (e : T.tone full (n+1) x=U.tone full (n+1) y)
 (ne : ¬(T.bundle full (n+1) x).Perm (U.bundle full (n+1) y)) :
 Gap (price (n+1)) (T.bundle full (n+1) x) (U.bundle full (n+1) y) :=
 toneSeparateAt ih e ne

theorem twoLeft (live : l≠[]) (len : l.length=r.length)
 (lo : (T.woods full n l).Perm (U.woods full n r))
 (no : ∀ x∈l, ∀ y∈r, ¬(T.bundle full n x).Perm (U.bundle full n y)) : 2≤l.length := by
 cases l with
 | nil => contradiction
 | cons x l =>
   cases l with
   | cons => simp
   | nil =>
     cases r with
     | nil => simp at len
     | cons y r =>
       have z : r=[] := by simp at len; exact len
       subst r
       rw [T.oneWoods (full:=full),U.oneWoods (full:=full)] at lo
       exact False.elim (no _ List.mem_cons_self _ List.mem_cons_self lo)

/-- From level one onward, descendant labels identify their ancestor's class.
    Isolate any nonempty class before using the fourfold overlap bound. -/
theorem toneCharge (T : Tree V) (U : Tree W) (n : Nat) : Charge T U full n := by
 induction n with
 | zero =>
   intro bi k c l r a b ext lo many no
   exact seedCost a b ext lo many no
 | succ n ih =>
   intro bi k c l r a b _ lo many no
   have hl : T.band l k := fun _ h => (a _ h).1
   have hr : U.band r k := fun _ h => (b _ h).1
   have live : ∃ x, x∈l := by cases l <;> simp_all
   obtain ⟨x,u⟩ := live
   let p : Tone (n+1) → Bool := fun z => decide (z=T.tone full (n+1) x)
   let i := l.filter (p ∘ T.tone full (n+1))
   let j := r.filter (p ∘ U.tone full (n+1))
   have left := hl.filter (p ∘ T.tone full (n+1))
   have right := hr.filter (p ∘ U.tone full (n+1))
   have eq : (T.woods full (n+1) i).Perm (U.woods full (n+1) j) := by
     rw [T.woodsFilter (full:=full) hl,U.woodsFilter (full:=full) hr]
     exact lo.filter _
   have w := (toneImmediate left right eq).length_eq
   simp only [List.length_map] at w
   have g : i≠[] := List.ne_nil_of_mem (show x∈i from List.mem_filter.mpr ⟨u,by simp [p]⟩)
   have h : ∀ z∈i, ∀ y∈j, ¬(T.bundle full (n+1) z).Perm (U.bundle full (n+1) y) :=
     fun z v y t => no _ (List.mem_filter.mp v).1 _ (List.mem_filter.mp t).1
   have common : ∀ z∈i, ∀ y∈j, T.tone full (n+1) z=U.tone full (n+1) y := by
     intro z v y t
     exact (of_decide_eq_true (List.mem_filter.mp v).2 : T.tone full (n+1) z=T.tone full (n+1) x).trans
       (of_decide_eq_true (List.mem_filter.mp t).2).symm
   have t := tonePay left right eq w (twoLeft g w eq h) common
     (fun z v y t => toneSeparate ih (common z v y t) (h z v y t)) (n+1)
   rw [T.woodsFilter (full:=full) hl] at t
   exact Nat.le_trans t List.filter_sublist.length_le

/-- Either top records disagree, or one common class disagrees internally. -/
theorem toneDescentAt {bi c d} (inner : ChargeAt T U full n d false) (outer : ChargeAt T U full n d bi)
 (a : T.field bi k c l) (b : U.field bi k c r)
 (lo : (T.woods full n l).Perm (U.woods full n r))
 (ext : T.Exterior U full l r)
 (ctx : ∀ x∈l, ∀ y∈r, (T.bundle full n x).Perm (U.bundle full n y) →
      T.tone full (n+1) x=U.tone full (n+1) y)
 (ne : ¬(T.woods full (n+1) l).Perm (U.woods full (n+1) r)) :
 Gap d (T.woods full (n+1) l) (U.woods full (n+1) r) := by
 by_cases e : (l.map (T.tone full (n+1))).Perm (r.map (U.tone full (n+1)))
 · have hl : T.band l k := fun _ h => (a _ h).1
   have hr : U.band r k := fun _ h => (b _ h).1
   obtain ⟨z,fail⟩ := choosePart (clipTone k n) ne
   let p : Tone (n+1) → Bool := fun t => decide (t=z)
   apply Gap.lift (p:=p ∘ clipTone k n)
   change ¬((T.woods full (n+1) l).filter (p ∘ clipTone k n)).Perm
     ((U.woods full (n+1) r).filter (p ∘ clipTone k n)) at fail
   rw [←T.woodsFilter (full:=full) hl,←U.woodsFilter (full:=full) hr] at fail ⊢
   refine toneBoost inner (hl.filter _) (hr.filter _) ?_ ?_ fail
   · rw [←List.filter_map,←List.filter_map]; exact e.filter _
   · intro x g y h
     exact (of_decide_eq_true (List.mem_filter.mp g).2 : T.tone full (n+1) x=z).trans
       (of_decide_eq_true (List.mem_filter.mp h).2).symm
 · exact toneTrade outer a b ext lo e ctx

theorem toneDescent {bi c} (a : T.field bi k c l) (b : U.field bi k c r)
 (lo : (T.woods full n l).Perm (U.woods full n r))
 (ext : T.Exterior U full l r)
 (ctx : ∀ x∈l, ∀ y∈r, (T.bundle full n x).Perm (U.bundle full n y) →
      T.tone full (n+1) x=U.tone full (n+1) y)
 (ne : ¬(T.woods full (n+1) l).Perm (U.woods full (n+1) r)) :
 Gap (price (n+1)) (T.woods full (n+1) l) (U.woods full (n+1) r) :=
 toneDescentAt (toneCharge T U n) (toneCharge T U n) a b lo ext ctx ne

#print axioms toneCharge
#print axioms toneDescent
end
end Distance.Tree
