import Windows
namespace Distance.Catalog
variable {q i : Nat} {x : Code} {z : Row}

def level4 (p : Nat) :=
 if p=32 then 1 else if p=1024 then 2 else if p=32768 then 3 else if p=1048576 then 4 else 0

theorem level4_ok (i) (e : level4 (32^i)≠0) : level4 (32^i)=i := by
 have mono {j : Nat} (h : 32^i=32^j) : i=j := by
   rcases Nat.lt_trichotomy i j with a|a|a
   · exact False.elim (Nat.ne_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1<32)).mpr a) h)
   · exact a
   · exact False.elim (Nat.ne_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1<32)).mpr a) h.symm)
 unfold level4 at *
 split
 · next h => exact (mono h).symm
 split
 · next h => exact (mono h).symm
 split
 · next h => exact (mono h).symm
 split
 · next h => exact (mono h).symm
 split at e <;> simp_all

def inside (a b v : Nat) := decide (a+(v+30*a)%31≤b)

theorem inside_ok {a b v w : Nat} (l : a≤w) (h : w≤b) (e : w%31=v%31) :
 inside a b v=true := by unfold inside; apply decide_eq_true; omega

def window (q : Nat) (z : Row) :=
 let t := level4 z.1
 if t=0 then true else
 inside (q+stairs t+t*(z.2/32%32-1)) ((t+1)*q-stairs t) z.2

theorem fitsWindow (h : RangeRow q z) : window q z=true := by
 obtain ⟨i,u,w,a,_,b,_,e,l,r⟩ := h
 unfold window
 dsimp only
 split
 · rfl
 next g =>
   rw [a] at g ⊢
   rw [level4_ok i g]
   apply inside_ok _ (by omega : w≤(i+1)*q-stairs i) e
   exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left i (show z.2/32%32-1≤u by
     split at b <;> omega)) _) l

def rim (q : Nat) (z : Row) :=
 ((List.range (q+1)).any fun a => z.2%33 == (z.1*(32*q+2*a))%33) &&
 (if z.1=32 then inside (q+2) (3*q-2) z.2 else true)

theorem fitsRim (a : x∈trees q) (pos : 0<q) (h : z∈x.rows) :
 rim q (adjust true x.d z)=true := by
 obtain ⟨v,t,rfl⟩ := List.mem_map.mp a
 obtain ⟨f,g⟩ := growRange (genRange t)
 rw [Nat.sub_add_cancel pos] at f g
 have bound : z.1*(plant v).d≤z.2 := by
   rcases List.mem_cons.mp h with rfl|j
   · simp [plant]
   obtain ⟨r,_,rfl⟩ := List.mem_map.mp j
   simp [liftRow,plant]
 have b : (adjust true (plant v).d z).2 + 32*z.1*(plant v).d=33*z.2 := by
   simp only [adjust,if_true,Nat.mul_assoc]; omega
 obtain ⟨p,_,⟨m,k,w⟩,_⟩ := f
 apply Bool.and_eq_true_iff.mpr
 constructor
 · refine List.any_eq_true.mpr ⟨m,List.mem_range.mpr (by omega),beq_iff_eq.mpr ?_⟩
   change _=(z.1*(32*q+2*m))%33
   have e : (z.1*(plant v).d)%33=(z.1*(32*q+2*m))%33 := by
     rw [Nat.mul_mod,w,←Nat.mul_mod]
   rw [←e]
   rw [Nat.mul_assoc] at b
   omega
 · change (if z.1=32 then inside _ _ _ else true)=true
   split
   next eq =>
     obtain ⟨i,u,s,a,_,_,_,e,l,r⟩ := g _ h
     have j : level4 (32^i)=1 := by rw [←a,eq]; rfl
     have idx := level4_ok i (by omega)
     rw [show i=1 by omega,show stairs 1=1 by rfl] at l r
     rw [eq] at b
     apply inside_ok (w:=2*s-q) <;> omega
   · rfl

def accepts (q : Nat) (bi : Bool) := if bi then rim q else window q

theorem accepts_large (a : x∈trees q) (pos : 0<q) (bi) (h : z∈tags bi x) :
 accepts q bi z=true := by
 obtain ⟨v,u,rfl⟩ := List.mem_map.mp h
 cases bi with
 | true => exact fitsRim a pos u
 | false =>
   obtain ⟨w,t,rfl⟩ := List.mem_map.mp a
   have g := (growRange (genRange t)).2 v u
   rw [Nat.sub_add_cancel pos] at g
   exact fitsWindow g

end Distance.Catalog
