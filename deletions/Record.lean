import ShellSum
namespace Distance
namespace Catalog

def rate (bi : Bool) := if bi then 31 else 1023
def read (bi : Bool) (k c : Nat) (v : Nat × Nat) : Row :=
 let u := 32^(v.1-k)
 (u,(u*c-v.2)/rate bi)

theorem oneValue {bi : Bool} {n k i f u c : Nat} (a : n=k+i)
 (e : 32^i*c=u+rate bi*f) : read bi k c (n,u)=(32^i,f) := by
 unfold read
 dsimp only
 rw [show n-k=i by omega,e,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by cases bi <;> decide)]

theorem uniqueValue {bi : Bool} {k c : Nat} {x y : Nat × Nat}
 (p : k≤x.1) (q : k≤y.1)
 (a : x.2≤32^(x.1-k)*c) (b : y.2≤32^(y.1-k)*c)
 (u : rate bi ∣ 32^(x.1-k)*c-x.2) (v : rate bi ∣ 32^(y.1-k)*c-y.2)
 (e : read bi k c x=read bi k c y) : x=y := by
 have t := congrArg Prod.fst e
 change (32:Nat)^(x.1-k)=32^(y.1-k) at t
 have g : x.1-k=y.1-k := by
   have u := Nat.pow_lt_pow_iff_right (n:=x.1-k) (m:=y.1-k) (by decide : 1<32)
   have v := Nat.pow_lt_pow_iff_right (m:=x.1-k) (n:=y.1-k) (by decide : 1<32)
   omega
 have m := congrArg (fun z => rate bi*z.2) e
 simp only [read,Nat.mul_div_cancel' u,Nat.mul_div_cancel' v] at m
 rw [g] at a m
 exact Prod.ext (by omega) (by omega)

end Catalog
namespace Tree
open Catalog
noncomputable section
variable {V : Type} (T : Tree V)

def sourceAt (bi : Bool) (x) := T.radial x+rate bi*T.down x
def recordAt (x z) := read false (T.ecc x) (T.sourceAt false x) (T.hue z)

theorem coded {x z} (p : T.below x z) :
 ∃ f, T.recordAt x z=(32^T.d x z,f) ∧ T.down x*32^T.d x z≤f ∧
   32^T.d x z*T.sourceAt false x=T.radial z+1023*f := by
 induction e : T.d x z using Nat.strongRecOn generalizing x with
 | ind n ih =>
   by_cases h : x=z
   · subst z
     rw [(T.zero _ _).mpr rfl] at e
     subst n
     exact ⟨T.down x,oneValue (by simp [hue]) (by simp [hue,sourceAt,rate]),by simp,
       by simp [sourceAt,rate]⟩
   obtain ⟨y,a,b⟩ := T.decompose p h
   have u := (T.descendant a b).2
   obtain ⟨f,_,_,i⟩ := ih (T.d y z) (by omega) b rfl
   let w := 32^n*T.down x
   have s : 32^n*T.sourceAt false x=T.radial z+1023*(f+w) := by
     have r : T.sourceAt false y=32*T.radial x := T.radialStep a
     rw [r,←Nat.mul_assoc,←Nat.pow_succ,←Nat.add_one,u,e] at i
     change 32^n*(T.radial x+1023*T.down x)=_
     rw [Nat.mul_add,i,Nat.mul_left_comm _ 1023]
     unfold w; omega
   refine ⟨f+w,?_,by unfold w; rw [Nat.mul_comm (T.down x)]; omega,s⟩
   exact oneValue (show T.ecc z=T.ecc x+n by unfold below at p; omega) s

theorem recordRoot (x) : T.recordAt x x=(1,T.down x) := by
 obtain ⟨f,h,_,v⟩ := T.coded (T.own x)
 rw [(T.zero _ _).mpr rfl,Nat.pow_zero,Nat.one_mul] at v
 change T.radial x+1023*T.down x=_ at v
 rw [h,(T.zero _ _).mpr rfl,Nat.pow_zero,show f=T.down x by omega]

theorem recordStep {x y z} (a : T.child x y) (b : T.below y z) :
 T.recordAt x z=liftRow (T.down x) (T.recordAt y z) := by
 obtain ⟨p,q⟩ := T.descendant a b
 obtain ⟨f,u,_,r⟩ := T.coded p
 obtain ⟨g,v,_,s⟩ := T.coded b
 have t : T.sourceAt false y=32*T.radial x := T.radialStep a
 rw [t,←Nat.mul_assoc,←Nat.pow_succ,←Nat.add_one,q] at s
 change 32^T.d x z*(T.radial x+1023*T.down x)=_ at r
 rw [Nat.mul_add,s,Nat.mul_left_comm _ 1023] at r
 rw [u,v,liftRow]
 dsimp only
 rw [←q,Nat.pow_succ,Nat.mul_comm _ 32] at r ⊢
 exact Prod.ext rfl (by dsimp; omega)

theorem adjusted (bi : Bool) {x z} (p : T.below x z) :
 32^T.d x z*T.sourceAt bi x=T.radial z+rate bi*(adjust bi (T.down x) (T.recordAt x z)).2 := by
 obtain ⟨f,h,t,s⟩ := T.coded p
 rw [h]
 cases bi with
 | false => exact s
 | true =>
   change 32^T.d x z*(T.radial x+1023*T.down x)=_ at s
   change 32^T.d x z*(T.radial x+31*T.down x)=T.radial z+31*(33*f-32*32^T.d x z*T.down x)
   rw [Nat.mul_add,Nat.mul_left_comm _ 1023] at s
   rw [Nat.mul_add,Nat.mul_left_comm _ 31,Nat.mul_assoc 32]
   rw [Nat.mul_comm (T.down x)] at t
   omega

end
end Tree
end Distance
