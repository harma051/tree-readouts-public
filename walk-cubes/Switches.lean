import Collect
namespace HC
open T

def env (a x : Bool) (z w : T) : Env := ⟨!a,(!a) ^^ x,z,w⟩
def outer (r : Nat) (u : T) (v : Env) := n (A r v.m v.q) (n u (stem r (n v.z v.w)))
def fixed (r : Nat) (u : T) (x a : Bool) (z w : T) :=
 let v := env a x z w
 let b := a ^^ x
 [⟨L r a,C r b,outer r u v⟩,mid r u a b v] ++
   spots (L r a) (n (C r b) (outer r u v))
def mobile (r : Nat) (u : T) (x a : Bool) (z w : T) :=
 spots (R r (a ^^ x)) (n e (up r u a (env a x z w)))

variable {r : Nat} {u z w z' w' : T} {x y : Word}
local notation "bit" => cut (r+1) u

theorem fixedGood (hr : 2≤r) (g : Tag r u)
 (h : Same (r+4) (stem r (n z w)) (stem r (n z' w'))) (a : Bool) :
 Good (r+4) (score r x y) (fixed r u (x bit) a z w) (fixed r u (y bit) a z' w')
 (fee (x bit) (y bit)) := by
 let v := env a (x bit) z w
 let v' := env a (y bit) z' w'
 have o : Same (r+4) (outer r u v) (outer r u v') :=
   (aSame _ _ _ _).add ((sid _ _).add h)
 have t := cSame r (a ^^ x bit) (a ^^ y bit)
 have p : Good (r+4) (score r x y)
   [mid r u a (a ^^ x bit) v] [mid r u a (a ^^ y bit) v'] (fee (x bit) (y bit)) := by
   have q := compareMid (a:=a) (c:=a) (b:=a ^^ x bit) (d:=a ^^ y bit)
     (v:=v) (w:=v') hr (nearId (r+1) u)
   have fe : fee (a ^^ x bit) (a ^^ y bit) = fee (x bit) (y bit) := by
     cases a <;> cases x bit <;> cases y bit <;> rfl
   rw [fe,show fee a a=0 by simp [fee]] at q
   refine ⟨?_,one q,?_,?_⟩
   · have ph : profile (mid r u a (a ^^ x bit) v) = profile (mid r u a (a ^^ y bit) v') :=
       probes_eq (wire _ (limbs _ _)) (same _) (glue (same _) o.sim)
     simp [ph]
   · intro j hj
     exact one (wave ((rNear r _ _).down hj) (nearE _)
       (((sid _ (L r a)).add o).close.down hj))
   · simpa [total] using price hr g a v v' x y
 have arm := steady (x:=x) (y:=y) hr (sid _ (L r a)) t o
 have left := bulk (x:=x) (y:=y) hr (L r a) (t.add o)
 simpa only [Nat.zero_add,Nat.add_zero] using (arm.append p).append left

theorem mobileGood (hr : 2≤r)
 (h : Same (r+4) (stem r (n z w)) (stem r (n z' w')))
 (i j a b : Bool) (e1 : (a ^^ i) = (b ^^ j)) :
 Good (r+4) (score r x y) (mobile r u i a z w) (mobile r u j b z' w') 0 := by
 unfold mobile; rw [e1]
 have o : Same (r+3) (outer r u (env a i z w)) (outer r u (env b j z' w')) :=
   (aShort hr _ _ _ _).add ((sid _ _).add (h.less (by omega)))
 have l : Same (r+2) (L r a) (L r b) :=
   ⟨wire _ (limbs _ _),(lNear hr a b).down (by omega)⟩
 exact bulk hr _ ((sid _ _).next (l.next (o.less (by omega))))

def layout (r : Nat) (u : T) (i : Bool) (z w : T) :=
 (fixed r u i false z w ++ fixed r u i true z w) ++
 (mobile r u i false z w ++ mobile r u i true z w)

theorem rearrange (a b c d : List Spot) : ((a++c)++(b++d)).Perm ((a++b)++(c++d)) := by
 simpa only [List.append_assoc] using
   (List.Perm.refl a).append ((List.perm_append_comm (l₁:=c) (l₂:=b)).append (.refl d))

theorem lay (r u i z w) :
 (layout r u i z w).Perm (spots (J r i) (n u (stem r (n z w))) |>.tail) := by
 have part (a : Bool) :
    (fixed r u i a z w ++ mobile r u i a z w).Perm
    (spots (A r a (a ^^ i)) (outer r u (env a i z w))) := by
   simp only [fixed,mobile,A,C,spots,up,outer,List.append_assoc,List.cons_append,
     List.nil_append,List.append_nil]
   apply List.Perm.cons
   exact List.perm_middle.symm
 have g := (rearrange (fixed r u i false z w) (mobile r u i false z w)
     (fixed r u i true z w) (mobile r u i true z w)).trans ((part false).append (part true))
 cases i <;> exact g


theorem jointGood (hr : 2≤r) (g : Tag r u)
 (h : Same (r+4) (stem r (n z w)) (stem r (n z' w'))) :
 Good (r+4) (score r x y) (spots (P r u (x bit)) (stem r (n z w)))
   (spots (P r u (y bit)) (stem r (n z' w'))) (4 * (if x bit=y bit then 0 else 1)) := by
 have left := (fixedGood (x:=x) (y:=y) hr g h false).append (fixedGood hr g h true)
 have right (i j : Bool) :
    Good (r+4) (score r x y) (mobile r u i false z w ++ mobile r u i true z w)
       (mobile r u j false z' w' ++ mobile r u j true z' w') 0 := by
   by_cases ij : i=j
   · subst j
     exact (mobileGood hr h i i false false rfl).append (mobileGood hr h i i true true rfl)
   · have q := (mobileGood (x:=x) (y:=y) (u:=u) hr h i j false true
        (by cases i <;> cases j <;> first | rfl | contradiction)).append
        (mobileGood (u:=u) hr h i j true false (by cases i <;> cases j <;> first | rfl | contradiction))
     exact q.move (.refl _) List.perm_append_comm
 have base := (left.append (right (x bit) (y bit))).move (lay _ _ _ _ _) (lay _ _ _ _ _)
 have jj := jSame r (x bit) (y bit)
 have jjroot := steady (x:=x) (y:=y) hr (aSame r false (x bit) (y bit))
   (aSame r true (!(x bit)) (!(y bit))) ((sid _ u).add h)
 have pp := steady (x:=x) (y:=y) hr (sid _ u) jj h
 have tag := bulk (x:=x) (y:=y) hr u (jj.add h)
 rw [show 4 * (if x bit=y bit then 0 else 1) = 0+(0+(0+(fee (x bit) (y bit) + fee (x bit) (y bit) + 0))) by
       unfold fee; split <;> rfl]
 exact pp.append (tag.append (jjroot.append base))
end HC
