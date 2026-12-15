import Wave
namespace HC
open T
structure Same (k : Nat) (a b : T) : Prop where
 sim : Sim a b
 close : Near k a b 0

theorem sid (k a) : Same k a a := ⟨same _,nearId _ _⟩
theorem Same.less {k a b} (u : Same k a b) {l} (h : l≤k) : Same l a b :=
 ⟨u.sim,u.close.small h⟩
theorem Same.next {k a b c d} (u : Same k a c) (v : Same k b d) :
 Same (k+1) (n a b) (n c d) := ⟨glue u.sim v.sim,link u.close v.close⟩
theorem Same.add {k a b c d} (u : Same k a c) (v : Same k b d) :
 Same k (n a b) (n c d) := (u.next v).less (by omega)

theorem travel {k a b i} (h : Near k a b i) (p : Nat) :
 Near (p+k) (pipe p a) (pipe p b) i := by
 induction p with
 | zero => simpa [pipe] using h
 | succ p ih => rw [Nat.succ_add]; exact link ih (nearE _)

def fee (a b : Bool) := if a=b then 0 else 2
theorem edge (a b) : Near 4 (limb a) (limb b) (fee a b) := by
 cases a <;> cases b
 · exact nearId _ X
 · exact link (link (link Near.tip Near.tip) (nearE _))
              (link (nearId _ leaf) (link Near.tip Near.tip))
 · exact link (link (link Near.tip Near.tip) (nearE _))
              (link (nearId _ leaf) (link Near.tip Near.tip))
 · exact nearId _ Y

theorem limbInj {a b} (h : cut 4 (limb a) = cut 4 (limb b)) : a=b := by
 cases a <;> cases b <;> first | rfl | exact False.elim ((by decide : cut 4 X ≠ cut 4 Y) h) | exact False.elim ((by decide : cut 4 Y ≠ cut 4 X) h)

theorem pipeInj {k a b} (p : Nat) (h : cut (p+k) (pipe p a) = cut (p+k) (pipe p b)) :
 cut k a = cut k b := by
 induction p with
 | zero => simpa [pipe] using h
 | succ p ih =>
   rw [Nat.succ_add,pipe,pipe,cut,cut] at h
   exact ih (by have := ji h; omega)

inductive Tag : Nat → T → Prop where
 | l : Tag 1 leaf
 | f : Tag 1 (n leaf leaf)
 | grow {r a b} : Tag r a → Tag r b → Tag (r+1) (n a b)

theorem tagEven {r a b} (x : Tag r a) (y : Tag r b) :
 ∃ m, Near (r+1) a b m ∧ m%2=0 := by
 have z {a} (u : Tag 0 a) : False := by cases u
 induction r generalizing a b with
 | zero => exact (z x).elim
 | succ r ih =>
   cases r with
   | zero =>
     cases x <;> cases y <;> try (exfalso; apply z; assumption)
     · exact ⟨_,nearId _ _,rfl⟩
     · exact ⟨_,link (Near.tip (x:=e) (y:=leaf)) (Near.tip (x:=e) (y:=leaf)),rfl⟩
     · exact ⟨_,link (Near.tip (x:=leaf) (y:=e)) (Near.tip (x:=leaf) (y:=e)),rfl⟩
     · exact ⟨_,nearId _ _,rfl⟩
   | succ r =>
     cases x with
     | grow u v =>
       cases y with
       | grow w zz =>
         obtain ⟨_,i,j⟩ := ih u w
         obtain ⟨_,s,t⟩ := ih v zz
         exact ⟨_,link i s,by omega⟩

def L (r : Nat) (a : Bool) := pipe (r-1) (limb a)
def R (r : Nat) (a : Bool) := pipe r (limb a)
def C (r : Nat) (b : Bool) := n (R r b) e
def A (r : Nat) (a b : Bool) := n (L r a) (C r b)
def J (r : Nat) (x : Bool) := n (A r false x) (A r true (!x))
def P (r : Nat) (u : T) (x : Bool) := n u (J r x)
def stem : Nat → T → T
 | 0,w => w
 | k+1,w => stem k (n e w)

theorem stemNear (r : Nat) (a b c d) : Near (r+1) (stem r (n a b)) (stem r (n c d)) 0 := by
 have aux {k x y} (p : Nat) (h : Near k x y 0) : Near (p+k) (stem p x) (stem p y) 0 := by
   induction p generalizing k x y with
   | zero => simpa [stem] using h
   | succ p ih => rw [Nat.succ_add] <;> exact ih (link (nearE _) h)
 exact aux r Near.tip

theorem lNear {r : Nat} (hr : 2≤r) (a b) : Near (r+3) (L r a) (L r b) (fee a b) := by
 unfold L; rw [show r+3=r-1+4 by omega]; exact travel (edge a b) _
theorem rNear (r a b) : Near (r+4) (R r a) (R r b) (fee a b) := travel (edge a b) _
theorem cSame (r a b) : Same (r+4) (C r a) (C r b) :=
 ⟨glue (wire _ (limbs a b)) (same e),link ((rNear r a b).down (by omega)) (nearE _)⟩
theorem aSame (r a b c) : Same (r+4) (A r a b) (A r a c) :=
 (sid _ _).add (cSame _ _ _)
theorem aShort {r} (hr : 2≤r) (a b c d) : Same (r+3) (A r a b) (A r c d) :=
 ⟨glue (wire _ (limbs a c)) (cSame r b d).sim,
  link ((lNear hr a c).down (by omega)) ((cSame r b d).close.small (by omega))⟩
theorem jSame (r x y) : Same (r+4) (J r x) (J r y) :=
 (aSame _ _ _ _).add (aSame _ _ _ _)
end HC
