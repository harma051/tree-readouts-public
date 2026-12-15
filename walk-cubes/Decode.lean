import Parts
namespace HC
open T

structure Env where
 m : Bool
 q : Bool
 z : T
 w : T

def up (r : Nat) (u : T) (a : Bool) (v : Env) :=
 n (L r a) (n (A r v.m v.q) (n u (stem r (n v.z v.w))))
def mid (r : Nat) (u : T) (a b : Bool) (v : Env) : Spot := ⟨R r b,e,up r u a v⟩

theorem compareMid {r u u' a b c d v w j} (hr : 2≤r) (h : Near (r+1) u u' j) :
 Plan true (r+4) (some (mid r u a b v)) (some (mid r u' c d w))
   (fee b d + 0 + (fee a c + (0 + (j + 0)))) :=
 wave (rNear r b d) (nearE _) (link (lNear hr a c)
   (link ((aShort hr v.m v.q w.m w.q).close.small (by omega))
     (link h (stemNear r _ _ _ _))))

theorem midParity {r u u'} (hr : 2≤r) (h : Tag r u) (g : Tag r u') (a b c d v w) :
 pop (r+4) (some (mid r u a b v)) % 2 = pop (r+4) (some (mid r u' c d w)) % 2 := by
 obtain ⟨j,z,p⟩ := tagEven h g
 have q := (parity (compareMid (a:=a) (b:=b) (c:=c) (d:=d) (v:=v) (w:=w) hr z)).1
 unfold fee at q; split at q <;> split at q <;> omega

theorem cancel {k a b c d} (h : cut (k+1) (n a b) = cut (k+1) (n c d))
 (ne : cut k a ≠ cut k d) : cut k a = cut k c ∧ cut k b = cut k d := by
 rw [cut,cut] at h
 exact (ji h).resolve_right (fun q => ne q.1)

theorem diff {k p} (le : 2≤k) (hp : 1≤p) (a b x c d) :
 cut k (pipe p x) ≠ cut k (n (n a b) (n c d)) := by
 intro h
 have hh := shrink h le
 cases p with
 | zero => omega
 | succ p =>
   rw [pipe,cut,cut] at hh
   rcases ji hh with ⟨_,z⟩|⟨_,z⟩ <;> simp [cut] at z

theorem decode {r u u' a b c d v w} (hr : 2≤r)
 (h : eqB (r+4) (mid r u a b v) (mid r u' c d w)) :
 cut (r+1) u = cut (r+1) u' ∧ a=c ∧ b=d := by
 have p := triple ((List.Perm.swap _ _ _).trans (List.Perm.trans h (List.Perm.swap _ _ _))) rfl
 have ne : cut (r+4) (R r b) ≠ cut (r+4) (up r u' c w) := by
   match r with
   | 0 | 1 => omega
   | k+2 => exact diff (by omega) (by omega) _ _ _ _ _
 obtain ⟨br,other⟩ := (ji p).resolve_right (fun z => ne z.1)
 obtain ⟨al,j⟩ := cancel other (diff (by omega) (by omega) _ _ _ _ _)
 have qa : a=c := limbInj (pipeInj (r-1) (by
   rw [show r-1+4=r+3 by omega]; exact al))
 have qb : b=d := limbInj (pipeInj r br)
 have s := ((aShort hr v.m v.q w.m w.q).close.small (show r+2≤r+3 by omega)).eq
 simp only [cut,s] at j
 have y := ji j
 have h2 : cut (r+2) (n u (stem r (n v.z v.w))) =
     cut (r+2) (n u' (stem r (n w.z w.w))) := by simp only [cut]; omega
 simp only [cut,(stemNear r v.z v.w w.z w.w).eq] at h2
 have := ji h2
 exact ⟨by omega,qa,qb⟩
end HC
