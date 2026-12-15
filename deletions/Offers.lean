import Positions
namespace Deletion.Play
open Tree
variable {a b c d : Tree} {L : Links a c} {n : Nat}

/-- The offer is made before the next point is known. A response must
    preserve the entire current relation and add the new matched pair. -/
def Can {a c : Tree} : Nat → Links a c → Prop
 | 0,L => Safe L
 | n+1,L => Safe L ∧
    ∃ (f : Pos a → Pos c) (g : Pos c → Pos a),
    (∀ p, g (f p)=p) ∧ (∀ q, f (g q)=q) ∧
    ∀ p, ∃ R : Links a c, (∀ x y, L x y → R x y) ∧ R p (f p) ∧ Can n R

theorem Can.succ : Can (n+1) L ↔ Safe L ∧
    ∃ (f : Pos a → Pos c) (g : Pos c → Pos a),
    (∀ p, g (f p)=p) ∧ (∀ q, f (g q)=q) ∧
    ∀ p, ∃ R : Links a c, (∀ x y, L x y → R x y) ∧ R p (f p) ∧ Can n R := by
 rw [Can]

theorem Can.safe (h : Can n L) : Safe L := by
 cases n
 · exact h
 · exact (succ.mp h).1

theorem Can.less (h : Can (n+1) L) : Can n L := by
 induction n generalizing L with
 | zero => exact h.safe
 | succ n ih =>
   obtain ⟨s,f,g,p,q,t⟩ := succ.mp h
   refine succ.mpr ⟨s,f,g,p,q,fun u => ?_⟩
   obtain ⟨R,a,b,e⟩ := t u
   exact ⟨R,a,b,ih e⟩

theorem Can.clear (h : Can n L) : Can n (empty a c) := by
 have z : Safe (empty a c) := by
   obtain ⟨m,l,b,_⟩ := h.safe
   exact ⟨m,l,b,fun _ _ e => False.elim e⟩
 cases n
 · exact z
 · obtain ⟨_,f,g,p,q,t⟩ := succ.mp h
   refine succ.mpr ⟨z,f,g,p,q,fun u => ?_⟩
   obtain ⟨R,_,b,e⟩ := t u
   exact ⟨R,fun _ _ a => False.elim a,b,e⟩

theorem Can.reverse (h : Can n L) : Can n (fun y x => L x y) := by
 induction n generalizing L with
 | zero => exact h.safe.reverse
 | succ n ih =>
   obtain ⟨s,f,g,p,q,t⟩ := succ.mp h
   refine succ.mpr ⟨s.reverse,g,f,q,p,fun u => ?_⟩
   obtain ⟨R,a,b,e⟩ := t (g u)
   rw [q] at b
   exact ⟨_,fun x y v => a y x v,b,ih e⟩

theorem Can.same (n a) : Can n (diagonal a) := by
 induction n with
 | zero => exact Safe.same _
 | succ n ih =>
   exact succ.mpr ⟨Safe.same _,id,id,fun _ => rfl,fun _ => rfl,
     fun _ => ⟨_,fun _ _ p => p,rfl,ih⟩⟩

def along (f : Pos a → Pos c) (g : Pos b → Pos d) : Pos (node a b) → Pos (node c d)
 | none => none
 | some (.inl p) => some (.inl (f p))
 | some (.inr q) => some (.inr (g q))

theorem Can.side {R : Links b d} (h : Can n L) (k : Can n R) :
 Can n (Play.side L R) := by
 induction n generalizing L R with
 | zero => exact h.safe.side k.safe
 | succ n ih =>
   obtain ⟨_,f,f',e,w,z⟩ := Can.succ.mp h
   obtain ⟨_,g,g',i,j,t⟩ := Can.succ.mp k
   refine Can.succ.mpr ⟨h.safe.side k.safe,along f g,along f' g',?_,?_,?_⟩
   · rintro (_|(_|_)) <;> simp only [along,e,i]
   · rintro (_|(_|_)) <;> simp only [along,w,j]
   rintro (_|(p|q))
   · exact ⟨_,fun _ _ a => a,trivial,ih h.less k.less⟩
   · obtain ⟨S,m,bp,y⟩ := z p
     refine ⟨_,?_,bp,ih y k.less⟩
     rintro (_|(_|_)) (_|(_|_)) a <;> simp only [Play.side] at * <;> first | assumption | exact m _ _ a | contradiction
   · obtain ⟨S,m,bp,y⟩ := t q
     refine ⟨_,?_,bp,ih h.less y⟩
     rintro (_|(_|_)) (_|(_|_)) a <;> simp only [Play.side] at * <;> first | assumption | exact m _ _ a | contradiction

def swap (f : Pos a → Pos c) (g : Pos b → Pos d) : Pos (node a b) → Pos (node d c)
 | none => none
 | some (.inl p) => some (.inr (f p))
 | some (.inr q) => some (.inl (g q))

theorem Can.cross {R : Links b d} (h : Can n L) (k : Can n R) :
 Can n (Play.cross L R) := by
 induction n generalizing L R with
 | zero => exact h.safe.cross k.safe
 | succ n ih =>
   obtain ⟨_,f,f',e,w,z⟩ := Can.succ.mp h
   obtain ⟨_,g,g',i,j,t⟩ := Can.succ.mp k
   refine Can.succ.mpr ⟨h.safe.cross k.safe,swap f g,swap g' f',?_,?_,?_⟩
   · rintro (_|(_|_)) <;> simp only [swap,e,i]
   · rintro (_|(_|_)) <;> simp only [swap,w,j]
   rintro (_|(p|q))
   · exact ⟨_,fun _ _ a => a,trivial,ih h.less k.less⟩
   · obtain ⟨S,m,bp,y⟩ := z p
     refine ⟨_,?_,bp,ih y k.less⟩
     rintro (_|(_|_)) (_|(_|_)) a <;> simp only [Play.cross] at * <;> first | assumption | exact m _ _ a | contradiction
   · obtain ⟨S,m,bp,y⟩ := t q
     refine ⟨_,?_,bp,ih h.less y⟩
     rintro (_|(_|_)) (_|(_|_)) a <;> simp only [Play.cross] at * <;> first | assumption | exact m _ _ a | contradiction

theorem Safe.functional (h : Safe L) {p q r} (u : L p q) (v : L p r) : q=r := by
 obtain ⟨_,_,_,z⟩ := h
 exact inject _ _ _ ((z _ _ u).2.symm.trans (z _ _ v).2)
end Deletion.Play
