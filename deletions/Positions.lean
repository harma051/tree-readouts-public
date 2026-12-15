import Experiments
namespace Deletion.Play
open Tree

/-- One actual vertex. The two summands index the two child trees. -/
def Pos : Tree → Type
 | nil => Empty
 | node x y => Option (Pos x ⊕ Pos y)

def mask (b : Bool) : (x : Tree) → Mask x
 | nil => ()
 | node x y => (b,mask b x,mask b y)

def one : (x : Tree) → Pos x → Mask x
 | nil,p => nomatch p
 | node x y,none => (true,mask false x,mask false y)
 | node x y,some (.inl p) => (false,one x p,mask false y)
 | node x y,some (.inr p) => (false,mask false x,one y p)

theorem inside (t) (m : Mask t) : within t (mask false t) m ∧ within t m (mask true t) := by
 induction t with
 | nil => exact ⟨trivial,trivial⟩
 | node a b l r =>
   exact ⟨⟨by simp [mask],(l m.2.1).1,(r m.2.2).1⟩,⟨fun _ => rfl,(l m.2.1).2,(r m.2.2).2⟩⟩

theorem noMark (t) : removed t (mask false t)=0 := by
 induction t <;> simp_all [removed,mask]

theorem uniqueZero (t) (m : Mask t) (h : removed t m=0) : m=mask false t :=
 ((emptyMask m h).2 _ (inside t m).1).1.symm

theorem count (x) (p : Pos x) : removed x (one x p)=1 := by
 induction x with
 | nil => exact nomatch p
 | node a b l r =>
   rcases p with _|(_|_) <;> simp [one,removed,noMark,l,r]

theorem inject (t) (u v : Pos t) (h : one t u=one t v) : u=v := by
 induction t with
 | nil => exact nomatch u
 | node a b l r =>
   have diff (x) (p : Pos x) : one x p ≠ mask false x := by
     intro e; have k := count x p; rw [e,noMark] at k; contradiction
   rcases u with _|(_|_) <;> rcases v with _|(_|_) <;>
     simp [one,Pos,Mask,diff] at h ⊢ <;> first | exact l _ _ h | exact r _ _ h | exact False.elim (diff _ _ h.2)

abbrev Links (x y) := Pos x → Pos y → Prop

variable {a b c d : Tree}

def empty (x y) : Links x y := fun _ _ => False
def diagonal (x) : Links x x := fun p q => p=q

def side (L : Links a c) (R : Links b d) : Links (node a b) (node c d)
 | none,none => True
 | some (.inl p),some (.inl q) => L p q
 | some (.inr p),some (.inr q) => R p q
 | _,_ => False

def cross (L : Links a c) (R : Links b d) : Links (node a b) (node d c)
 | none,none => True
 | some (.inl p),some (.inr q) => L p q
 | some (.inr p),some (.inl q) => R p q
 | _,_ => False

/-- A single witness for the entire history of selected vertex pairs. -/
def Safe (L : Links a c) :=
 ∃ (m : Mask a) (n : Mask c) (z : Bridge a c m n),
 ∀ p q, L p q → within a (one a p) m ∧ z.p.f (one a p)=one c q

theorem zeroMap {m n} (z : Bridge a c m n) :
 z.p.f (mask false a) = mask false c := by
 apply uniqueZero
 have h := (z.subsets _ _ (inside a m).1 (inside a m).1).2.1
 rw [←h,noMark]

theorem Safe.reverse {L : Links a c} (h : Safe L) : Safe (fun q p => L p q) := by
 obtain ⟨m,n,z,u⟩ := h
 refine ⟨n,m,⟨z.q,z.p,z.right,z.left⟩,?_⟩
 intro q p e
 obtain ⟨v,w⟩ := u p q e
 rw [←w]
 exact ⟨(z.p.below _ v).1,z.left.back _ v⟩

theorem Safe.same (t) : Safe (diagonal t) := by
 let m := mask true t
 exact ⟨m,m,⟨_,_,identPortInv t m,identPortInv t m⟩,
   fun p q e => ⟨(inside t _).2,congrArg (one t) e⟩⟩

theorem Safe.side {L : Links a c} {R : Links b d}
 (h : Safe L) (g : Safe R) : Safe (Play.side L R) := by
 obtain ⟨m,n,z,u⟩ := h
 obtain ⟨s,t,w,v⟩ := g
 refine ⟨_,_,⟨_,_,sidePortInv true z.left w.left,sidePortInv true z.right w.right⟩,?_⟩
 rintro (_|(_|p)) (_|(_|q)) e <;> simp only [Play.side] at e
 all_goals try contradiction
 · exact ⟨⟨fun _ => rfl,(inside _ _).1,(inside _ _).1⟩,by simp only [one,sidePort,zeroMap z,zeroMap w]⟩
 · obtain ⟨l,f⟩ := u _ _ e
   exact ⟨⟨fun _ => rfl,l,(inside _ _).1⟩,by simp only [one,sidePort,f,zeroMap w]⟩
 · obtain ⟨l,f⟩ := v _ _ e
   exact ⟨⟨fun _ => rfl,(inside _ _).1,l⟩,by simp only [one,sidePort,f,zeroMap z]⟩

theorem Safe.cross {L : Links a c} {R : Links b d}
 (h : Safe L) (g : Safe R) : Safe (Play.cross L R) := by
 obtain ⟨m,n,z,u⟩ := h
 obtain ⟨s,t,w,v⟩ := g
 refine ⟨_,_,⟨_,_,crossPortInv true z.left w.left,crossPortInv true w.right z.right⟩,?_⟩
 rintro (_|(_|p)) (_|(_|q)) e <;> simp only [Play.cross] at e
 all_goals try contradiction
 · exact ⟨⟨fun _ => rfl,(inside _ _).1,(inside _ _).1⟩,by simp only [one,crossPort,zeroMap z,zeroMap w]⟩
 · obtain ⟨l,f⟩ := u _ _ e
   exact ⟨⟨fun _ => rfl,l,(inside _ _).1⟩,by simp only [one,crossPort,f,zeroMap w]⟩
 · obtain ⟨l,f⟩ := v _ _ e
   exact ⟨⟨fun _ => rfl,(inside _ _).1,l⟩,by simp only [one,crossPort,f,zeroMap z]⟩

end Deletion.Play
