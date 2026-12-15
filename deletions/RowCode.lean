import Thresholds
namespace Distance.Tree
variable {V W : Type} (T : Tree V) (U : Tree W)

def put {A : Type} (p : A → A → Bool) (x : A) : List A → List A
 | [] => [x]
 | y::s => if p x y then x::y::s else y::put p x s

def orderBy {A : Type} (l : List A) (p : A → A → Bool) := l.foldr (put p) []

theorem ordered {A : Type} (l : List A) (p : A → A → Bool) : (orderBy l p).Perm l := by
 have ins (x : A) (t : List A) : (put p x t).Perm (x::t) := by
   induction t with
   | nil => exact .refl _
   | cons y t ih =>
     rw [put]; split
     · exact .refl _
     · exact (ih.cons _).trans (.swap _ _ _)
 induction l with
 | nil => exact .refl _
 | cons x l ih => exact (ins x _).trans (ih.cons x)

def lexLe : List Nat → List Nat → Bool
 | [],_ => true
 | _::_,[] => false
 | x::l,y::r => if x=y then lexLe l r else decide (x<y)

/-- The distance degree sequence in expanded form, including the zero. -/
def rowCode (x : V) := orderBy (T.nodes.map (T.d x)) (fun i j => decide (i≤j))

def table := orderBy (T.nodes.map T.rowCode) lexLe

def deg (x : V) := (T.nodes.map (T.d x)).count 1

def detail (x : V) := (T.deg x,(T.nodes.map (fun z => if T.d x z=1 then T.deg z else 0)).count 2)

def diameter (d : Nat) := (∀ x, T.ecc x≤d) ∧ ∃ x, T.ecc x=d

variable {T U}

theorem sortedPerm {A : Type} {l r : List A} {p : A → A → Bool}
 (e : orderBy l p=orderBy r p) : l.Perm r := by
 apply (ordered _ p).symm.trans
 rw [e]; exact ordered _ _

theorem tableSame (v : V) (w : W) (e : T.table=U.table) : T.Same U 1 := by
 obtain ⟨f,g,a,b⟩ := assign v w (sortedPerm e) T.once U.once
 refine ⟨⟨f,g,fun x => (a _ (T.all x)).2.1,fun y => (b _ (U.all y)).2.1⟩,?_⟩
 intro x
 have u := (a _ (T.all x)).2.2
 obtain ⟨i,j,h,k⟩ := assign v w (sortedPerm u) T.once U.once
 exact ⟨trivial,⟨i,j,fun z => (h _ (T.all z)).2.1,fun z => (k _ (U.all z)).2.1⟩,
   fun z => ⟨(h _ (T.all z)).2.2,trivial⟩⟩

theorem counts {A : Type} [DecidableEq A] (m : Match V W) (f : V→A) (g : W→A)
 (e : ∀ z, f z=g (m.f z)) (a : A) :
 (T.nodes.map f).count a=(U.nodes.map g).count a := by
 have p := (m.maps T.once U.once (by simp [T.all,U.all])).map g
 rw [List.map_map,show g ∘ m.f=f from funext fun z => (e z).symm] at p
 exact p.count_eq _

theorem Color.degree {x y} (e : T.Color U 1 x y) : T.deg x=U.deg y := by
 obtain ⟨_,m,z⟩ := e
 exact counts (T:=T) (U:=U) m (T.d x) (U.d y) (fun i => (z i).1) _

theorem Color.details {x y} (e : T.Color U 2 x y) : T.detail x=U.detail y := by
 obtain ⟨p,m,z⟩ := e
 unfold detail
 rw [p.degree]
 exact congrArg (Prod.mk _) (counts (T:=T) (U:=U) m (fun i => if T.d x i=1 then T.deg i else 0)
    (fun i => if U.d y i=1 then U.deg i else 0) (fun i => by simp only [(z i).1,(z i).2.degree]) _)

theorem absent {x} (e : T.detail x ∉ U.nodes.map U.detail) : ¬T.Same U 2 := by
 rintro ⟨m,z⟩
 exact e (List.mem_map.mpr ⟨_,U.all (m.f x),(z x).details.symm⟩)

theorem diameterOf {d : Nat} (h : T.nodes.all (fun v => decide (T.ecc v≤d))=true)
 (g : d∈T.nodes.map T.ecc) : T.diameter d := by
 obtain ⟨x,_,a⟩ := List.mem_map.mp g
 exact ⟨fun v => of_decide_eq_true (List.all_eq_true.mp h v (T.all _)),x,a⟩

theorem diameter.different {a b} (h : T.diameter a) (g : U.diameter b) (e : a≠b) :
 ¬T.Isomorphic U := by
 intro i
 obtain ⟨m,z⟩ := forget (invariant i 1)
 obtain ⟨p,x,r⟩ := h
 obtain ⟨q,y,t⟩ := g
 have u := (z x).radius
 have v := (z (m.g y)).radius
 rw [m.right] at v
 have := p (m.g y)
 have := q (m.f x)
 omega
end Distance.Tree
