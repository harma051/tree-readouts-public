import SeedForm
namespace Distance
open Classical
noncomputable section
variable {A B C : Type}

theorem divideMapped {f : A → C} {s t : List A} {l r : List C}
 (e : (l++r).Perm ((s++t).map f)) :
 ∃ a b c d, s.Perm (a++b) ∧ t.Perm (c++d) ∧
   ((a++c).map f).Perm l ∧ ((b++d).map f).Perm r := by
 induction l generalizing s t with
 | nil => exact ⟨[],s,[],t,.refl _,.refl _,.refl _,e.symm⟩
 | cons x l ih =>
   have u : ((x::(l++r)).map id).Perm ((s++t).map f) := by simpa using e
   obtain ⟨y,v,q,w,z⟩ := takeMatch u
   simp only [List.map_id] at z
   change x=f y at w
   subst x
   rcases List.mem_append.mp (q.mem_iff.mpr List.mem_cons_self) with i|i
   · obtain ⟨j,p⟩ := extract i
     have h : v.Perm (j++t) := (q.symm.trans (p.append_right t)).cons_inv
     obtain ⟨a,b,c,d,k,m,n,o⟩ := ih (z.trans (h.map _))
     exact ⟨y::a,b,c,d,p.trans (k.cons _),m,n.cons _,o⟩
   · obtain ⟨j,p⟩ := extract i
     have h : v.Perm (s++j) := (q.symm.trans ((p.append_left s).trans
       (List.perm_middle))).cons_inv
     obtain ⟨a,b,c,d,k,m,n,o⟩ := ih (z.trans (h.map _))
     exact ⟨a,b,y::c,d,k,p.trans (m.cons _),(List.perm_middle.map f).trans (n.cons _),o⟩

namespace Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {f : V → A} {g : W → A}
 {x y : V} {z w : W} {d s k : Nat}

/-- The two rows come from one tree. The columns are read using
    the matching of their children in the other tree. -/
structure Grid (T : Tree V) (U : Tree W) (f : V → A) (g : W → A)
 (x y : V) (z w : W) where
 a : List V
 b : List V
 c : List V
 d : List V
 row : (T.kids x).Perm (a++b)
 row' : (T.kids y).Perm (c++d)
 col : ((a++c).map f).Perm (U.frontRow g z)
 col' : ((b++d).map f).Perm (U.frontRow g w)

namespace Grid
variable (G : Grid T U f g x y z w)

def flip : Grid T U f g x y w z :=
 ⟨G.b,G.a,G.d,G.c,G.row.trans List.perm_append_comm,G.row'.trans List.perm_append_comm,G.col',G.col⟩

def turn : Grid T U f g y x w z :=
 ⟨G.d,G.c,G.b,G.a,G.row'.trans List.perm_append_comm,G.row.trans List.perm_append_comm,
   (List.perm_append_comm.map _).trans G.col',(List.perm_append_comm.map _).trans G.col⟩

def Linked (_G : Grid T U f g x y z w) :=
 (∃ t∈T.frontRow f x, t∈U.frontRow g z) ∧
 (∀ t∈T.frontRow f x, t∈T.frontRow f y → t∈U.frontRow g z → t∉U.frontRow g w)

theorem live (h : G.Linked) : G.a≠[] := by
 intro nil
 obtain ⟨⟨t,p,q⟩,bad⟩ := h
 have u := (G.row.map f).mem_iff.mp p
 have v := G.col.mem_iff.mpr q
 rw [nil,List.nil_append] at u v
 exact bad t p ((G.row'.map f).mem_iff.mpr (by rw [List.map_append]; exact List.mem_append_left _ v))
   q (G.col'.mem_iff.mp (by rw [List.map_append]; exact List.mem_append_left _ u))

theorem apart (h : G.Linked) (u) (i : u∈G.a) (v) (j : v∈G.d) : f u≠f v := by
 intro e
 exact h.2 (f u) (List.mem_map.mpr ⟨_,G.row.mem_iff.mpr (List.mem_append_left _ i),rfl⟩)
   (List.mem_map.mpr ⟨_,G.row'.mem_iff.mpr (List.mem_append_right _ j),e.symm⟩)
   (G.col.mem_iff.mp (List.mem_map.mpr ⟨_,List.mem_append_left _ i,rfl⟩))
   (G.col'.mem_iff.mp (List.mem_map.mpr ⟨_,List.mem_append_right _ j,e.symm⟩))
end Grid
end Tree

theorem Pool.noShared {l : List A} {r : List B} {s k d : Nat}
 (P : Pool A B C l r d s k) (a) (i : a∈l) (two : l.length=2) (len : l.length=r.length)
 (size : s=2*d) (t) (left : ∀ v∈l, t∈P.front v) (right : ∀ v∈r, t∈P.back v) : False := by
 have g := P.reserve len i [t] (by
   intro v h
   obtain ⟨b,q⟩ := P.prefixL _ h
   exact extract (q.mem_iff.mpr (List.mem_append_left b (left v h)))) (by
   intro v h
   obtain ⟨b,q⟩ := P.prefixR _ h
   exact extract (q.mem_iff.mpr (List.mem_append_left b (right v h))))
 rw [two,List.length_singleton] at g
 omega

end
end Distance
