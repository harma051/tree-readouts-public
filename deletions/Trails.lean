import Circulation
namespace Distance.Profile
variable {l : List Edge} {a b c d e D : Nat}

/-- The trail already traversed starts at a and ends at b. -/
def Trail (a b : Nat) (l : List Edge) :=
 (a::l.map Prod.fst).Perm (b::l.map Prod.snd)

theorem Trail.next (p : Trail a b l) (ne : a≠b) :
 ∃ c r, l.Perm ((b,c)::r) ∧ Trail a c r := by
 have u := (List.mem_cons.mp (p.mem_iff.mpr List.mem_cons_self)).resolve_left (Ne.symm ne)
 obtain ⟨⟨x,c⟩,h,w⟩ := List.mem_map.mp u
 change x=b at w; subst x
 obtain ⟨r,q⟩ := extract h
 refine ⟨c,r,q,?_⟩
 have i := (((q.map Prod.fst).cons a).symm.trans p).trans ((q.map Prod.snd).cons b)
 exact (List.perm_cons _).mp ((List.Perm.swap _ _ _).trans i)

theorem Trail.finish (p : Trail a b []) : b=a :=
 (List.perm_singleton.mp p).symm |> List.cons.inj |>.1

theorem short (p : Balanced l) (q : Clear l) (ne : l≠[]) : 3≤l.length := by
 cases l with
 | nil => contradiction
 | cons z l =>
   obtain ⟨a,b⟩ := z
   obtain ⟨c,r,u,v⟩ := Trail.next (a:=a) (b:=b) (l:=l) p q.head
   have w := q.perm (u.cons _)
   obtain ⟨d,s,g,_⟩ := v.next w.turn
   rw [List.length_cons,u.length_eq,List.length_cons,g.length_eq,List.length_cons]
   omega

theorem Trail.closed (p : Trail a a l) (q : Clear l) (h : l.length≤2) : l=[] := by
 by_cases g : l=[]
 · exact g
 · have := short ((List.perm_cons _).mp p : Balanced l) q g; omega

/-- After cancellation, at most five arrows remain. Following their targets
    gives a single cycle. The predecessor conditions rule out each length. -/
theorem noCycle {t : List Edge} (f : Fit D (l++pairs t))
 (p : Balanced l) (q : Clear l) (g : t≠[])
 (size : l.length+2*t.length≤7) (par : 5<l.length+2*t.length → D%2=0) :
 l=[] := by
 cases l with
 | nil => rfl
 | cons z l =>
   obtain ⟨a,b⟩ := z
   have gt : 0<t.length := by cases t <;> simp_all
   obtain ⟨c,r,u,v⟩ := Trail.next (a:=a) (b:=b) (l:=l) p q.head
   obtain ⟨d,s,w,h⟩ := v.next (q.perm (u.cons _)).turn
   have m := (u.trans (w.cons _)).cons (a,b)
   have k := q.perm m
   rw [m.length_eq,List.length_cons,List.length_cons,List.length_cons] at size par
   by_cases ad : a=d
   · subst d
     obtain rfl := h.closed k.tail.tail.tail (by omega)
     rw [List.length_nil] at size par
     match t with
     | [] => contradiction
     | [(i,j)] => exact False.elim (cycle3_1 (f.perm (m.append_right _)))
     | [(i,j),(x,y)] =>
       have odd := par (by simp)
       exact False.elim (cycle3_2 odd k (f.perm (m.append_right _)))
     | _::_::_::_ => simp only [List.length_cons] at size; omega
   obtain ⟨e,s',i,j⟩ := h.next ad
   have r' := m.trans (((i.cons _).cons _).cons _)
   have k' := q.perm r'
   rw [i.length_eq,List.length_cons] at size par
   have one : t.length=1 := by omega
   obtain ⟨⟨x,y⟩,rfl⟩ := List.length_eq_one_iff.mp one
   rw [List.length_singleton] at size par
   have even := par (by omega)
   by_cases ae : a=e
   · subst e
     obtain rfl := j.closed k'.tail.tail.tail.tail (by omega)
     have ca := k'.tail.tail.turn
     exact False.elim (cycle4_1 k'.turn k'.tail.turn ca k'.tail.turn.symm even
       (f.perm (r'.append_right _)))
   obtain ⟨z,t,w',h'⟩ := j.next ae
   rw [w'.length_eq,List.length_cons] at size
   obtain rfl := List.eq_nil_of_length_eq_zero (show t.length=0 by omega)
   obtain rfl := h'.finish
   have f' := r'.trans ((((w'.cons _).cons _).cons _).cons _)
   have i' := q.perm f'
   have eb : e≠b := by
     intro o
     subst e
     exact i' z b (by simp) (by simp)
   exact False.elim (cycle5_1 i'.turn i'.tail.turn i'.tail.tail.turn (Ne.symm ad) eb even
     (f.perm (f'.append_right _)))

theorem mirror (f : Fit D l) (p : Balanced l) (size : l.length≤7)
 (par : 5<l.length → D%2=0) : Reverse l := by
 obtain ⟨s,t,w,b,c⟩ := reducePairs p (fun _ _ j => (f _ _ j).2.2.1)
 rw [w.length_eq,List.length_append,(paired t).2] at size par
 have nil : s=[] := by
   by_cases z : t=[]
   · subst t
     simp [pairs] at w
     exact pairedSome (f.perm w) b c
   exact noCycle (f.perm w) b c z size par
 subst s
 rw [List.nil_append] at w
 exact (w.trans (paired t).1).trans (w.map _).symm

#print axioms mirror
end Distance.Profile
