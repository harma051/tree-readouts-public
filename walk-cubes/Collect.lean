import Dual
namespace HC
open T

def spots : T → T → List Spot
 | e,_ => []
 | n a b,w => ⟨a,b,w⟩ :: (spots a (n b w) ++ spots b (n a w))

variable {F : Spot → Spot → Nat → Prop} {a b u v : List Spot} {i j k : Nat}
 {f : Spot → Int}

theorem Zip.append (x : Zip F a b i) (y : Zip F u v j) :
 Zip F (a++u) (b++v) (i+j) := by
 induction x with
 | nil => simpa using y
 | cons p _ ih => rw [Nat.add_assoc]; exact .cons p ih

theorem Match.append (x : Match F a b i) (y : Match F u v j) :
 Match F (a++u) (b++v) (i+j) := by
 obtain ⟨_,p,q⟩ := x
 obtain ⟨_,s,t⟩ := y
 exact ⟨_,p.append s,q.append t⟩

theorem Match.left (p : a.Perm u) (h : Match F a b i) : Match F u b i := by
 induction p generalizing b i with
 | nil => exact h
 | cons x _ ih =>
   obtain ⟨_,q,z⟩ := h
   cases z with
   | cons l t =>
     obtain ⟨_,s,w⟩ := ih ⟨_,.refl _,t⟩
     exact ⟨_,q.trans (.cons _ s),.cons l w⟩
 | swap =>
   obtain ⟨_,q,z⟩ := h
   cases z with
   | cons l t =>
     cases t with
     | cons m w =>
       rw [Nat.add_left_comm]
       exact ⟨_,q.trans (.swap _ _ _),.cons m (.cons l w)⟩
 | trans _ _ ih ig => exact ig (ih h)

theorem Match.move (h : Match F a b i) (p : a.Perm u) (q : b.Perm v) : Match F u v i := by
 obtain ⟨_,s,z⟩ := h.left p
 exact ⟨_,q.symm.trans s,z⟩

structure Good (k : Nat) (f : Spot → Int) (a b : List Spot) (i : Nat) : Prop where
 walks : (a.map profile).Perm (b.map profile)
 now : Match (Cost true k) a b i
 earlier : ∀ j<k, Match (Cost true j) a b 0
 bill : total f a - total f b = (i:Int)

theorem Good.move (h : Good k f a b i) (p : a.Perm u) (q : b.Perm v) : Good k f u v i := by
 refine ⟨(p.symm.map _).trans (h.walks.trans (q.map _)),h.now.move p q,
   fun j l => (h.earlier j l).move p q,?_⟩
 rw [←totalPerm _ p,←totalPerm _ q,h.bill]

theorem sumAppend (a b : List Int) : (a++b).sum = a.sum + b.sum := by
 induction a with
 | nil => simp
 | cons x a ih => simp [ih,Int.add_assoc]

theorem Good.append (x : Good k f a b i) (y : Good k f u v j) :
 Good k f (a++u) (b++v) (i+j) := by
 refine ⟨?_,x.now.append y.now, fun l h => (x.earlier l h).append (y.earlier l h),?_⟩
 · simp only [List.map_append]; exact x.walks.append y.walks
 · have := x.bill; have := y.bill
   simp only [total,List.map_append,sumAppend] at *
   omega

theorem emptyGood : Good k f [] [] 0 :=
 ⟨.nil,⟨_,.nil,.nil⟩,fun _ _ => ⟨_,.nil,.nil⟩,by simp [total]⟩

theorem one {s z} (h : Cost true k s z i) : Match (Cost true k) [s] [z] i :=
 ⟨_,.refl _,.cons h .nil⟩

theorem steady {r x y a b c d g h} (hr : 2≤r)
 (p : Same (r+4) a d) (q : Same (r+4) b g) (t : Same (r+4) c h) :
 Good (r+4) (score r x y) [⟨a,b,c⟩] [⟨d,g,h⟩] 0 := by
 have w := wave p.close q.close t.close
 refine ⟨?_,one w,fun j l => one (wave (p.close.down l) (q.close.down l) (t.close.down l)),?_⟩
 · exact List.Perm.of_eq (congrArg (fun z => [z]) (probes_eq (s:=⟨a,b,c⟩) (z:=⟨d,g,h⟩) p.sim q.sim t.sim))
 · have := dual hr x y w
   have := dual hr y x w
   simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,score] at *
   omega

theorem bulk {r x y c h} (hr : 2≤r) (a) (t : Same (r+4) c h) :
 Good (r+4) (score r x y) (spots a c) (spots a h) 0 := by
 induction a generalizing c h with
 | e => exact emptyGood
 | n a b ih ig =>
   exact (steady hr (sid _ _) (sid _ _) t).append
     ((ih ((sid _ _).add t)).append (ig ((sid _ _).add t)))
end HC
