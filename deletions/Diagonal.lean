import TwoSites
namespace Distance.Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {j : Nat} {c : Int}

def moment (T : Tree V) (i : Nat) (f : Int → Int) :=
 total T.nodes (fun v => f (T.walks v v i))

theorem totalMap (m : Match V W) (T : Tree V) (U : Tree W) (f : W → Int) :
 total T.nodes (fun i => f (m.f i))=total U.nodes f := by
 have h := m.maps T.once U.once (fun _ => iff_of_true (T.all _) (U.all _))
 have g := permSum (h.map f)
 rw [List.map_map] at g
 exact g

theorem TwoSites.loss (h : T.TwoSites U j c) :
 ∃ a, ∀ f : Int → Int, T.moment j f-U.moment j f=f (a+c)+f (a-c)-f a-f a := by
 obtain ⟨m,x,y,d,_,e,l,r,h⟩ := h
 let a := U.walks (m.f x) (m.f x) j
 have u : U.walks (m.f y) (m.f y) j=a := e.symm
 have s : T.walks x x j=a+c := by unfold a; omega
 have t : T.walks y y j=a-c := by omega
 refine ⟨a,?_⟩
 intro f
 let g (v) := f (U.walks v v j)
 let L := f (a+c)-f a
 let R := f (a-c)-f a
 have p (v : V) : f (T.walks v v j)=g (m.f v)+(T.walks x v 0*L+T.walks y v 0*R) := by
   rw [walks,walks]
   by_cases b : x=v
   · subst v
     rw [if_pos ((T.zero _ _).mpr rfl),if_neg (mt (T.zero _ _).mp d.symm),s,Int.one_mul,Int.zero_mul]
     change _=f a+(L+0)
     unfold L; omega
   rw [if_neg (mt (T.zero _ _).mp b)]
   by_cases w : y=v
   · subst v
     unfold g
     rw [if_pos ((T.zero _ _).mpr rfl),u,t,Int.one_mul,Int.zero_mul]
     unfold R; omega
   rw [if_neg (mt (T.zero _ _).mp w),h v (Ne.symm b) (Ne.symm w) j (by omega),
     Int.zero_mul,Int.zero_mul,Int.add_zero,Int.add_zero]
 change total T.nodes (fun v => f (T.walks v v j))-total U.nodes g=_
 rw [funext p,totalAdd,totalAdd,totalMap m T U g,T.unitColumn x (fun _ => L),T.unitColumn y (fun _ => R)]
 unfold L R; omega

theorem TwoSites.squares (h : T.TwoSites U j c) :
 T.moment j (fun z => z*z)-U.moment j (fun z => z*z)=2*c*c := by
 obtain ⟨a,g⟩ := h.loss
 rw [g,show (2:Int)*c*c=c*c+c*c by rw [Int.mul_assoc]; omega]
 simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
 omega

theorem TwoSites.shorter (h : T.TwoSites U j c) (i) (u : i<j) (f) :
 T.moment i f=U.moment i f := by
 obtain ⟨m,_,_,_,e,_⟩ := h
 unfold moment
 simp only [fun v => e v i u]
 exact totalMap m T U (fun v => f (U.walks v v i))

#print axioms TwoSites.squares
end Distance.Tree
