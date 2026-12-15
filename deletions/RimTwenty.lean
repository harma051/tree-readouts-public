import PairScreens
namespace Distance.Catalog

/-- With w the sum of subtree orders along the path, the adjusted
    central tag has residue 2w−q modulo 31. Its second digit bounds
    the last subtree order. Only depths one through four are needed. -/
def margin (q : Nat) (v : Row) :=
 let i := level4 v.1
 if i=0 ∨ v.2%32≠1 then true else
 inside (q+stairs i+i*(v.2/32%32-2)) ((i+1)*q-stairs i) (16*(v.2+q))

theorem marginOK {q : Nat} {x : Code} {v : Row} (a : x∈trees q)
 (pos : 0<q) (h : v∈tags true x) : margin q v=true := by
 obtain ⟨z,u,rfl⟩ := List.mem_map.mp h
 obtain ⟨y,t,rfl⟩ := List.mem_map.mp a
 obtain ⟨f,g⟩ := growRange (genRange t)
 rw [Nat.sub_add_cancel pos] at f g
 have bound : z.1*(plant y).d≤z.2 := by
   rcases List.mem_cons.mp u with rfl|j
   · simp [plant]
   obtain ⟨r,_,rfl⟩ := List.mem_map.mp j
   simp [liftRow,plant]
 let b := (adjust true (plant y).d z).2
 have e : b+32*z.1*(plant y).d=33*z.2 := by
   simp only [b,adjust,if_true,Nat.mul_assoc]; omega
 change (if level4 z.1=0 ∨ b%32≠1 then true else
   inside (q+stairs (level4 z.1)+level4 z.1*(b/32%32-2))
     ((level4 z.1+1)*q-stairs (level4 z.1)) (16*(b+q)))=true
 split
 · rfl
 next j =>
   obtain ⟨i,s,w,m,o,d,_,r,l,k⟩ := g z u
   have lev := level4_ok i (by rw [←m]; omega)
   have p : z.1≠1 := by
     intro one
     rw [one] at j
     exact j (.inl rfl)
   have digit : b/32%32-2≤s := by
     have div := o.resolve_left p
     have mult : 32*z.1*(plant y).d%1024=0 := by
       rw [show z.1=32*(z.1/32) by omega,←Nat.mul_assoc,show 32*32=1024 from rfl,Nat.mul_assoc]
       exact Nat.mul_mod_right _ _
     rw [if_neg p] at d
     omega
   have pm : z.1%31=1 := by
     rw [m]
     clear lev
     generalize i=t'
     induction t' with
     | zero => rfl
     | succ i ih => rw [Nat.pow_succ]; omega
   have res : z.1*(plant y).d%31=q%31 := by rw [Nat.mul_mod,pm,f.1]; simp
   rw [Nat.mul_assoc] at e
   rw [m,lev]
   apply inside_ok _ (by omega : w≤(i+1)*q-stairs i) (by omega)
   exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left i digit) _) l

set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def rimTest (n q : Nat) := (moves 2 n).all (spots (fun v => !margin q v) true)

theorem farSides : rimTest 5 15 && rimTest 6 14 && rimTest 7 13 := by decide +kernel

theorem outerClear {n q} {a c : Change} (x : CappedChange 2 n a) (y : CappedChange 2 q c)
 (h : n+q=20) (l : 13≤q) : Clears true a c := by
 have t := atLeast x.1
 have test : rimTest n q=true := by
   have b := farSides
   simp only [Bool.and_eq_true] at b
   rcases (show n=5 ∧ q=15 ∨ n=6 ∧ q=14 ∨ n=7 ∧ q=13 by omega) with
     ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact b.1.1
   · exact b.1.2
   · exact b.2
 have ok (z) (m : z∈trees q) : (tags true z).filter (fun v => !margin q v)=[] := by
   apply List.filter_eq_nil_iff.mpr
   intro v g
   simp [marginOK m (by omega) g]
 have u := changeTrees y.1
 exact exclude _ (List.all_eq_true.mp test _ x.mem) (ok _ u.1) (ok _ u.2)
end Distance.Catalog
