import Thin
namespace Distance.Catalog
variable {n m k lo : Nat} {x : Code} {z : Row}

/-- A depth-i row accumulates the orders of all i+1 subtrees
    along a path, modulo 31. Consecutive orders differ by at least one.
    The second digit bounds the last order from below. -/
def stairs : Nat → Nat
 | 0 => 0
 | i+1 => stairs i+i+1

def RangeRow (n : Nat) (v : Row) :=
 ∃ i u w : Nat, v.1=32^i ∧ (v.1=1 ∨ v.1%32=0) ∧
   v.2/32%32≤u+(if v.1=1 then 0 else 1) ∧
   u+i+1≤n ∧ w%31=v.2%31 ∧ n+stairs i+i*u≤w ∧ w+stairs i≤(i+1)*n

theorem addParent {d} (code : d%31=n%31) (one : d%32=1)
 (h : RangeRow m z) (smaller : m<n) : RangeRow n (liftRow d z) := by
 obtain ⟨i,u,w,p,s,b,g,e,l,r⟩ := h
 have a : 32*z.1≠1 := by omega
 refine ⟨i+1,u,w+n,?_,.inr (by simp [liftRow]),?_,by omega,?_,?_,?_⟩
 · rw [Nat.pow_succ,←p,Nat.mul_comm]; rfl
 · simp only [liftRow,if_neg a]
   rcases s with f|f
   · rw [f] at b ⊢
     simp only [if_pos] at b
     omega
   · have t : 32*z.1*d%1024=0 := by
       rw [show z.1=32*(z.1/32) by omega,←Nat.mul_assoc,show 32*32=1024 from rfl,Nat.mul_assoc]
       exact Nat.mul_mod_right _ _
     split at b <;> omega
 · have t : z.1%31=1 := by
     rw [p]
     have pow (a : Nat) : 32^a%31=1 := by
       induction a with
       | zero => rfl
       | succ a ih => rw [Nat.pow_succ]; omega
     exact pow i
   have j : (32*z.1*d)%31=n%31 := by
     rw [Nat.mul_mod,Nat.mul_mod 32,t,code,show 32%31=1 from rfl]
     simp
   simp only [liftRow]; omega
 · rw [stairs,Nat.succ_mul]; omega
 · have t := Nat.mul_le_mul_left (i+1) smaller
   rw [Nat.mul_succ] at t
   rw [stairs,Nat.succ_mul (i+1)]
   omega

def ForestRange (n : Nat) (x : Code) :=
 x.d%31=n%31 ∧ x.d%32≤n ∧ (∃ a≤n, x.d%33=(32*n+2*a)%33) ∧
 ∀ v∈x.rows, ∃ m≤n, RangeRow m v

theorem growRange (p : ForestRange n x) :
 ForestRange (n+1) (plant x) ∧ ∀ v∈(plant x).rows, RangeRow (n+1) v := by
 obtain ⟨h,b,⟨a,u,q⟩,r⟩ := p
 have key : (1+32*x.d)%31=(n+1)%31 := by omega
 have g : ∀ v∈(plant x).rows, RangeRow (n+1) v := by
   intro v j
   rcases List.mem_cons.mp j with rfl|i
   · refine ⟨0,x.d%32,n+1,rfl,.inl rfl,?_,by omega,key.symm,?_,?_⟩
     · simp only [if_pos,Nat.add_zero]; omega
     · simp [stairs]
     · simp [stairs]
   obtain ⟨z,e,rfl⟩ := List.mem_map.mp i
   obtain ⟨m,f,t⟩ := r z e
   exact addParent key (by omega) t (by omega)
 refine ⟨⟨key,?_,⟨n+1-a,by omega,?_⟩,fun v e => ⟨_,Nat.le_refl _,g v e⟩⟩,g⟩ <;>
   simp only [plant] <;> omega

theorem plusRange {y : Code} (h : ForestRange n x) (e : ForestRange m y) :
 ForestRange (n+m) (cat x y) := by
 obtain ⟨a,b,⟨i,j,p⟩,u⟩ := h
 obtain ⟨c,d,⟨s,t,q⟩,v⟩ := e
 simp only [ForestRange,cat,List.mem_append]
 refine ⟨by omega,?_,⟨i+s,by omega,by omega⟩,?_⟩
 · rw [Nat.add_mod]; exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add b d)
 · intro z g
   rcases g with g|g
   · obtain ⟨r,h,w⟩ := u z g
     exact ⟨r,by omega,w⟩
   · obtain ⟨r,h,w⟩ := v z g
     exact ⟨r,by omega,w⟩

theorem genRange (h : x∈gen k n lo) : ForestRange n x := by
 have nil : ForestRange 0 empty := ⟨rfl,Nat.le_refl _,⟨0,Nat.le_refl _,rfl⟩,by simp [empty]⟩
 induction k generalizing n lo x with
 | zero =>
   rw [gen] at h; split at h
   · obtain rfl := List.mem_singleton.mp h
     subst n; exact nil
   · contradiction
 | succ k ih =>
   rw [gen] at h; split at h
   · obtain rfl := List.mem_singleton.mp h
     subst n; exact nil
   obtain ⟨i,u,r⟩ := List.mem_flatMap.mp h
   have := List.mem_range.mp u
   split at r
   · contradiction
   obtain ⟨v,a,b⟩ := List.mem_flatMap.mp r
   obtain ⟨w,e,rfl⟩ := List.mem_map.mp b
   have g := plusRange (growRange (ih a)).1 (ih e)
   rwa [show i+1+(n-(i+1))=n by omega] at g

end Distance.Catalog
