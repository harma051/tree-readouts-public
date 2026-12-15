import Returns
namespace Distance.GF
open Series Tree
noncomputable section

variable {K M B : Nat} {a b c d : State} {i j : Nat} {u v : Int}

theorem zeroH (i) : Hit nil i 0 := ⟨fun _ _ => rfl,rfl⟩

theorem crossed (h : Hit (a.r ⊟ b.r) i u) (g : Hit (c.r ⊟ d.r) j v) (p : u≠0) (q : v≠0)
 (lim : Limit K M (i+2+(j+2)) (i+2+(j+2)))
 (law : Power K (0-(u*(-v)+u*(-v))) ∧ Scale K (i+2+(j+2)) (0-↑(i+2+(j+2) : Nat)*(u*(-v)))) :
 Four K M (roof (join a c)) (roof (join b d)) (roof (join a d)) (roof (join b c)) := by
 let k := i+2+(j+2)
 have x : Hit (den (join a c).r ⊞ den (join b d).r ⊟
      (den (join a d).r ⊞ den (join b c).r)) k 0 := by
   rw [show den (join a c).r ⊞ den (join b d).r ⊟ (den (join a d).r ⊞ den (join b c).r)=nil by simp only [join,den];gf_ring]
   exact zeroH k
 have y : Hit (den (join a c).r ⊠ den (join b d).r ⊟
      den (join a d).r ⊠ den (join b c).r) k (u*(-v)) := by
   have eq : den (join a c).r ⊠ den (join b d).r ⊟ den (join a d).r ⊠ den (join b c).r=
       z ⊠ (a.r ⊟ b.r) ⊠ (z ⊠ (d.r ⊟ c.r)) := by simp only [join,den];gf_ring
   rw [eq]
   exact lead _ _ (shiftH h) (shiftH (flipH g))
 have e : (join a c).f ⊞ (join b d).f ⊟ ((join a d).f ⊞ (join b c).f)=nil := by
   funext i;simp only [join,atPlus,atSub,nil];omega
 have m := lossH (prodU (denU _) (denU _)) (prodU (denU _) (denU _)) y
 have nu := Int.mul_ne_zero p (Int.neg_ne_zero.mpr q)
 have nk : (k:Int)≠0 := by unfold k;omega
 have := Int.mul_ne_zero nk nu
 apply fourRoof (j:=k) (w:=0-↑k*(u*(-v))) x y _ (by omega) (by omega) (by omega) lim law
 rw [e]
 exact subH (zeroH _) m

theorem wrapFour (s : State) (h : Four K M a b c d) (budget : M+1≤B) :
 Four K B (roof (join a s)) (roof (join b s)) (roof (join c s)) (roof (join d s)) := by
 obtain ⟨i,j,u,v,w,p,q,g,m,n,k,lim,A,P⟩ := h
 have x : Hit (den (join a s).r ⊞ den (join b s).r ⊟
      (den (join c s).r ⊞ den (join d s).r)) (i+2) (-u) := by
   rw [show den (join a s).r ⊞ den (join b s).r ⊟ (den (join c s).r ⊞ den (join d s).r)=
     z ⊠ (c.r ⊞ d.r ⊟ (a.r ⊞ b.r)) by simp only [den,join];gf_ring]
   exact shiftH (flipH m)
 have y : Hit (den (join a s).r ⊠ den (join b s).r ⊟
      den (join c s).r ⊠ den (join d s).r) (i+2) (-u) := by
   rw [show den (join a s).r ⊠ den (join b s).r ⊟ den (join c s).r ⊠ den (join d s).r=
     z ⊠ (c.r ⊞ d.r ⊟ (a.r ⊞ b.r)) ⊠ den s.r ⊞ z ⊠ (z ⊠ (a.r ⊠ b.r ⊟ c.r ⊠ d.r))
     by simp only [join,den];gf_ring]
   simpa using addH (unitH (shiftH (flipH m)) (denU s.r))
     (lowerH (shiftH (shiftH k)) (j:=i+2) (by omega))
 have l := lowerH (lossH (prodU (denU _) (denU _)) (prodU (denU _) (denU _)) y) (j:=j) (by omega)
 apply fourRoof (j:=j) (w:=v) x y _ (by omega) q (by omega) (raiseLimit lim budget)
   ⟨by rw [show -u-(-u + -u)=u by omega];exact A,P⟩
 rw [show (join a s).f ⊞ (join b s).f ⊟ ((join c s).f ⊞ (join d s).f)=
   a.f ⊞ b.f ⊟ (c.f ⊞ d.f) by funext i;simp only [join,atPlus,atSub];omega]
 simpa using subH n l

theorem crossing {N : Nat} (p : Seen K M a b) (q : Seen K N c d)
 (g : 2*(M+N)≤B) :
 Four (2*K+4) B (roof (join a c)) (roof (join b d)) (roof (join a d)) (roof (join b c)) := by
 obtain ⟨_,_,_,_,h,_,_,x,_,l,A,_⟩ := p
 obtain ⟨_,_,_,_,u,_,_,y,_,r,C,_⟩ := q
 exact crossed x y h u (by unfold Limit Window at *;omega) (productLaw A C _)

#print axioms crossed
#print axioms wrapFour
end
end Distance.GF
