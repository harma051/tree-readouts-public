import FirstDistance
namespace Distance.Profile
abbrev Edge := Nat × Nat

/-- A vertex off the path contributes an arrow between its two distances.
    Its predecessor is one step closer to both endpoints. -/
def Fit (D : Nat) (l : List Edge) :=
 ∀ a b, (a,b)∈l → 0<a ∧ 0<b ∧ a≠b ∧ (a+b)%2=D%2 ∧
  (a+b=D+2 ∨ (a-1,b-1)∈l)

def Bump (a b u v : Nat) := (a=u+1 ∧ b=v+1) ∨ (a=v+1 ∧ b=u+1)
def Clear (l : List Edge) := ∀ a b, (a,b)∈l → (b,a)∉l
variable {l r : List Edge} {a b u v w t D : Nat}

theorem Fit.perm (h : Fit D l) (e : l.Perm r) : Fit D r := by
 intro i j
 simp only [←e.mem_iff]
 exact h i j

theorem readBump (p : 0<a) (q : 0<b)
 (h : (a-1,b-1)∈[(u,v),(v,u)]) : Bump a b u v := by
 simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
 rcases h with ⟨h,k⟩|⟨h,k⟩
 · exact .inl ⟨by omega,by omega⟩
 · exact .inr ⟨by omega,by omega⟩

theorem support (clean : Clear l)
 (f : Fit D (l++([(u,v),(v,u)]++[(w,t),(t,w)]))) :
 u+v=D+2 ∨ Bump u v w t := by
 obtain ⟨a,b,c,_,e⟩ := f u v (by simp)
 obtain ⟨_,_,_,_,h⟩ := f v u (by simp)
 by_cases q : u+v=D+2
 · exact .inl q
 have g := e.resolve_left q
 have j := h.resolve_left (by omega)
 simp only [List.mem_append] at g j
 right
 rcases g with i|i|i
 · rcases j with k|k|k
   · exact False.elim (clean _ _ i k)
   · have := readBump b a k; unfold Bump at this; omega
   · rcases readBump b a k with ⟨m,n⟩|⟨m,n⟩
     · exact .inr ⟨n,m⟩
     · exact .inl ⟨n,m⟩
 · have := readBump a b i; unfold Bump at this; omega
 · exact readBump a b i

theorem fromExtra (p : 0<a) (h : ∀ i j, (i,j)∈l → i%2=a%2)
 (e : a+b=D+2 ∨ (a-1,b-1)∈l++r) :
 a+b=D+2 ∨ (a-1,b-1)∈r := by
 rcases e with z|z
 · exact .inl z
 rcases List.mem_append.mp z with i|i
 · have := h _ _ i; omega
 · exact .inr i

theorem single (p : 0<a) (q : 0<b)
 (h : ∀ i j, (i,j)∈l → i%2=a%2)
 (e : a+b=D+2 ∨ (a-1,b-1)∈l++[(u,v),(v,u)]) :
 a+b=D+2 ∨ Bump a b u v :=
 (fromExtra p h e).imp_right (readBump p q)

theorem double (p : 0<a) (q : 0<b)
 (h : ∀ i j, (i,j)∈l → i%2=a%2)
 (e : a+b=D+2 ∨ (a-1,b-1)∈l++([(u,v),(v,u)]++[(w,t),(t,w)])) :
 a+b=D+2 ∨ Bump a b u v ∨ Bump a b w t :=
 (fromExtra p h e).imp_right (fun z => (List.mem_append.mp z).imp (readBump p q) (readBump p q))

theorem triangle {c : Nat} (x : a+b=D+2 ∨ Bump a b u v ∨ Bump a b w t)
 (y : b+c=D+2 ∨ Bump b c u v ∨ Bump b c w t)
 (z : c+a=D+2 ∨ Bump c a u v ∨ Bump c a w t)
 (e0 : a≠b) (e1 : b≠c) (e2 : c≠a)
 (h : u+v=D+2 ∨ Bump u v w t) (k : w+t=D+2 ∨ Bump w t u v)
 (ab : a%2=b%2) (bc : b%2=c%2) : False := by
 have pq : a+b≠b+c := by omega
 have qr : b+c≠c+a := by omega
 have rp : c+a≠a+b := by omega
 have s {i j : Nat} (p : Bump i j u v) : i+j=u+v+2 := by unfold Bump at p; omega
 have t' {i j : Nat} (p : Bump i j w t) : i+j=w+t+2 := by unfold Bump at p; omega
 have r : u+v≠w+t := by
   intro g
   have ax := x.imp_right (fun z => z.elim s (fun f => (t' f).trans (by rw [g])))
   have ay := y.imp_right (fun z => z.elim s (fun f => (t' f).trans (by rw [g])))
   have az := z.imp_right (fun z => z.elim s (fun f => (t' f).trans (by rw [g])))
   omega
 have ht : Bump u v w t ∨ Bump w t u v := by
   rcases h with g|g
   · exact .inr (k.resolve_left (by omega))
   · exact .inl g
 have alt : a%2=u%2 ∨ a%2=v%2 ∨ a%2=w%2 := by
   clear h k x y z e0 e1 e2 pq qr rp
   unfold Bump at ht; omega
 have forbid {i j m n : Nat} (p : a%2=i%2) (q : a%2=j%2) (b : Bump i j m n) :
     a%2≠m%2 ∧ a%2≠n%2 := by unfold Bump at b; omega
 have ac := ab.trans bc
 rcases alt with g|g|g
 · have i := x.imp_right (fun v => t' (v.resolve_left fun f => (forbid rfl ab f).1 g))
   have j := y.imp_right (fun v => t' (v.resolve_left fun f => (forbid ab ac f).1 g))
   have m := z.imp_right (fun v => t' (v.resolve_left fun f => (forbid ac rfl f).1 g))
   omega
 · have i := x.imp_right (fun v => t' (v.resolve_left fun f => (forbid rfl ab f).2 g))
   have j := y.imp_right (fun v => t' (v.resolve_left fun f => (forbid ab ac f).2 g))
   have m := z.imp_right (fun v => t' (v.resolve_left fun f => (forbid ac rfl f).2 g))
   omega
 · have i := x.imp_right (fun v => s (v.resolve_right fun f => (forbid rfl ab f).1 g))
   have j := y.imp_right (fun v => s (v.resolve_right fun f => (forbid ab ac f).1 g))
   have m := z.imp_right (fun v => s (v.resolve_right fun f => (forbid ac rfl f).1 g))
   omega
theorem three {c : Nat} (x : a+b=D+2 ∨ Bump a b u v)
 (y : b+c=D+2 ∨ Bump b c u v) (z : c+a=D+2 ∨ Bump c a u v)
 (e0 : a≠b) (e1 : b≠c) (e2 : c≠a) : False := by
 have s {i j : Nat} (p : Bump i j u v) : i+j=u+v+2 := by unfold Bump at p; omega
 have i := x.imp_right s
 have j := y.imp_right s
 have m := z.imp_right s
 omega

theorem four {c d e : Nat} (i : a+b=D+2 ∨ Bump a b u v)
 (j : b+c=D+2 ∨ Bump b c u v) (k : c+d=D+2 ∨ Bump c d u v)
 (l : d+e=D+2 ∨ Bump d e u v)
 (ac : a≠c) (bd : b≠d) (ce : c≠e) (ad : a≠d) (be : b≠e) : False := by
 have s {i j : Nat} (p : Bump i j u v) : i+j=u+v+2 := by unfold Bump at p; omega
 have ii := i.imp_right s
 have jj := j.imp_right s
 have kk := k.imp_right s
 have ll := l.imp_right s
 by_cases p : a+b=D+2
 · have q := j.resolve_left (by omega)
   have r := l.resolve_left (by omega)
   unfold Bump at q r; omega
 · have q := i.resolve_left p
   have r := k.resolve_left (by omega)
   unfold Bump at q r; omega

theorem cycle3_1 {D a b c u v : Nat}
 (f : Fit D ([(a,b),(b,c),(c,a)] ++ [(u,v),(v,u)])) : False := by
 obtain ⟨p0,_,e0,m0,u0⟩ := f a b (by simp)
 obtain ⟨p1,_,e1,m1,u1⟩ := f b c (by simp)
 obtain ⟨p2,_,e2,m2,u2⟩ := f c a (by simp)
 have parity : ∀ i j, (i,j)∈[(a,b),(b,c),(c,a)] → i%2=a%2 := by
   intro i j q
   simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at q
   rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
 have r0 := single p0 p1 (fun i j m => (parity i j m).trans (parity a b (by simp)).symm) u0
 have r1 := single p1 p2 (fun i j m => (parity i j m).trans (parity b c (by simp)).symm) u1
 have r2 := single p2 p0 (fun i j m => (parity i j m).trans (parity c a (by simp)).symm) u2
 exact three r0 r1 r2 e0 e1 e2

theorem cycle3_2 {D a b c u v w t : Nat}
 (even : D%2=0)
 (clean : Clear [(a,b),(b,c),(c,a)])
 (f : Fit D ([(a,b),(b,c),(c,a)] ++ ([(u,v),(v,u)]++[(w,t),(t,w)]))) : False := by
 obtain ⟨p0,_,e0,m0,u0⟩ := f a b (by simp)
 obtain ⟨p1,_,e1,m1,u1⟩ := f b c (by simp)
 obtain ⟨p2,_,e2,m2,u2⟩ := f c a (by simp)
 have h := support clean f
 have z := support clean (f.perm (List.perm_append_comm.append_left [(a,b),(b,c),(c,a)] : List.Perm _ ([(a,b),(b,c),(c,a)] ++ ([(w,t),(t,w)]++[(u,v),(v,u)]))))
 have parity : ∀ i j, (i,j)∈[(a,b),(b,c),(c,a)] → i%2=a%2 := by
   intro i j q
   simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at q
   rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
 have r0 := double p0 p1 (fun i j m => (parity i j m).trans (parity a b (by simp)).symm) u0
 have r1 := double p1 p2 (fun i j m => (parity i j m).trans (parity b c (by simp)).symm) u1
 have r2 := double p2 p0 (fun i j m => (parity i j m).trans (parity c a (by simp)).symm) u2
 exact triangle r0 r1 r2 e0 e1 e2 h z (by omega) (by omega)

theorem cycle4_1 {D a b c d u v : Nat}
 (h0 : a≠c) (h1 : b≠d) (h2 : c≠a) (h3 : d≠b)
 (even : D%2=0)
 (f : Fit D ([(a,b),(b,c),(c,d),(d,a)] ++ [(u,v),(v,u)])) : False := by
 obtain ⟨p0,_,e0,m0,u0⟩ := f a b (by simp)
 obtain ⟨p1,_,e1,m1,u1⟩ := f b c (by simp)
 obtain ⟨p2,_,e2,m2,u2⟩ := f c d (by simp)
 obtain ⟨p3,_,e3,m3,u3⟩ := f d a (by simp)
 have parity : ∀ i j, (i,j)∈[(a,b),(b,c),(c,d),(d,a)] → i%2=a%2 := by
   intro i j q
   simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at q
   rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
 have r0 := single p0 p1 (fun i j m => (parity i j m).trans (parity a b (by simp)).symm) u0
 have r1 := single p1 p2 (fun i j m => (parity i j m).trans (parity b c (by simp)).symm) u1
 have r2 := single p2 p3 (fun i j m => (parity i j m).trans (parity c d (by simp)).symm) u2
 have r3 := single p3 p0 (fun i j m => (parity i j m).trans (parity d a (by simp)).symm) u3
 exact four r0 r1 r2 r3 h0 h1 h2 e3.symm e0.symm

theorem cycle5_1 {D a b c d e u v : Nat}
 (h0 : a≠c) (h1 : b≠d) (h2 : c≠e) (h3 : d≠a) (h4 : e≠b)
 (even : D%2=0)
 (f : Fit D ([(a,b),(b,c),(c,d),(d,e),(e,a)] ++ [(u,v),(v,u)])) : False := by
 obtain ⟨p0,_,e0,m0,u0⟩ := f a b (by simp)
 obtain ⟨p1,_,e1,m1,u1⟩ := f b c (by simp)
 obtain ⟨p2,_,e2,m2,u2⟩ := f c d (by simp)
 obtain ⟨p3,_,e3,m3,u3⟩ := f d e (by simp)
 obtain ⟨p4,_,e4,m4,u4⟩ := f e a (by simp)
 have parity : ∀ i j, (i,j)∈[(a,b),(b,c),(c,d),(d,e),(e,a)] → i%2=a%2 := by
   intro i j q
   simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at q
   rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
 have r0 := single p0 p1 (fun i j m => (parity i j m).trans (parity a b (by simp)).symm) u0
 have r1 := single p1 p2 (fun i j m => (parity i j m).trans (parity b c (by simp)).symm) u1
 have r2 := single p2 p3 (fun i j m => (parity i j m).trans (parity c d (by simp)).symm) u2
 have r3 := single p3 p4 (fun i j m => (parity i j m).trans (parity d e (by simp)).symm) u3
 exact four r0 r1 r2 r3 h0 h1 h2 h3.symm h4.symm
end Distance.Profile
