import ThreeRounds
namespace Distance.Tree
open Classical GF Piece
noncomputable section

variable {V : Type} {T : Tree V} {n k d M : Nat} {l r : List V}

def Reduced (n N m : Nat) :=
 ∃ (V : Type) (T : Tree V) (k d : Nat) (a b : List V),
   Shift T T n k a b ∧ (T.woods true n a).length≤d ∧
   (T.woods true n a).length=N ∧ (GF.parts T d a).r=(GF.parts T d b).r ∧
   a.length=m ∧ b.length=m ∧ 2≤m ∧
   ∀ x∈a, ∀ y∈b, T.pouch n x≠T.pouch n y

theorem peelRoof {a b : State} (u : EvenSeries a.r) (v : EvenSeries b.r)
 (e : (roof a).r=(roof b).r) : a.r=b.r := by
 apply Classical.byContradiction
 intro ne
 obtain ⟨i,w,g,p,_⟩ := firstEven u v ne
 have k := invH (denU _) (denU _) (denH g)
 change inv (den a.r)=inv (den b.r) at e
 exact (Int.neg_ne_zero.mpr (Int.neg_ne_zero.mpr p))
   (by rw [←k.2,atSub,e,Int.sub_self])

theorem reduceInput (h : Shift T T n k l r)
 (u : (T.woods true n l).length≤d) (v : (T.woods true n l).length≤price (n+1)+M)
 (small : M≤price (n+1)) (e : (GF.parts T d l).r=(GF.parts T d r).r) :
 ∃ N m, N≤price (n+1)+M ∧ Reduced n N m := by
 induction d generalizing k l r with
 | zero => have := h.pay;rw [price] at this;omega
 | succ d step =>
   by_cases bal : (l.map (T.pouch n)).Perm (r.map (T.pouch n))
   · obtain ⟨x,z,s,t,p,q,m,big,g⟩ := h.deep bal
     have size : T.size x+(T.woods true n s).length=(T.woods true n l).length := by
       rw [woods,woods,(p.flatMap_right _).length_eq,List.flatMap_cons,List.length_append,T.bundleLen]
     have := T.trimToneLen (full:=true) n x
     have same := mapped m (T.twig (d+1)) (T.twig (d+1)) (fun _ i _ j f =>
       shortTwig (h.step _ (p.mem_iff.mpr (List.mem_cons_of_mem _ i)) _
         (q.mem_iff.mpr (List.mem_cons_of_mem _ j)) f)
         (by have := T.insideCost i n;omega) _)
     unfold GF.parts at e
     rw [forestPerm (p.map _),forestPerm (q.map _),List.map_cons,List.map_cons,
       forestCons,forestCons,twig,twig,evalBag,evalBag,forestPerm same] at e
     apply step g (by omega) (by omega)
     apply peelRoof (evenParts _ _ _) (evenParts _ _ _)
     funext j
     have f := congrFun e j
     simp only [join,atPlus] at f
     unfold GF.parts
     omega
   obtain ⟨s,i,t,j,p,q,m,bad,z,len,many⟩ := pouchPeel h.L h.R h.eq bal
   have L (x) (w : x∈i) := p.mem_iff.mpr (List.mem_append_right _ w)
   have R (y) (w : y∈j) := q.mem_iff.mpr (List.mem_append_right _ w)
   have g : Shift T T n k i j := by
     refine ⟨fun _ a => h.L _ (L _ a),fun _ a => h.R _ (R _ a),z,
       fun _ a _ b => h.step _ (L _ a) _ (R _ b),?_,?_⟩
     · intro high
       have w := toneImmediate (fun _ a => h.L _ (L _ a)) (fun _ a => h.R _ (R _ a)) high
       obtain ⟨x,f⟩ := List.exists_mem_of_ne_nil i (by intro g;simp [g] at many)
       obtain ⟨y,t',a⟩ := List.mem_map.mp (w.mem_iff.mp (List.mem_map.mpr ⟨x,f,rfl⟩))
       exact bad x f y t' (pouchEq.mpr (toneLocal a.symm))
     intro zero
     obtain ⟨c,a,b,o⟩ := h.base zero
     exact ⟨c,fun _ f => a _ (L _ f),fun _ f => b _ (R _ f),fun _ f _ w => o _ (L _ f) _ (R _ w)⟩
   have total : (T.woods true n s).length+(T.woods true n i).length=(T.woods true n l).length := by
     rw [woods,woods,woods,(p.flatMap_right _).length_eq,List.flatMap_append,List.length_append]
   have low := g.pay
   have same := mapped m (T.twig (d+1)) (T.twig (d+1)) (fun _ a _ b f =>
     shortTwig (h.step _ (p.mem_iff.mpr (List.mem_append_left _ a)) _
       (q.mem_iff.mpr (List.mem_append_left _ b)) f)
       (by have := T.insideCost a n;omega) _)
   refine ⟨(T.woods true n i).length,i.length,by omega,V,T,k,d+1,i,j,g,
     by omega,rfl,?_,rfl,len.symm,many,bad⟩
   unfold GF.parts at e
   rw [forestPerm (p.map _),forestPerm (q.map _),List.map_append,List.map_append,
     forestAdd,forestAdd,forestPerm same] at e
   funext a
   exact Int.add_left_cancel (congrFun e a)

theorem reduced (h : Quiet n M) (v : M≤price (n+1)) :
 ∃ N m, price (n+1)+2^(n+1)≤N ∧ N≤price (n+1)+M ∧ Reduced n N m := by
 obtain ⟨V,T,k,d,l,r,h,u,t,e⟩ := h
 obtain ⟨N,m,b,z⟩ := reduceInput h u t v e
 refine ⟨N,m,?_,b,z⟩
 obtain ⟨W,S,j,d',a,c,g,w,o,f,_⟩ := z
 have := g.pay
 have p := quietFloor (n:=n) (M:=N-price (n+1)) ⟨W,S,j,d',a,c,g,w,by omega,f⟩
 omega

-- All remaining components, on both sides, have the same size.
def EqualInputs (n m s : Nat) :=
 ∃ (V : Type) (T : Tree V) (k d : Nat) (a b : List V),
   Shift T T n k a b ∧ (T.woods true n a).length≤d ∧
   (T.woods true n a).length=m*s ∧ (GF.parts T d a).r=(GF.parts T d b).r ∧
   a.length=m ∧ b.length=m ∧
   (∀ x∈a, ∀ y∈b, T.pouch n x≠T.pouch n y) ∧
   (∀ x∈a, T.size x=s) ∧ (∀ y∈b, T.size y=s)

theorem reducedStep {N m : Nat} (h : Reduced (n+1) N m)
 (small : N≤price (n+2)+price (n+1)+9) :
 Quiet n ((N-price (n+2))/2) ∨
 ∃ s, N=m*s ∧ CrowdSize (price (n+1)) m s ∧ EqualInputs (n+1) m s := by
 obtain ⟨V,T,k,d,a,b,p,u,v,e,rfl,len,many,no⟩ := h
 obtain ⟨x,i⟩ := List.exists_mem_of_ne_nil a (by intro g;simp [g] at many)
 have bound : (T.woods true (n+1) a).length≤price (n+2)+price (n+1)+9 := by rw [v];exact small
 have bad : ∀ z∈a, ∀ y∈b, ¬(T.bundle true (n+1) z).Perm (T.bundle true (n+1) y) :=
   fun _ t _ w g => no _ t _ w (pouchEq.mpr g)
 obtain ⟨alt,mass,col⟩ := remaining p.L p.R p.eq bad x i bound
 rcases alt with two|crowd
 · left
   obtain ⟨a₁,a₂,rfl⟩ := listTwo two
   obtain ⟨b₁,b₂,rfl⟩ := listTwo (len.trans two)
   have c : Clash T T n a₁ a₂ b₁ b₂ := by
     have f := toneSize (col a₁ List.mem_cons_self)
     have low := p.pay
     change 2*T.size x=_ at mass
     change price (n+2)≤_ at low
     refine ⟨p.eq,?_,no,by omega,by omega⟩
     intro z m y t
     have g := toneImmediate p.L p.R p.eq
     obtain ⟨a,s,l⟩ := List.mem_map.mp (g.mem_iff.mpr (List.mem_map.mpr ⟨y,t,rfl⟩))
     exact ((col _ m).trans (col _ s).symm).trans l
   have g := frameOfCut p.L p.R ⟨[],[],a₁,a₂,b₁,b₂,.refl _,.refl _,.refl _,c,Nat.zero_le _⟩ d u
   rcases g.test (M:=(N-price (n+2))/2) (by rw [v];omega) with ⟨q,_⟩|⟨⟨_,j,_,_,_,t,_,_,hit,_⟩,_⟩
   · exact q
   exact False.elim (t (by rw [←hit.2,atSub];exact Int.sub_eq_zero.mpr (congrFun e j)))
 refine .inr ⟨_,(mass.trans v).symm,crowd,V,T,k,d,a,b,p,u,mass.symm,e,rfl,len,no,
   fun _ j => toneSize (col _ j),?_⟩
 intro y j
 obtain ⟨z,t,f⟩ := List.mem_map.mp ((toneImmediate p.L p.R p.eq).mem_iff.mpr (List.mem_map.mpr ⟨y,j,rfl⟩))
 exact toneSize (f.symm.trans (col z t))

open Catalog
private theorem below31 (g : (T.woods true 0 l).length≤31) (m : 2≤l.length)
 {x} (i : x∈l) : T.size x<31 := by
 obtain ⟨s,p⟩ := extract i
 have a := p.length_eq
 rw [List.length_cons] at a
 obtain ⟨v,j⟩ := List.exists_mem_of_ne_nil s (by intro u;rw [u,List.length_nil] at a;omega)
 have := T.insideCost j 0
 have := T.trimToneLen (full:=true) 0 v
 unfold woods at g
 rw [(p.flatMap_right _).length_eq,List.flatMap_cons,List.length_append,T.bundleLen] at g
 change _+(T.woods true 0 s).length≤31 at g
 omega

theorem firstWidth {N m : Nat} (h : Reduced 0 N m) (small : N≤31) : 5*m≤N := by
 obtain ⟨V,T,k,d,a,b,p,_,size,_,rfl,len,many,no⟩ := h
 obtain ⟨_,l,r,u⟩ := p.base rfl
 have g (x) (i : x∈a) : 5≤T.size x := by
   apply Nat.le_of_not_gt
   intro tiny
   have w := toneImmediate p.L p.R p.eq
   obtain ⟨y,j,e⟩ := List.mem_map.mp (w.mem_iff.mp (List.mem_map.mpr ⟨x,i,rfl⟩))
   have eq := equalDown (l x i) (r y j) (toneHue e.symm)
   have low := below31 (T:=T) (l:=b) (by rw [←p.eq.length_eq,size];exact small) (by omega) j
   have f : (T.entry x).d%31=(T.entry y).d%31 := congrArg (·%31) eq
   rw [(T.catalogued x).2.1,(T.catalogued y).2.1,T.downMod,T.downMod,
       Nat.mod_eq_of_lt (by omega : T.size x<31),Nat.mod_eq_of_lt low] at f
   have z : (T.entry x).rows.Perm (T.entry y).rows := by
     apply Classical.byContradiction
     intro bad
     have t := (T.catalogued y).1
     rw [←f] at t
     exact (Nat.not_le_of_gt tiny) (atLeast (changeMem (T.catalogued x).1 t eq bad))
   have same := copyRows (l x i) (r y j) (by simp [copy,eq,List.isPerm_iff.mpr z])
   exact no x i y j (pouchEq.mpr (liftStrip (by omega) ((l x i).1.trans (r y j).1.symm)
     (u x i y j same) same))
 have bound (s : List V) (v : ∀ x∈s, 5≤T.size x) : 5*s.length≤(T.woods true 0 s).length := by
   induction s with
   | nil => simp
   | cons x s ih =>
     have t := ih (fun _ j => v _ (List.mem_cons_of_mem _ j))
     have f := v x List.mem_cons_self
     unfold woods at t ⊢
     rw [List.flatMap_cons,List.length_append,T.bundleLen,List.length_cons]
     omega
 rw [←size]
 exact bound a g

/-- Every competitor at round four or later must produce one of these.
The number of roots is counted after cancellation. -/
def ShortList (M : Nat) :=
 (∃ N m, 20≤N ∧ N≤31 ∧ 4*(N-18)≤M ∧ 2≤m ∧ 5*m≤N ∧ Reduced 0 N m) ∨
 (∃ s, 28≤s ∧ s≤33 ∧ 2*(3*s-74)≤M ∧ EqualInputs 1 3 s) ∨
 (52≤M ∧ EqualInputs 1 4 25) ∨
 (∃ s, 112≤s ∧ s≤117 ∧ 3*s-298≤M ∧ EqualInputs 2 3 s)

theorem narrowQuiet (h : Quiet 2 M) (limit : M≤55) : ShortList M := by
 obtain ⟨N,m,_,u,a⟩ := reduced h (by change M≤298;omega)
 change N≤298+M at u
 rcases reducedStep a (by change N≤298+74+9;omega) with h|⟨s,e,g,gs⟩
 · obtain ⟨J,l,_,v,b⟩ := reduced h (by change (N-298)/2≤74;omega)
   change J≤74+(N-298)/2 at v
   rcases reducedStep b (by change J≤74+18+9;omega) with q|⟨t,j,z,zs⟩
   · obtain ⟨K,r,w,y,c⟩ := reduced q (by change (J-74)/2≤18;omega)
     change K≤18+(J-74)/2 at y
     have width := firstWidth c (by omega)
     have two : 2≤r := by
       obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,f,_⟩ := c
       exact f
     exact .inl ⟨K,r,w,by omega,by omega,two,width,c⟩
   change CrowdSize 18 l t at z
   rcases z with ⟨rfl,f⟩|⟨rfl,f⟩
   · subst J;exact .inr (.inl ⟨t,by omega,by omega,by omega,zs⟩)
   have eq : t=25 := by omega
   subst t
   exact .inr (.inr (.inl ⟨by omega,zs⟩))
 change CrowdSize 74 m s at g
 rcases g with ⟨rfl,f⟩|⟨rfl,f⟩
 · subst N;exact .inr (.inr (.inr ⟨s,by omega,by omega,by omega,gs⟩))
 omega

theorem shortList {s N : Nat} {rich : Bool}
 (p : spectralOrder rich (s+4) N)
 (low : N<price (s+4)+7*2^(s+4)) :
 ∃ M, 8≤M ∧ M<56 ∧ ShortList M ∧ price (s+4)+2*(M*2^s)≤N := by
 obtain ⟨M,b,v,q,z⟩ := localObstruction p low
 exact ⟨M,b,v,narrowQuiet q (by omega),z⟩

theorem exactOfExclusion (h : ¬ShortList 55) (s : Nat) (rich : Bool) :
 let N := price (s+4)+7*2^(s+4)
 spectralOrder rich (s+4) N ∧ ∀ m, spectralOrder rich (s+4) m → N≤m :=
 exactIf (fun q => h (narrowQuiet q (by decide))) s rich

/-- A candidate below 1.5 times the current excess lower bound, even
at round two, forces a reduced input of exactly twenty vertices. -/
theorem twentyNecessary {s N : Nat} {rich : Bool}
 (p : spectralOrder rich (s+2) N)
 (low : N<price (s+2)+3*2^(s+1)) :
 ∃ m, 2≤m ∧ m≤4 ∧ Reduced 0 20 m := by
 apply Classical.byContradiction
 intro bad
 have h : Excludes 0 3 := by
   intro M q
   apply Nat.le_of_not_gt
   intro v
   obtain ⟨J,m,z,y,c⟩ := reduced q (by change M≤18;omega)
   change 18+2≤J at z
   change J≤18+M at y
   have e : J=20 := by omega
   subst J
   have width := firstWidth c (by decide)
   have two : 2≤m := by
     obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,f,_⟩ := c
     exact f
   exact bad ⟨m,two,by omega,c⟩
 have u : spectralOrder rich (0+s+2) N := by rwa [Nat.zero_add]
 have a := spectralTransfer h (by decide) u
 rw [Nat.zero_add] at a
 rw [Nat.pow_succ] at low
 omega

#print axioms reduced
#print axioms twentyNecessary
#print axioms reducedStep
#print axioms shortList
#print axioms exactOfExclusion
end
end Distance.Tree
