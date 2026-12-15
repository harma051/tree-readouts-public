import ReturnParity
namespace Distance.Tree
open Classical GF Piece
noncomputable section

/-- Two forests cut from one ambient tree. Size counts the vertices on one side.
The depth d is sufficient to see every component all the way to its leaves. -/
def Quiet (n M : Nat) :=
 ∃ (V : Type) (T : Tree V) (k d : Nat) (a b : List V),
   Shift T T n k a b ∧ (T.woods true n a).length≤d ∧
   (T.woods true n a).length≤price (n+1)+M ∧ (GF.parts T d a).r=(GF.parts T d b).r

variable {n d E M : Nat}

def ReturnMatch (a b c e : State) :=
 a.f ⊞ b.f=c.f ⊞ e.f ∧ ((a.r=c.r ∧ b.r=e.r) ∨ (a.r=e.r ∧ b.r=c.r))

theorem ReturnMatch.wrap {a b c e : State} (s : State) (p : ReturnMatch a b c e) :
 ReturnMatch (roof (join a s)) (roof (join b s)) (roof (join c s)) (roof (join e s)) := by
 obtain ⟨h,⟨u,v⟩|⟨u,v⟩⟩ := p
 · refine ⟨?_,.inl (by simp [roof,join,u,v])⟩
   funext i
   have t := congrFun h i
   simp only [roof,join,u,v,atPlus,atSub] at *
   omega
 · refine ⟨?_,.inr (by simp [roof,join,u,v])⟩
   funext i
   have t := congrFun h i
   simp only [roof,join,u,v,atPlus,atSub] at *
   omega

theorem Block.test {a b c e : Shape d} (h : Block n d E a b c e)
 (small : E≤2*M+1) :
 (Quiet n M ∧ ReturnMatch (GF.eval d a) (GF.eval d b) (GF.eval d c) (GF.eval d e)) ∨
 ∃ B, Four 1 B (GF.eval d a) (GF.eval d b) (GF.eval d c) (GF.eval d e) := by
 induction h with
 | @cross V T d m k a b c e x y u v lim =>
   simp only [evalBag,forestAdd]
   let A := GF.parts T d a
   let B := GF.parts T d b
   let C := GF.parts T d c
   let D := GF.parts T d e
   change (Quiet n M ∧ ReturnMatch (roof (join A C)) (roof (join B D))
     (roof (join A D)) (roof (join B C))) ∨ _
   by_cases f : A.r=B.r
   · left
     refine ⟨⟨V,T,k,d,a,b,x,u,by omega,f⟩,?_,.inr (by simp [roof,join,f])⟩
     funext i
     simp only [roof,join,f,atPlus,atSub]
     omega
   by_cases g : C.r=D.r
   · left
     refine ⟨⟨V,T,k,d,c,e,y,v,by omega,g⟩,?_,.inl (by simp [roof,join,g])⟩
     funext i
     simp only [roof,join,g,atPlus,atSub]
     omega
   exact .inr (rawFour (evenParts T d a) (evenParts T d b) (evenParts T d c) (evenParts T d e) f g)
 | wrap s _ g p =>
   simp only [evalBag,forestCons]
   rcases p (by omega) with ⟨q,a⟩|⟨B,r⟩
   · exact .inl ⟨q,a.wrap _⟩
   exact .inr ⟨B+1,wrapFour _ r (by omega)⟩
 | left _ p =>
   rcases p small with ⟨q,t,⟨u,v⟩|⟨u,v⟩⟩|⟨B,r⟩
   · exact .inl ⟨q,by rw [←t];funext i;exact Int.add_comm _ _,.inr ⟨v,u⟩⟩
   · exact .inl ⟨q,by rw [←t];funext i;exact Int.add_comm _ _,.inl ⟨v,u⟩⟩
   exact .inr ⟨B,fourLeft r⟩
 | right _ p =>
   rcases p small with ⟨q,t,⟨u,v⟩|⟨u,v⟩⟩|⟨B,r⟩
   · exact .inl ⟨q,by rw [t];funext i;exact Int.add_comm _ _,.inr ⟨u,v⟩⟩
   · exact .inl ⟨q,by rw [t];funext i;exact Int.add_comm _ _,.inl ⟨u,v⟩⟩
   exact .inr ⟨B,fourRight r⟩

def signals (d : Nat) (a : List (Shape d)) := a.map (fun x => (GF.eval d x).r)

theorem alignedEqual {a b c e : State} (p : ReturnMatch a b c e) :
 join a b=join c e ∧ [a.r,b.r].Perm [c.r,e.r] := by
 obtain ⟨h,⟨u,v⟩|⟨u,v⟩⟩ := p
 · simp [join,h,u,v]
 rw [u,v]
 refine ⟨?_,List.Perm.swap _ _ _⟩
 have eq : e.r ⊞ c.r=c.r ⊞ e.r := by funext i;exact Int.add_comm _ _
 simp [join,h,u,v,eq]

theorem LayerForm.test {a b : List (Shape d)} (h : LayerForm n d E a b)
 (small : E≤2*M+1) :
 (Quiet n M ∧ GF.forest d a=GF.forest d b ∧ (signals d a).Perm (signals d b)) ∨
 (∃ B, Seen 1 B (GF.forest d a) (GF.forest d b)) ∧
 (∃ B, Found 1 B (finish d a) (finish d b)) := by
 induction h with
 | pair s g u a b =>
   rw [forestPerm a,forestPerm b,forestAdd,forestAdd,duo,duo,finishPerm a,finishPerm b]
   rcases g.test (M:=M) (by omega) with ⟨q,v⟩|⟨B,r⟩
   · obtain ⟨t,f⟩ := alignedEqual v
     refine .inl ⟨q,by rw [t],(a.map _).trans (List.Perm.trans ?_ (b.map _).symm)⟩
     rw [List.map_append,List.map_append]
     exact f.append_left _
   have p := seenPad (GF.forest _ s) (seenPair (Nat.le_refl _) r)
   refine .inr ⟨⟨B,p⟩,B,?_⟩
   cases s with
   | nil => rw [List.nil_append,List.nil_append,finishPair,finishPair];exact edgeGap r
   | cons =>
     simp only [finish,List.length_append,List.length_cons,List.length_nil,
       show ∀ x, x+1+(0+1+1)≠2 from by intro;omega,if_false,forestAdd,duo]
     exact seenGap p
 | under s _ g a b p =>
   rw [forestPerm a,forestPerm b,forestCons,forestCons,evalBag,evalBag,finishPerm a,finishPerm b]
   rcases p (by omega) with ⟨q,v,_⟩|⟨⟨B,r⟩,_⟩
   · refine .inl ⟨q,by rw [v],(a.map _).trans (List.Perm.trans ?_ (b.map _).symm)⟩
     simp only [List.map_cons,evalBag,v]
     exact .refl _
   have w := seenRaise (Nat.le_refl (B+1)) r
   have x := seenPad (GF.forest _ s) w
   rw [jc,jc (roof _)]
   refine .inr ⟨⟨B+1,x⟩,B+1,?_⟩
   by_cases t : s.length=1
   · obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp t
     rw [finishPair,finishPair,evalBag,evalBag]
     exact extraEdge _ w
   simp only [finish,List.length_cons,show s.length+1≠2 by omega,if_false,forestCons,evalBag]
   rw [jc,jc (roof _)]
   exact seenGap x

theorem shiftForm {V W : Type} {T : Tree V} {U : Tree W} {l r k}
 (h : Shift T U (n+1) k l r)
 (small : (T.woods true (n+1) l).length < price (n+2)+price (n+1)/2+1)
 (d : Nat) (depth : (T.woods true (n+1) l).length≤d) :
 LayerForm n d ((T.woods true (n+1) l).length-price (n+2))
   (l.map (T.twig d)) (r.map (U.twig d)) := by
 induction d generalizing l r k with
 | zero => have := h.pay; rw [price] at this;omega
 | succ d step =>
   by_cases bal : (l.map (T.pouch (n+1))).Perm (r.map (U.pouch (n+1)))
   · obtain ⟨x,z,s,t,p,q,m,big,g⟩ := h.deep bal
     have size : T.size x+(T.woods true (n+1) s).length=(T.woods true (n+1) l).length := by
       rw [woods,woods,(p.flatMap_right _).length_eq,List.flatMap_cons,List.length_append,T.bundleLen]
     have := T.trimToneLen (full:=true) (n+1) x
     have a := step g (by omega) (by omega)
     have same := mapped m (T.twig (d+1)) (U.twig (d+1)) (fun _ i _ j f =>
       shortTwig (h.step _ (p.mem_iff.mpr (List.mem_cons_of_mem _ i)) _
         (q.mem_iff.mpr (List.mem_cons_of_mem _ j)) f)
         (by have := T.insideCost i (n+1); have := slackStep n;rw [price] at big small ⊢;omega) _)
     change price (n+2)<_ at big
     apply LayerForm.under _ a (by omega)
     · simpa only [List.map_cons,twig] using p.map (T.twig (d+1))
     · apply (q.map _).trans
       rw [List.map_cons,twig]
       exact same.symm.cons _
   exact frameCore h.L h.R h.eq small bal _ depth

theorem quietStep (q : Quiet (n+1) E) (small : E≤price (n+1)/2) : Quiet n (E/2) := by
 obtain ⟨V,T,k,d,a,b,h,u,v,e⟩ := q
 apply Classical.byContradiction
 intro no
 change _ ≤ price (n+2)+E at v
 have m := shiftForm h (by omega) d u
 rcases m.test (M:=E/2) (by omega) with ⟨g,_⟩|⟨⟨_,i,j,c,_,p,_,_,hit,_⟩,_⟩
 · exact no g
 exact p (by rw [←hit.2,atSub];exact Int.sub_eq_zero.mpr (congrFun e i))


theorem sameFinish {l r : List (Shape d)}
 (h : GF.forest d l=GF.forest d r) (w : (signals d l).Perm (signals d r)) :
 finish d l=finish d r := by
 let product := fun (z : List Series.Seq) => z.foldr Series.conv GF.one
 have same {s t : List Series.Seq} (e : s.Perm t) : product s=product t := by
   induction e with
   | nil => rfl
   | cons a _ ih => exact congrArg (Series.conv a) ih
   | swap a b u => exact ml _ _ _
   | trans _ _ ih jh => exact ih.trans jh
 have key (s : List (Shape d)) : mulAll d s=product (signals d s) := by
   induction s with
   | nil => rfl
   | cons z u ih => exact congrArg (Series.conv (GF.eval d z).r) ih
 have eq : l.length=r.length := by simpa [signals] using w.length_eq
 rw [finish,finish,eq,h,key,key,same w]

def centerShapes {V : Type} (T : Tree V) (D : Nat) (x : V) :=
 (T.row (T.ecc x)).map (T.twig D)

/-- Cut the central edge if present. Within the wider range,
equality of the original trace, the cut trace, and the sum of
root return series are equivalent. In the equal case, the individual
root series match as a multiset and a smaller quiet input exists. -/
theorem centralTest {V W : Type} {T : Tree V} {U : Tree W}
 (c : T.Same U (n+2)) (ne : ¬T.Isomorphic U)
 (small : T.nodes.length≤price (n+2)+price (n+1)/2) :
 let D := T.nodes.length+U.nodes.length
 ∃ x y, T.top x ∧ U.top y ∧
   let L := centerShapes T D x
   let R := centerShapes U D y
   let a := GF.forest D L
   let b := GF.forest D R
   (T.trace=U.trace ∧ a=b ∧ (signals D L).Perm (signals D R) ∧
     Quiet n ((T.nodes.length-price (n+2))/2)) ∨
   (T.trace≠U.trace ∧ a.r≠b.r ∧ a.f≠b.f) := by
 have pos : T.nodes≠[] := by
   intro h
   exact ne (uniformBound (by rw [h,List.length_nil,price];omega) c)
 obtain ⟨v,_⟩ := List.exists_mem_of_ne_nil T.nodes pos
 obtain ⟨x,t,_⟩ := T.hasTop v
 have p := fullHistogram c
 obtain ⟨m,e⟩ := c
 have u := (respectsTop m (fun z => (e z).radius) _).mp t
 have d := (e x).radius
 let D := T.nodes.length+U.nodes.length
 have a : T.nodes.length≤D := by unfold D;omega
 have b : U.nodes.length≤D := by unfold D;omega

 have len : (T.woods true (n+1) (T.row (T.ecc x))).length=T.nodes.length := by
   rw [(topWoods (full:=true) t rfl (n+1)).length_eq,List.length_map]
 have g := wideFrame (T.rowBand _) (by rw [d];exact U.rowBand _)
   (((topWoods t rfl (n+1)).trans p).trans (topWoods u rfl _).symm)
   (by rw [len];omega) D (by rwa [len]) (fun h => ne (twigIso t u rfl rfl a h))
 refine ⟨x,m.f x,t,u,?_⟩
 rw [GF.fullTrace t a,GF.fullTrace u b]
 change (finish D (centerShapes T D x)=finish D (centerShapes U D (m.f x)) ∧ _) ∨ _
 rcases g.test (M:=(T.nodes.length-price (n+2))/2) (by rw [len];omega) with
   ⟨q,r,w⟩|⟨⟨_,i,j,_,_,v,o,_,f,h,_⟩,_,k,_,_,_,p⟩
 · left
   refine ⟨?_,r,w,q⟩
   exact sameFinish r w
 · exact .inr ⟨fun e => p (congrFun e k),fun e => v (by rw [←f.2,atSub];exact Int.sub_eq_zero.mpr (congrFun e i)),
     fun e => o (by rw [←h.2,atSub];exact Int.sub_eq_zero.mpr (congrFun e j))⟩

theorem spectralStep {rich : Bool} {N : Nat} (h : spectralOrder rich (n+2) N)
 (small : N≤price (n+2)+price (n+1)/2) : Quiet n ((N-price (n+2))/2) := by
 obtain ⟨V,W,T,U,size,_,tie,ne,walks⟩ := h
 have c := tieUniform tie
 rw [←size] at small ⊢
 obtain ⟨_,_,_,_,g⟩ := centralTest c ne small
 exact (g.resolve_right (fun v => v.1 (funext walks))).2.2.2

#print axioms quietStep
#print axioms centralTest
#print axioms spectralStep
end
end Distance.Tree
