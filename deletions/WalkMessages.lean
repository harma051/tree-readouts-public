import Detection
namespace Distance.GF
open Series Tree
noncomputable section

open Classical Piece
variable {V : Type} {T : Tree V} {x y : V} {d : Nat}

def addAll (l : List V) (f : V → Seq) : Seq := fun i => total l (fun v => f v i)

theorem addPerm {l r : List V} (p : l.Perm r) (f : V → Seq) : addAll l f=addAll r f :=
 funext fun _ => permSum (p.map _)

theorem sumCons (x : V) (l) (f : V → Seq) : addAll (x::l) f=f x ⊞ addAll l f := rfl
theorem sumOne (x : V) (f : V → Seq) : addAll [x] f=f x := by funext i;simp [addAll,total]

theorem sumAppend (l r : List V) (f : V → Seq) :
 addAll (l++r) f=addAll l f ⊞ addAll r f := by
 induction l with
 | nil => funext i;simp [addAll,total,plus]
 | cons x l h =>
   rw [List.cons_append,sumCons,sumCons,h]
   funext i;simp [atPlus,Int.add_assoc]

theorem sumFlat {W : Type} (l : List V) (g : V → List W) (f : W → Seq) :
 addAll (l.flatMap g) f=addAll l (fun v => addAll (g v) f) := by
 induction l with
 | nil => rfl
 | cons x l h => rw [List.flatMap_cons,sumAppend,h,sumCons]

def state (T : Tree V) (d x) := eval d (T.twig d x)
def parts (T : Tree V) (d : Nat) (l : List V) := forest d (l.map (T.twig d))

theorem stateRoof (T : Tree V) (d x) :
 state T (d+1) x=roof (parts T d (T.kids x)) := by rw [state,twig,evalBag];rfl

def near (T : Tree V) (x : V) := T.nodes.filter fun y => decide (T.d x y=1)

theorem neighbors (a : T.d x y=1) (h : T.ecc y≤T.ecc x) :
 (near T x).Perm (y::T.kids x) := by
 apply byMem (List.Nodup.sublist List.filter_sublist T.once)
 · apply List.nodup_cons.mpr
   exact ⟨fun e => by have := (T.kid.mp e).2;omega,T.distinct x (fun i => i=1)⟩
 intro v
 simp only [near,List.mem_filter,T.all,true_and,decide_eq_true_eq,List.mem_cons,T.kid]
 constructor
 · intro g
   by_cases w : T.ecc v≤T.ecc x
   · exact .inl (T.downhill x v y g a w h)
   · have := T.lip x v;exact .inr ⟨g,by omega⟩
 · rintro (rfl|b)
   · exact a
   · exact b.1

theorem lone (p : T.top x) (q : ∀ v,T.top v → v=x) : (near T x).Perm (T.kids x) := by
 apply byMem (List.Nodup.sublist List.filter_sublist T.once) (T.distinct x (fun i => i=1))
 intro v
 change v∈near T x ↔ v∈T.kids x
 simp only [near,List.mem_filter,T.all,true_and,decide_eq_true_eq,T.kid]
 refine ⟨fun g => ⟨g,?_⟩,fun h => h.1⟩
 have u : T.ecc x≠T.ecc v := by
   intro h
   have := (T.zero x v).mpr (q v (fun z => by rw [←h];exact p z)).symm
   omega
 have := T.lip x v
 have := p v
 omega

theorem walkSeries (T : Tree V) (b x) :
 T.walks b x=(if b=x then one else nil) ⊞ t ⊠ addAll (near T x) (T.walks b) := by
 rw [tick]
 funext k
 cases k with
 | zero =>
   simp only [walks,atPlus,later,T.zero]
   split <;> rfl
 | succ k =>
   have a (l : List V) : total l (fun v => T.adj x v*T.walks b v k)=
       total (l.filter fun v => decide (T.d x v=1)) (fun v => T.walks b v k) := by
     induction l with
     | nil => rfl
     | cons v l ih =>
       unfold total at *
       by_cases e : T.d x v=1 <;> simp [adj,List.filter_cons,e] <;> exact ih
   unfold total at a
   rw [walks,a,atPlus,later]
   split <;> simp [one,nil,addAll,near,total]

theorem kidsSum (T : Tree V) (l : List V) (A : Seq) (g : V → Seq)
 (h : ∀ v∈l, g v=(state T d v).r ⊠ A) :
 addAll l g=(parts T d l).r ⊠ A := by
 induction l with
 | nil => exact (mn _).symm
 | cons x l ih =>
   rw [sumCons,h _ List.mem_cons_self,ih (fun _ i => h _ (List.mem_cons_of_mem _ i))]
   exact (mp ..).symm

theorem rearrange (r a s : Seq) (h : r=s ⊞ z ⊠ a ⊠ r) : r=inv (den a) ⊠ s := by
 apply cancel _ _ _ (denU a)
 rw [clear (denU _),den,ms,mo]
 have k (i) := congrFun h i
 funext i
 have u := k i
 rw [atPlus] at u
 rw [atSub];omega

theorem message (T : Tree V) {b : V} (e : T.ecc b≤T.ecc x) (small : T.size x≤d)
 {l : List V} (p : (near T x).Perm (l++T.kids x)) :
 T.walks b x=(state T d x).r ⊠ ((if b=x then one else nil) ⊞ t ⊠ addAll l (T.walks b)) := by
 induction d generalizing x l with
 | zero => have := T.trimToneLen (full:=true) 0 x;omega
 | succ d ih =>
   have s := kidsSum (d:=d) T (T.kids x) (t ⊠ T.walks b x) (T.walks b) (by
     intro v i
     obtain ⟨a,w⟩ := T.kid.mp i
     have g : b≠v := by intro u;subst b;omega
     have u := ih (x:=v) (by omega) (by have := T.smaller i;omega)
       (l:=[x]) (neighbors ((T.sym v x).trans a) (by omega))
     rw [if_neg g,sumOne,show ∀ r, nil ⊞ r=r by intro r;funext j;simp [nil,plus]] at u
     exact u)
   rw [stateRoof]
   apply rearrange
   conv => lhs; rw [walkSeries,addPerm p,sumAppend,s]
   rw [z]
   gf_ring
end
end Distance.GF
