import WalkMessages
namespace Distance.GF
open Series Tree
noncomputable section

def weight (r : Seq) := r ⊞ E r

theorem invE (a : Seq) (u : UnitAt a) : E (inv a)=nil ⊟ (E a ⊠ inv a ⊠ inv a) := by
 apply cancel _ _ _ u
 have h := congrArg E (mulInv a u)
 rw [em,eo] at h
 rw [sm,nm,mc a (_ ⊠ _),ma _ (inv a),mc (inv a) a,mulInv a u,om]
 funext i
 have e := congrFun h i
 rw [atPlus] at e
 rw [atSub]
 unfold nil at *
 omega

theorem mainId (a : Seq) :
 inv (den a) ⊠ (one ⊞ z ⊠ weight a)=one ⊟ loss (den a) := by
 have g : one ⊞ z ⊠ weight a=den a ⊟ E (den a) := by
   unfold den weight; rw [es,em]; gf_ring
 rw [g,sm,mc _ (den a),mulInv _ (denU a),mc]
 rfl

theorem weightId (a : Seq) :
 weight (inv (den a))=inv (den a) ⊠ inv (den a) ⊠ (one ⊞ z ⊠ weight a) := by
 rw [ma,mainId,weight,invE _ (denU a),loss]
 gf_ring

theorem attach (a : State) (s x : Seq)
 (h : x=(roof a).r ⊞ z ⊠ (roof a).r ⊠ (roof a).r ⊠ s) :
 x ⊞ (a.f ⊞ z ⊠ weight a.r ⊠ x)=(roof a).f ⊞ z ⊠ weight (roof a).r ⊠ s := by
 rw [h]
 simp only [roof]
 rw [weightId,show a.f ⊞ one ⊟ loss (den a.r)=a.f ⊞ (one ⊟ loss (den a.r))
   by funext i;simp only [atPlus,atSub];omega,←mainId]
 gf_ring

theorem centerJoin (a b : State) (u : Seq) (g : u=inv (den (a.r ⊠ b.r))) :
 (a.f ⊞ z ⊠ weight a.r ⊠ (b.r ⊠ u)) ⊞
 (b.f ⊞ z ⊠ weight b.r ⊠ (a.r ⊠ u))=edge a b := by
 rw [g,edge,loss,show E (den (a.r ⊠ b.r))=nil ⊟
   (z ⊠ weight a.r ⊠ b.r ⊞ z ⊠ weight b.r ⊠ a.r)
    by unfold den weight;rw [es,em,em];gf_ring]
 gf_ring

variable {V : Type} {T : Tree V} {x y : V} {d : Nat}

theorem diagonal (h : T.d x y=1) (u : T.ecc y≤T.ecc x) (small : T.size x≤d) :
 T.walks x x=(state T d x).r ⊞ z ⊠ (state T d x).r ⊠ (state T d x).r ⊠ T.walks y y := by
 have g := neighbors h u
 have p := message T (b:=x) (Nat.le_refl _) small (l:=[y]) g
 have q := message T (b:=y) u small (l:=[y]) g
 have ne : y≠x := fun e => by have := (T.zero x y).mpr e.symm;omega
 rw [if_pos rfl,sumOne,show T.walks x y=T.walks y x from funext (T.reverseWalk x y),q,
   sumOne,if_neg ne] at p
 rw [p,z];gf_ring

def localSum (T : Tree V) (x : V) := addAll (T.sub x) (fun y => T.walks y y)

theorem aggregate (T : Tree V) (l : List V) (s : Seq)
 (h : ∀ v∈l, localSum T v=(state T d v).f ⊞ z ⊠ weight (state T d v).r ⊠ s) :
 addAll l (localSum T)=(parts T d l).f ⊞ z ⊠ weight (parts T d l).r ⊠ s := by
 induction l with
 | nil =>
   change nil=nil ⊞ z ⊠ weight nil ⊠ s
   have e : weight nil=nil := by funext i;simp [weight,nil,plus,E]
   rw [e,nm,mn];rfl
 | cons v l ih =>
   rw [sumCons,h _ List.mem_cons_self,ih (fun _ i => h _ (List.mem_cons_of_mem _ i))]
   rw [show parts T d (v::l)=join (state T d v) (parts T d l) from rfl]
   simp only [join,weight];gf_ring

theorem localRule (T : Tree V) (small : T.size x≤d) (s : Seq)
 (h : T.walks x x=(state T d x).r ⊞ z ⊠ (state T d x).r ⊠ (state T d x).r ⊠ s) :
 localSum T x=(state T d x).f ⊞ z ⊠ weight (state T d x).r ⊠ s := by
 induction d generalizing x s with
 | zero => have := T.trimToneLen (full:=true) 0 x;omega
 | succ d ih =>
   have a := aggregate (d:=d) T (T.kids x) (T.walks x x) (by
     intro v i
     have k : T.size v≤d := by have := T.smaller i;omega
     obtain ⟨u,e⟩ := T.kid.mp i
     exact ih k _ (diagonal ((T.sym v x).trans u) (by omega) k))
   rw [stateRoof] at h ⊢
   rw [localSum,addPerm (T.allBelow x),sumCons,sumFlat]
   exact (congrArg (plus (T.walks x x)) a).trans (attach _ _ _ h)
#print axioms localRule
end
end Distance.GF
