import BranchTraces
namespace Distance.GF
open Series Tree
noncomputable section

open Piece Classical
variable {n : Nat} {l r : List (Shape n)}

def mulAll (n : Nat) (l : List (Shape n)) :=
 l.foldr (fun x u => (eval n x).r ⊠ u) one

theorem permMul (p : l.Perm r) : mulAll n l=mulAll n r := by
 induction p with
 | nil => rfl
 | cons a _ h => exact congrArg (conv (eval _ a).r) h
 | swap a b l => exact ml _ _ _
 | trans _ _ h g => exact h.trans g

def finish (n : Nat) (l : List (Shape n)) :=
 if l.length=2 then (forest n l).f ⊟ loss (den (mulAll n l)) else (forest n l).f

theorem finishPerm (p : l.Perm r) : finish n l=finish n r := by
 rw [finish,p.length_eq,forestPerm p,permMul p];rfl

theorem finishPair (x y : Shape n) :
 finish n [x,y]=edge (eval n x) (eval n y) := by
 rw [finish,if_pos (by simp),duo,mulAll,List.foldr_cons,List.foldr_cons,List.foldr_nil,om]
 rfl

theorem expand {K M N : Nat} {a b : Seq} (h : Found K M a b) (le : M≤N) : Found K N a b := by
 obtain ⟨j,g,w,e,u⟩ := h
 exact ⟨j,by unfold Window at *;omega,w,e,u⟩

theorem finishGap {K M} (h : Swap n K M l r) : Found K M (finish n l) (finish n r) := by
 have safe (a : l.length≠2) (b : r.length≠2) : Found K M (finish n l) (finish n r) := by
   rw [finish,finish,if_neg a,if_neg b]
   exact seenGap (see h)
 cases h with
 | first s u g =>
   cases s with
   | cons =>
     rcases g with ⟨a,b⟩|⟨a,b⟩ <;> apply safe <;> simp [a.length_eq,b.length_eq]
   | nil =>
    rcases g with ⟨a,b⟩|⟨a,b⟩ <;> rw [finishPerm a,finishPerm b,List.nil_append,List.nil_append,finishPair,finishPair]
    · exact expand (edgeGap (firstFour _ u)) (Nat.zero_le _)
    · exact expand (flipFound (edgeGap (firstFour _ u))) (Nat.zero_le _)
 | pair s g lim a b =>
   cases s with
   | nil => rw [finishPerm a,finishPerm b,List.nil_append,List.nil_append,finishPair,finishPair]
            exact expand (edgeGap (seeFour g)) lim
   | cons => apply safe <;> simp [a.length_eq,b.length_eq]
 | under s g lim a b =>
   by_cases t : s.length=1
   · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp t
     rw [finishPerm a,finishPerm b,finishPair,finishPair,evalBag,evalBag]
     exact extraEdge _ (seenRaise lim (see g))
   apply safe <;> simp [a.length_eq,b.length_eq,t]

variable {V : Type} {T : Tree V} {x y : V}

theorem endReturn (e : T.d x y=1) (u : T.ecc y≤T.ecc x) (s : T.size x≤n) :
 T.walks x x=(state T n x).r ⊠ (one ⊞ t ⊠ T.walks x y) ∧
 T.walks x y=(state T n x).r ⊠ (t ⊠ T.walks y y) := by
 have g := neighbors e u
 have p := message T (b:=x) (Nat.le_refl _) s (l:=[y]) g
 have q := message T (b:=y) u s (l:=[y]) g
 have ne : y≠x := fun a => by have := (T.zero x y).mpr a.symm;omega
 rw [if_pos rfl,sumOne] at p
 rw [if_neg ne,sumOne,show ∀ r,nil ⊞ r=r by intro r;funext i;simp [plus,nil]] at q
 exact ⟨p,(funext (T.reverseWalk x y)).trans q⟩

theorem doubleTrace (h : T.top x) (g : T.top y) (e : T.d x y=1)
 (deep : T.nodes.length≤n) :
 T.trace=edge (state T n x) (state T n y) := by
 have a := Nat.le_trans (T.sizeBound x) deep
 have b := Nat.le_trans (T.sizeBound y) deep
 have f := (T.sym y x).trans e
 have u := endReturn e (g x) a
 have v := endReturn f (h y) b
 have w := v.1
 rw [show T.walks y x=T.walks x y from funext (T.reverseWalk y x)] at w
 have key : one ⊞ t ⊠ T.walks x y=inv (den ((state T n x).r ⊠ (state T n y).r)) := by
   rw [←om (inv _)]
   apply rearrange
   conv => lhs;rw [u.2,w]
   rw [z]
   gf_ring
 have roots := (allRoots h rfl).symm.trans ((bothCenters h g e).flatMap_right T.sub)
 rw [List.flatMap_cons,List.flatMap_singleton] at roots
 change addAll T.nodes (fun i => T.walks i i)=_
 rw [addPerm roots,sumAppend]
 change localSum T x ⊞ localSum T y=_
 rw [localRule T a _ (diagonal e (g x) a),localRule T b _ (diagonal f (h y) b),w,u.1]
 exact centerJoin _ _ _ key

theorem fullTrace (h : T.top x) (deep : T.nodes.length≤n) :
 T.trace=finish n ((T.row (T.ecc x)).map (T.twig n)) := by
 by_cases uniq : ∀ v,T.top v → v=x
 · have s := Nat.le_trans (T.sizeBound x) deep
   have p := message T (b:=x) (Nat.le_refl _) s (l:=[]) (lone h uniq)
   change T.walks x x=(state T n x).r ⊠ ((if x=x then one else nil) ⊞ t ⊠ nil) at p
   rw [if_pos rfl,nm,show one ⊞ nil=one by funext i;simp [plus,nil],om] at p
   have g := localRule T s nil (by rw [nm];funext i;simp [atPlus,p,nil])
   rw [nm,localSum,centerSub h uniq] at g
   rw [singleRow h uniq,List.map_singleton,finish,if_neg (by simp),single]
   exact g.trans (by funext i;simp [atPlus,state,nil])
 obtain ⟨y,b⟩ := Classical.not_forall.mp uniq
 obtain ⟨u,v⟩ := Classical.not_imp.mp b
 have e := T.centers h u (Ne.symm v)
 rw [finishPerm ((bothCenters h u e).map _),List.map_cons,List.map_singleton,finishPair]
 exact doubleTrace h u e deep

#print axioms fullTrace
#print axioms finishGap
end
end Distance.GF
