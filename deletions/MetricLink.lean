import PathMetric
import AllWalks
import Depth
namespace Deletion.Play
open Tree

def points : (t : Tree) → List (Pos t)
 | nil => []
 | node a b => none :: ((points a).map (fun p => some (.inl p)) ++
                         (points b).map (fun p => some (.inr p)))

theorem exhaustive (t) (p : Pos t) : p∈points t := by
 induction t with
 | nil => exact nomatch p
 | node a b l r =>
   rcases p with _|(_|_) <;> simp [points,Pos,l,r]

theorem noDup (t) : (points t).Nodup := by
 induction t with
 | nil => simp [points]
 | node a b l r =>
   rw [points,List.nodup_cons]
   refine ⟨by simp [Pos],List.pairwise_append.mpr ⟨?_,?_,?_⟩⟩
   · exact List.Pairwise.map _ (by simp [Pos]) l
   · exact List.Pairwise.map _ (by simp [Pos]) r
   · intro i u j v
     obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
     obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
     simp [Pos]

def space (t) : Distance.Tree (Pos t) where
 nodes := points t
 once := noDup t
 all := exhaustive t
 d := dist t
 zero := distZero t
 sym := symmetric t
 tri := triangle t
 step := goes t
 split := treeLaw t

theorem orderEq (t) : (space t).nodes.length=vertices t := by
 change (points t).length=_
 induction t <;> simp_all [points,vertices]

theorem totalEq (t) (f : Pos t → Int) : total t f=((points t).map f).sum := by
 have add (l r : List Int) : (l++r).sum=l.sum+r.sum := by
   induction l <;> simp_all [Int.add_assoc]
 induction t with
 | nil => rfl
 | node a b l r =>
   simp only [points,List.map_cons,List.map_append,List.map_map,List.sum_cons,add,total,l,r,
     Function.comp_def,Int.add_assoc]

theorem emptyValue (x i) (p) :
 value x (tick x (flat 0 x) i) p=if ht x p=0 then i else 0 := by
 cases x with
 | nil => exact nomatch p
 | node a b =>
   rcases p with _|(_|_) <;> simp [value,tick,flat,tickZero,rootZero,flatValue,ht]

theorem rootBasis (x p) :
 root x (basis x p)=if ht x p=0 then 1 else 0 := by
 cases x with
 | nil => exact nomatch p
 | node a b => rcases p with _|(_|_) <;> simp [basis,nodeRoot,ht]

theorem firstEntry (x p q) : walk x p q 1 = (space x).adj p q := by
 rw [walkEntry]
 change value x (tick x (basis x p) 0) q=if dist x p q=1 then 1 else 0
 induction x with
 | nil => exact nomatch p
 | node a b l r =>
   rcases p with _|(_|_) <;> rcases q with _|(_|_) <;>
     simp [value,dist,basis,tick,rootBasis,rootZero,flat,emptyValue,ht,l,r]

theorem initialEntry (x p q) : walk x p q 0 = (space x).walks p q 0 := by
 rw [walkEntry,Distance.Tree.walks]
 change value x (basis x p) q=if dist x p q=0 then 1 else 0
 induction x with
 | nil => exact nomatch p
 | node a b l r =>
   rcases p with _|(_|_) <;> rcases q with _|(_|_) <;>
     simp [value,dist,basis,flatValue,l,r]

theorem sameWalk (t p q) : walk t p q=(space t).walks p q := by
 funext k
 induction k generalizing q with
 | zero => exact initialEntry _ _ _
 | succ k ih =>
   rw [walkEntry,Distance.Tree.walks]
   have h := action t (act t (basis t p) k) 1 q
   rw [totalEq] at h
   simp only [firstEntry,←walkEntry,ih] at h
   exact h

end Deletion.Play
