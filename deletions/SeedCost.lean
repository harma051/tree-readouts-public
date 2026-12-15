import LiftRows
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W}
 {l : List V} {r : List W} {bi full : Bool} {k c : Nat}

/-- For full profiles we keep the exterior of the branches fixed. -/
def Exterior (T : Tree V) (U : Tree W) (full : Bool) (l : List V) (r : List W) :=
 ∀ x∈l, ∀ y∈r, (T.stripRows x).Perm (U.stripRows y) →
 full=true → (T.shell x).Perm (U.shell y)

def seeds (T : Tree V) (full : Bool) (x) := (T.sub x).map (T.seed full)

theorem forgetSeeds (T : Tree V) (full : Bool) (l : List V) :
 (l.flatMap (T.seeds full)).map Prod.fst=T.blockRows l := by
 induction l with
 | nil => rfl
 | cons a l ih =>
   rw [List.flatMap_cons,List.map_append,ih,seeds,List.map_map]
   rfl

theorem seedRoots (a : T.field bi k c l) (b : U.field bi k c r)
 (ext : T.Exterior U full l r)
 (lo : (l.flatMap (T.seeds full)).Perm (r.flatMap (U.seeds full)))
 (many : 2≤l.length)
 (no : ∀ x∈l, ∀ y∈r, ¬(T.seeds full x).Perm (U.seeds full y)) :
 (if l.length=2 ∧ (bi=false → ∀ x∈l, T.size x=9) then 18 else 19)≤(l.flatMap (T.seeds full)).length := by
 have p := lo.map Prod.fst
 rw [T.forgetSeeds,U.forgetSeeds] at p
 rw [←List.length_map (f:=Prod.fst),T.forgetSeeds]
 apply Nat.le_of_not_gt
 intro h
 refine (Nat.not_le_of_gt h) (billRoots a b p many ?_)
 intro x i y j q
 obtain ⟨s,w⟩ := extract i
 have u := (w.flatMap_right T.stripRows).length_eq
 rw [List.flatMap_cons,List.length_append,stripRows,List.length_map] at u
 unfold blockRows at h
 have small : T.size x<19 := by unfold size; split at h <;> omega
 exact no x i y j (liftStrip small ((a _ i).1.trans (b _ j).1.symm) (ext x i y j q) q)

theorem seedCost (a : T.field bi k c l) (b : U.field bi k c r)
 (ext : T.Exterior U full l r)
 (lo : (l.flatMap (T.seeds full)).Perm (r.flatMap (U.seeds full)))
 (many : 2≤l.length)
 (no : ∀ x∈l, ∀ y∈r, ¬(T.seeds full x).Perm (U.seeds full y)) :
 18≤(l.flatMap (T.seeds full)).length := by
 have h := seedRoots a b ext lo many no
 split at h <;> omega

end
end Distance.Tree
