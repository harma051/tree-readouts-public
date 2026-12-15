import Budget
namespace Distance.Tree
open Classical
noncomputable section
variable {V W A B : Type} {T : Tree V} {U : Tree W} {f : V → A} {g : W → A}
 {l : List V} {r : List W} {d k : Nat}

def onlyKid (S : Tree V) (x) := (S.kids x).headD x

theorem kidOne (S : Tree V) {x} (h : (S.kids x).length=1) :
 S.kids x=[S.onlyKid x] := by
 obtain ⟨y,w⟩ := List.length_eq_one_iff.mp h
 rw [onlyKid,w]; rfl

theorem downOne (S : Tree V) (f : V → A) {l : List V}
 (h : ∀ x∈l, (S.kids x).length=1) :
 (l.map S.onlyKid).flatMap (S.parcel f)=l.flatMap (S.belowRows f) := by
 induction l with
 | nil => rfl
 | cons x l ih =>
   rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih (fun z i => h _ (List.mem_cons_of_mem _ i))]
   congr 1
   rw [belowRows,S.kidOne (h _ List.mem_cons_self),List.flatMap_singleton]

theorem oneBand (S : Tree V) {l} (b : S.band l k)
 (h : ∀ x∈l, (S.kids x).length=1) : S.band (l.map S.onlyKid) (k+1) := by
 intro y i
 obtain ⟨x,j,rfl⟩ := List.mem_map.mp i
 exact S.kidsBand (b _ j) _ (by rw [S.kidOne (h _ j)]; simp)

/-- The unary case needs one more descent. The common child is
    charged here, and at least one further common entry below it. -/
theorem boundedCost (frame : Frame T U f g) (wide : Bool) (pos : 4≤d)
 (cap : ∀ v, T.deg v≤slots wide+1) (global : (T.nodes.map f).Perm (U.nodes.map g))
 (hl : T.band l k) (hr : U.band r k)
 (lo : (l.flatMap (T.parcel f)).Perm (r.flatMap (U.parcel g)))
 (len : l.length=r.length) (many : 2≤l.length)
 (eq : ∀ x∈l, ∀ y∈r, f x=g y)
 (far : ∀ x∈l, ∀ y∈r, Gap d (T.parcel f x) (U.parcel g y)) :
 4*d+(if wide then 4 else 6) ≤ (l.flatMap (T.parcel f)).length := by
 rcases trimPool frame wide pos cap global hl hr lo len many eq far with z|⟨rfl,a,b,c,p⟩
 · exact z
 have small (x) : T.deg x≤slots true+1 := Nat.le_trans (cap x) (by decide)
 have q := trimPool frame true pos small global (T.oneBand hl a) (U.oneBand hr b)
   (by rw [T.downOne f a,U.downOne g b]; exact p)
   (by simpa only [List.length_map]) (by simpa only [List.length_map]) (by
     intro v i w j
     obtain ⟨x,u,rfl⟩ := List.mem_map.mp i
     obtain ⟨y,z,rfl⟩ := List.mem_map.mp j
     have h := c _ u _ z
     rw [frontRow,frontRow,T.kidOne (a _ u),U.kidOne (b _ z),
       List.map_singleton,List.map_singleton] at h
     exact List.mem_singleton.mp (h.mem_iff.mp List.mem_cons_self)) (by
     intro v i w j
     obtain ⟨x,u,rfl⟩ := List.mem_map.mp i
     obtain ⟨y,z,rfl⟩ := List.mem_map.mp j
     have h := (far _ u _ z).change (T.rootFirst _ _) (U.rootFirst _ _)
     rw [eq _ u _ z,belowRows,belowRows,T.kidOne (a _ u),U.kidOne (b _ z),
       List.flatMap_singleton,List.flatMap_singleton] at h
     exact h.strip)
 have h := q.resolve_right (fun w => Bool.noConfusion w.1)
 rw [T.downOne f a] at h
 rw [(T.frontFirst f l).length_eq,List.length_append,List.length_map]
 simp only [if_true,Bool.false_eq_true,if_false] at h ⊢
 omega

theorem quotaMin (wide : Bool) (n) : 4≤quota wide n := by
 induction n with
 | zero => exact Nat.le_refl _
 | succ n ih => rw [quota]; omega

#print axioms boundedCost
end
end Distance.Tree
