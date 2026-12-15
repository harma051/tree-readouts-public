import ThinMass
import CappedRise
import Twenty
namespace Distance.Tree
open Classical Catalog
variable {V W : Type} {T : Tree V} {U : Tree W} {n : Nat}

theorem firstColor {x y} (e : T.Color U (n+1) x y) : T.Color U 1 x y := by
 induction n with
 | zero => exact e
 | succ n ih => exact ih e.1

theorem readCap (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (c : T.Same U (n+1)) (ne : ¬T.Isomorphic U) :
 (∀ w, U.deg w≤slots wide+1) ∧ 18≤T.nodes.length ∧ 18≤U.nodes.length := by
 obtain ⟨m,e⟩ := c
 have first : T.Same U 1 := ⟨m,fun v => firstColor (e v)⟩
 have low : 18≤T.nodes.length :=
   Nat.le_of_not_gt (fun h => ne (uniformBound (n:=0) h first))
 have len := (m.maps T.once U.once (by simp [T.all,U.all])).length_eq
 rw [List.length_map] at len
 refine ⟨fun w => ?_,low,by omega⟩
 have p := (firstColor (e (m.g w))).degree
 rw [m.right] at p
 rw [←p]; exact cap _

theorem interiorQuota (wide : Bool) (n) : interior wide (quota wide 1) n=quota wide (n+1) := by
 induction n with
 | zero => rfl
 | succ n ih => rw [interior,ih]; rfl

/-- All rounds after the first have the same exact thresholds as
    eccentricity initialization, even with the degree cap. -/
theorem sharpCappedUniform (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (small : T.nodes.length<quota wide (n+2)) (c : T.Same U (n+2)) : T.Isomorphic U := by
 apply Classical.byContradiction
 intro ne
 obtain ⟨other,big,big'⟩ := readCap wide cap c ne
 rw [←interiorQuota wide (n+1)] at small
 exact ne (uniformAt wide cap (quotaMin wide 1) (Nat.le_refl _)
   (capAt wide false cap other big big') small c)

/-- There is a first-round exception at degree three as well. -/
theorem subcubicTable (cap : ∀ v, T.deg v≤3) (small : T.nodes.length<20)
 (c : T.Same U 1) : T.Isomorphic U := by
 apply Classical.byContradiction
 intro ne
 obtain ⟨other,big,big'⟩ := readCap false cap c ne
 have inner : ChargeAt T U true 0 20 false := by
   intro k a l r hl hr ext lo many no
   exact Nat.le_trans (by decide : 20≤ticket false false)
     (capAt false false cap other big big' hl hr ext lo many no)
 have p := fullHistogram c
 have q : (T.nodes.map (T.tone true 1)).Perm (U.nodes.map (U.tone true 1)) := by
   apply Classical.byContradiction
   intro bad
   obtain ⟨f,h⟩ := toneJumpAt inner (capAt false true cap other big big') p bad
   have a := hitBound f (T.nodes.map (T.tone true (0+1)))
   rw [List.length_map] at a; omega
 exact ne (uniformBound (n:=1) (Nat.lt_trans small (by decide)) (fullMatch (Classical.choose c) q))

def uniformQuota (wide : Bool) (r : Nat) :=
 if r=1 then ticket wide true else quota wide r

theorem uniformDegrees (wide : Bool) (r N : Nat) (pos : 1≤r) :
 (∃ (V W : Type) (T : Tree V) (U : Tree W),
 T.nodes.length≤N ∧ U.nodes.length≤N ∧
 (∀ v, T.deg v≤slots wide+1) ∧ (∀ w, U.deg w≤slots wide+1) ∧
 T.Same U r ∧ ¬T.Isomorphic U) ↔ uniformQuota wide r≤N := by
 constructor
 · rintro ⟨V,W,T,U,h,_,cap,_,c,ne⟩
   apply Nat.le_trans _ h
   apply Nat.le_of_not_gt
   intro lt
   match r with
   | 0 => omega
   | 1 =>
     cases wide
     · exact ne (subcubicTable cap lt c)
     · exact ne (uniformBound (n:=0) lt c)
   | n+2 =>
     rw [uniformQuota,if_neg (by omega)] at lt
     exact ne (sharpCappedUniform wide cap lt c)
 · intro le
   match r with
   | 0 => omega
   | 1 =>
     cases wide
     · obtain ⟨a,b,t,u,_,_,c,_,ne⟩ := Examples.twenty
       exact ⟨_,_,_,_,a ▸ le,b ▸ le,t,u,c,ne⟩
     · obtain ⟨_,⟨a,b,_,_,c,_,ne⟩,_⟩ := Examples.twoPairs
       exact ⟨_,_,_,_,a ▸ le,b ▸ le,Examples.smallDegrees.1,Examples.smallDegrees.2,c,ne⟩
   | n+2 =>
     obtain ⟨V,W,T,U,a,b,t,u,_,c,ne⟩ := Piece.cappedWitness wide (n+2) (by omega)
     rw [uniformQuota,if_neg (by omega)] at le
     exact ⟨V,W,T,U,a ▸ le,b ▸ le,t,u,c,ne⟩

#print axioms sharpCappedUniform
#print axioms subcubicTable
#print axioms uniformDegrees
end Distance.Tree
