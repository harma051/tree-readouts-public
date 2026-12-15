import TwoTables
import Bipartition
namespace Distance.Tree
open Classical
noncomputable section
variable {V W D E : Type} {T : Tree V} {U : Tree W} {R : Tree D} {S : Tree E}
 {x y : V} {z w : W} {n : Nat}

theorem lastMatch (c : T.Same U (n+1)) (ne : ¬T.Isomorphic U)
 (size : T.nodes.length=price (n+1)+1) (a : T.Color U (n+2) x z)
 (b : T.Color U (n+2) y w) (left : x≠y) (right : z≠w) : False := by
 have small : T.nodes.length<price (n+2) := by rw [price,size]; omega
 have t := unmatchedMass c ne small (a:=[x,y]) (b:=[z,w]) (by simp [left])
   (by simp [right]) (by simp [toneRecover (full:=false) a,toneRecover (full:=false) b])
 rw [List.length_cons,List.length_singleton] at t
 omega

/-- Two centers in an odd-order tree would both keep a match. -/
theorem oddCenter (c : T.Same U (n+1)) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price (n+1)+1) : T.SingleCenter := by
 have pos : T.nodes≠[] := by intro e; rw [e,List.length_nil] at h; omega
 obtain ⟨v,_⟩ := List.exists_mem_of_ne_nil T.nodes pos
 obtain ⟨x,t,_⟩ := T.hasTop v
 obtain ⟨m,f⟩ := c
 have keep (v) (u : T.top v) := centerPersists m f u (by rw [h,price]; omega)
 refine ⟨x,t,?_⟩
 intro y u
 apply Classical.byContradiction
 intro diff
 apply lastMatch ⟨m,f⟩ ne h (keep y u) (keep x t) diff
 intro same
 exact diff (by simpa only [m.left] using congrArg m.g same)

theorem singleRow (t : T.top x) (one : ∀ i, T.top i → i=x) : T.row (T.ecc x)=[x] := by
 apply List.perm_singleton.mp
 apply byMem (List.Nodup.sublist List.filter_sublist T.once) (by simp)
 intro v
 change v∈T.row (T.ecc x) ↔ _
 rw [T.inRow,List.mem_singleton]
 exact ⟨fun f => one v (fun i => by rw [f]; exact t i),fun e => by rw [e]⟩

theorem belowOnlyCenter (c : T.Same U (n+1)) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price (n+1)+1) (single : T.SingleCenter) :
 ∃ x z, T.top x ∧ U.top z ∧ T.row (T.ecc x)=[x] ∧ U.row (U.ecc z)=[z] ∧
   Deal T U n (T.ecc x+1) (T.kids x) (U.kids z) := by
 obtain ⟨x,t,one⟩ := single
 obtain ⟨z,f⟩ := uniqueCenterMatch t one c
 have e := toneRecover (full:=true) f
 have eq := toneE e
 have g := c
 obtain ⟨m,g⟩ := g
 have r (i) := (g i).radius
 have u : U.top z := fun i => by rw [←eq,←m.right i,←r]; exact t _
 have unique : ∀ i, U.top i → i=m.f x := by
   intro i v
   have j := one (m.g i) ((respectsTop m r _).mpr (by rwa [m.right]))
   rw [←j,m.right]
 have un (i) (v : U.top i) := (unique i v).trans (unique z u).symm
 have same := toneKids (l:=[x]) (r:=[z]) (full:=true) (n:=n) (T:=T) (U:=U) (by simp [e])
 simp only [children,List.flatMap_singleton] at same
 have left := T.kidsBand (x:=x) rfl
 have right := U.kidsBand eq.symm
 have size : (T.woods true n (T.kids x)).length=price (n+1) := by
   have g := T.trimToneLen (full:=true) n x
   unfold Tree.size at g
   rw [centerSub t one] at g
   omega
 have apart : ∀ a∈T.kids x, ∀ b∈U.kids z, ¬(T.bundle true n a).Perm (U.bundle true n b) := by
   intro a i b j p
   have l := T.kid.mp i
   have r := U.kid.mp j
   exact lastMatch c ne h f (fullColor (toneChild l r e p))
     (fun g => by have := l.1; have := (T.zero _ _).mpr g; omega)
     (fun g => by have := r.1; have := (U.zero _ _).mpr g; omega)
 have len := (toneImmediate left right same).length_eq
 simp only [List.length_map] at len
 have live : T.kids x≠[] := by
   intro g
   rw [g,woods,List.flatMap_nil,List.length_nil,price] at size; omega
 refine ⟨x,z,t,u,singleRow t one,singleRow u un,left,right,same,
    twoLeft live len same apart,apart,size,?_⟩
 intro _
 have rad : T.radial x=U.radial z := congrArg Prod.snd (toneHue e)
 refine ⟨32*T.radial x,?_,?_,?_⟩
 · exact fun _ i => ⟨(T.kid.mp i).2.symm,T.radialStep (T.kid.mp i)⟩
 · intro v i
   exact ⟨by rw [←(U.kid.mp i).2,eq],(U.radialStep (U.kid.mp i)).trans (by rw [rad])⟩
 · intro a i b j g rich
   exact childShell (T.kid.mp i) (U.kid.mp j) eq (seedShell (toneSeed e) rich) g

theorem singlePattern (c : T.Same U (n+1)) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price (n+1)+1) (t : T.SingleCenter) (i : Nat) :
 ∃ x z, T.top x ∧ U.top z ∧ Pairing [bag (patternAt n i).1] [bag (patternAt n i).2]
   ((T.row (T.ecc x)).map (T.twig (i+1))) ((U.row (U.ecc z)).map (U.twig (i+1))) := by
 obtain ⟨x,z,a,b,l,r,p⟩ := belowOnlyCenter c ne h t
 refine ⟨x,z,a,b,?_⟩
 rw [l,r,List.map_singleton,List.map_singleton,twig,twig]
 rcases p.normal i with ⟨u,v⟩|⟨u,v⟩
 · rw [bagEq.mpr u,bagEq.mpr v]; exact .inl ⟨.refl _,.refl _⟩
 · rw [bagEq.mpr u,bagEq.mpr v]; exact .inr ⟨.refl _,.refl _⟩

/-- At every positive round, the smallest pair with a unique center
    is unique up to exchanging the two trees and relabeling. -/
theorem singleMinimum (c : T.Same U (n+1)) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price (n+1)+1) (t : T.SingleCenter)
 (p : R.Same S (n+1)) (b : ¬R.Isomorphic S)
 (j : R.nodes.length=price (n+1)+1) (u : R.SingleCenter) : T.SamePair U R S := by
 let i := T.nodes.length+U.nodes.length
 have l : T.nodes.length≤i+1 := by unfold i; omega
 have r : U.nodes.length≤i+1 := by unfold i; omega
 obtain ⟨x,y,v,w,f⟩ := singlePattern c ne h t i
 obtain ⟨a,d,s,z,g⟩ := singlePattern p b j u i
 rcases f with ⟨q,k⟩|⟨q,k⟩ <;> rcases g with ⟨m,o⟩|⟨m,o⟩
 · exact .inl ⟨twigIso v s rfl rfl l (q.trans m.symm),twigIso w z rfl rfl r (k.trans o.symm)⟩
 · exact .inr ⟨twigIso v z rfl rfl l (q.trans o.symm),twigIso w s rfl rfl r (k.trans m.symm)⟩
 · exact .inr ⟨twigIso v z rfl rfl l (q.trans o.symm),twigIso w s rfl rfl r (k.trans m.symm)⟩
 · exact .inl ⟨twigIso v s rfl rfl l (q.trans m.symm),twigIso w z rfl rfl r (k.trans o.symm)⟩

/-- Without any assumption about the center the next order also has
    exactly one pair for all r≥1. Existence is exactSingleCenter. -/
theorem uniqueNext (c : T.Same U (n+1)) (ne : ¬T.Isomorphic U)
 (h : T.nodes.length=price (n+1)+1)
 (p : R.Same S (n+1)) (b : ¬R.Isomorphic S)
 (j : R.nodes.length=price (n+1)+1) : T.SamePair U R S :=
 singleMinimum c ne h (oddCenter c ne h) p b j (oddCenter p b j)

#print axioms singleMinimum
#print axioms uniqueNext
end
end Distance.Tree
