import NoNineteen
namespace Distance.Tree
open Classical
noncomputable section
variable {V W : Type} {T : Tree V} {U : Tree W} {n k : Nat}
 {l : List V} {r : List W} {x y : V} {z w : W}
open Piece

/- Shapes are compared at a chosen depth. The two paired changes used
    in a rectangle may have different sizes, depths and orientations. -/

def span : Nat → Nat
 | 0 => 4
 | r+1 => 2*span r+4

-- K is the minimum possible length. E is the available excess order.
mutual
 inductive Swap : (d K E : Nat) → List (Shape d) → List (Shape d) → Prop
 | first {d E l r} (s : List (Shape d)) : 3≤d →
     Pairing (s++[Crown.A d,Crown.B d]) (s++[Crown.C d,Crown.C d]) l r → Swap d 12 E l r
 | pair {d K E M a b c e} {l r : List (Shape d)} (s : List (Shape d)) : Square d K E a b c e →
     E≤M → l.Perm (s++[a,b]) → r.Perm (s++[c,e]) → Swap d K M l r
 | under {d K E M p q} {l r : List (Shape (d+1))} (s : List (Shape (d+1))) : Swap d K E p q →
     E+1≤M → l.Perm (bag p :: s) → r.Perm (bag q :: s) → Swap (d+1) K M l r
 inductive Square : (d K E : Nat) → Shape d → Shape d → Shape d → Shape d → Prop
 | cross {d K E F M a b c e} : Swap d K E a b → Swap d K F c e → 2*(E+F)≤M →
     Square (d+1) (2*K+4) M (bag (a++c)) (bag (b++e)) (bag (a++e)) (bag (b++c))
 | wrap {d K E M a b c e} (s : List (Shape d)) : Square d K E a b c e → E+1≤M →
     Square (d+1) K M (bag (a::s)) (bag (b::s)) (bag (c::s)) (bag (e::s))
 | left {d K E a b c e} : Square d K E a b c e → Square d K E b a c e
 | right {d K E a b c e} : Square d K E a b c e → Square d K E a b e c
end

def SplitAt (T : Tree V) (U : Tree W) (n k : Nat) (l : List V) (r : List W) :=
 T.band l k ∧ U.band r k ∧ (T.woods true n l).Perm (U.woods true n r) ∧
 ¬(l.map (T.pouch n)).Perm (r.map (U.pouch n)) ∧
 (n=0 → ∃ c, T.field false k c l ∧ U.field false k c r ∧ T.Exterior U true l r)

theorem SplitAt.pay (h : SplitAt T U n k l r) :
 price (n+1)≤(T.woods true n l).length := by
 obtain ⟨a,b,e,bad,f⟩ := h
 cases n with
 | succ n => exact Nat.le_of_not_gt (fun g => bad (smallerPouch a b e g))
 | zero =>
   obtain ⟨c,u,v,t⟩ := f rfl
   obtain ⟨s,i,o,j,p,q,_,h,z,_,many⟩ := pouchPeel a b e bad
   have L (x) (m : x∈i) := p.mem_iff.mpr (List.mem_append_right _ m)
   have R (x) (m : x∈j) := q.mem_iff.mpr (List.mem_append_right _ m)
   have low := toneCharge T U 0 (fun _ g => u _ (L _ g)) (fun _ g => v _ (R _ g))
     (fun _ g _ w => t _ (L _ g) _ (R _ w)) z many (fun _ g _ w b => h _ g _ w (pouchEq.mpr b))
   unfold woods at low ⊢
   rw [(p.flatMap_right _).length_eq,List.flatMap_append,List.length_append]
   omega

theorem SplitAt.seed (h : SplitAt T U 0 k l r)
 (step : ∀ a∈l, ∀ b∈r, T.pouch 0 a=U.pouch 0 b → T.tone true 1 a=U.tone true 1 b)
 (small : (T.woods true 0 l).length<price (0+1)+2^1) (d) (depth : 3≤d) :
 Swap d (span 1) ((T.woods true 0 l).length-price 1) (l.map (T.twig d)) (r.map (U.twig d)) := by
 obtain ⟨a,b,e,bad,f⟩ := h
 obtain ⟨c,u,v,t⟩ := f rfl
 obtain ⟨s,i,o,j,p,q,keep,h,z,_,many⟩ := pouchPeel a b e bad
 have L (x) (m : x∈i) := p.mem_iff.mpr (List.mem_append_right _ m)
 have R (x) (m : x∈j) := q.mem_iff.mpr (List.mem_append_right _ m)
 have no : ∀ x∈i, ∀ y∈j, ¬(T.bundle true 0 x).Perm (U.bundle true 0 y) :=
   fun _ g _ w b => h _ g _ w (pouchEq.mpr b)
 have low := toneCharge T U 0 (fun _ g => u _ (L _ g)) (fun _ g => v _ (R _ g))
   (fun _ g _ w => t _ (L _ g) _ (R _ w)) z many no
 have total : (T.woods true 0 s).length+(T.woods true 0 i).length=(T.woods true 0 l).length := by
   rw [woods,woods,woods,(p.flatMap_right _).length_eq,List.flatMap_append,List.length_append]
 have odd := noNineteen (fun _ g => u _ (L _ g)) (fun _ g => v _ (R _ g))
   (fun _ g _ w => t _ (L _ g) _ (R _ w)) z many no
 have core : (T.woods true 0 i).length=price (0+1) := by
   change 18≤_ at low
   change _<20 at small
   change _=18
   omega
 have G : Deal T U 0 k i j := ⟨fun _ g => a _ (L _ g),fun _ g => b _ (R _ g),z,many,no,
   core,fun _ => ⟨c,fun _ g => u _ (L _ g),fun _ g => v _ (R _ g),
     fun _ g _ w => t _ (L _ g) _ (R _ w)⟩⟩
 have ss := mapped keep (T.twig d) (U.twig d) (fun _ i _ j g =>
   shortTwig (step _ (p.mem_iff.mpr (List.mem_append_left _ i)) _
     (q.mem_iff.mpr (List.mem_append_left _ j)) g)
     (by have := T.insideCost i 0;change _<20 at small;change _=18 at core;change _≤18;omega) d)
 have left := p.map (T.twig d)
 have right := q.map (U.twig d)
 rw [List.map_append] at left right
 apply Swap.first (s.map (T.twig d)) depth
 rcases G.first d with ⟨m,n⟩|⟨m,n⟩
 · exact .inl ⟨left.trans (m.append_left _),right.trans (ss.symm.append n)⟩
 · exact .inr ⟨left.trans (m.append_left _),right.trans (ss.symm.append n)⟩
end
end Distance.Tree
