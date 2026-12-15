import SevenTrace
namespace Distance.Tree
variable {V W : Type} {T : Tree V} {U : Tree W} {x : V} {y : W}

theorem localTestEq (e : T.RC U 2 1 x y) : T.localTest x=U.localTest y := by
 obtain ⟨p,m,z⟩ := e
 have eq {a b} (h : T.RC U 2 0 a b) : T.paths a a 2=U.paths b b 2 := by
   have i := h 2 (Nat.le_refl 2)
   rw [pathsEq,pathsEq] at i
   exact Int.ofNat_inj.mp i
 unfold localTest
 rw [eq p]
 exact congrArg (Prod.mk _) (counts (T:=T) (U:=U) m
   (fun i => if T.d x i=1 then T.paths i i 2 else 0)
   (fun i => if U.d y i=1 then U.paths i i 2 else 0)
   (fun i => by simp only [(z i).1,eq (z i).2]) _)

theorem earlyEq (v : V) (w : W) (h : (T.nodes.map T.early).Perm (U.nodes.map U.early)) :
 T.EqualAt U 5 0 := by
 obtain ⟨f,g,a,b⟩ := assign v w h T.once U.once
 refine ⟨⟨f,g,fun x => (a _ (T.all x)).2.1,fun y => (b _ (U.all y)).2.1⟩,?_⟩
 intro x i hi
 have t := (a _ (T.all x)).2.2
 rw [pathsEq,pathsEq,(List.map_inj_left.mp t i (List.mem_range.mpr (by omega)))]

theorem trivialPrefix : T.RC U 1 0 x y := by
   intro i h
   match i with
   | 0 => rw [walks,walks,if_pos ((T.zero _ _).mpr rfl),if_pos ((U.zero _ _).mpr rfl)]
   | 1 =>
     have loop {Z : Type} (G : Tree Z) (v) : G.walks v v 1=0 := by
       rw [walks]
       apply noOutput
       intro u
       rw [adj,walks]
       split <;> split <;> first | omega | rfl
     rw [loop,loop]
   | _+2 => omega

theorem shortUniform (e : T.Same U 1) : T.EqualAt U 1 1 := by
 obtain ⟨m,p⟩ := e
 refine ⟨m,?_⟩
 intro x
 obtain ⟨_,l,q⟩ := p x
 exact ⟨trivialPrefix,l,fun z => ⟨(q z).1,trivialPrefix⟩⟩

def correct (T : Tree V) (x y v : V) (i : Nat) :=
 if i=6 ∧ (T.d x v=0 ∨ T.d y v=0) then 104 else T.paths v v i

theorem fromCorrection (x y : V) (w : W) (ne : x≠y)
 (a : T.paths x x 6=106) (b : T.paths y y 6=102)
 (t : (T.nodes.map (fun v => (List.range 8).map (T.correct x y v))).Perm
     (U.nodes.map (fun v => (List.range 8).map (U.paths v v)))) : T.TwoSites U 6 2 := by
 obtain ⟨f,g,l,r⟩ := assign x w t T.once U.once
 have eq (v i) (h : i<8) : U.walks (f v) (f v) i=↑(T.correct x y v i) := by
   rw [pathsEq,←List.map_inj_left.mp (l _ (T.all v)).2.2 i (List.mem_range.mpr h)]
 have j : U.walks (f x) (f x) 6=104 := by rw [eq _ _ (by decide)]; simp [correct,T.zero]
 have k : U.walks (f y) (f y) 6=104 := by rw [eq _ _ (by decide)]; simp [correct,T.zero]
 refine ⟨⟨f,g,fun v => (l _ (T.all v)).2.1,fun v => (r _ (U.all v)).2.1⟩,
   x,y,ne,?_,j.trans k.symm,?_,?_,?_⟩
 · intro v i h
   change T.walks v v i=U.walks (f v) (f v) i
   rw [eq v i (by omega),pathsEq,show T.correct x y v i=T.paths v v i by simp [correct,show i≠6 by omega]]
 · change T.walks x x 6-U.walks (f x) (f x) 6=2
   rw [j,pathsEq,a]; rfl
 · change T.walks y y 6-U.walks (f y) (f y) 6= -2
   rw [k,pathsEq,b]; rfl
 · intro v a b i h
   change T.walks v v i=U.walks (f v) (f v) i
   rw [eq v i h,pathsEq]
   simp [correct,T.zero,Ne.symm a,Ne.symm b]

end Distance.Tree

namespace Distance.Examples
open Tree
set_option maxHeartbeats 200000
set_option maxRecDepth 10000

theorem beforeSix : X.EqualAt Y 5 0 := by
 apply earlyEq (.inl none) (.inl none)
 apply List.isPerm_iff.mp
 decide +kernel

theorem atSix : ¬X.EqualAt Y 6 0 := by
 intro e
 have t := e.initial 6 (Nat.le_refl _) 104
 simp only [freq,pathsEq] at t
 exact (by decide +kernel : (X.nodes.map (fun x => (X.paths x x 6 : Int))).count 104 ≠
   (Y.nodes.map (fun y => (Y.paths y y 6 : Int))).count 104) t

theorem withDegree : ¬X.EqualAt Y 2 1 := by
 have no : X.localTest (.inl (some none)) ∉ Y.nodes.map Y.localTest := by decide +kernel
 rintro ⟨m,h⟩
 exact no (List.mem_map.mpr ⟨_,Y.all _,(localTestEq (h _)).symm⟩)

/-- Four checks suffice by monotonicity. Without any updates, lengths
    five and six bracket the transition. After one update it is between
    one and two. Two uniform rounds already distinguish the trees. -/
theorem sevenTrade (l k : Nat) :
 X.EqualAt Y l k ↔ k≤1 ∧ l<4*2^(1-k)-2 := by
 constructor
 · intro e
   have p : k≤1 := by
     apply Nat.le_of_not_gt
     intro v
     obtain ⟨m,g⟩ := e.less (Nat.le_refl _) v
     exact splitSeven ⟨m,fun i => (g i).strip⟩
   refine ⟨p,?_⟩
   rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
   · exact Nat.lt_of_not_ge (fun h => atSix (e.less h (Nat.le_refl _)))
   · exact Nat.lt_of_not_ge (fun h => withDegree (e.less h (Nat.le_refl _)))
 · rintro ⟨h,u⟩
   rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
   · change l<6 at u
     exact beforeSix.less (by omega) (by decide)
   · change l<2 at u
     exact (shortUniform sameSeven).less (by omega) (by decide)

/-- The two degree-four vertices have 106 and 102 returns of length
    six, in place of two 104s. Correct these entries before matching. -/
theorem sevenSites : Y.TwoSites X 6 2 := by
 apply fromCorrection (.inr (some (.inl none))) (.inl (some none)) (.inl none)
 · intro h; cases h
 · decide +kernel
 · decide +kernel
 · apply List.isPerm_iff.mp; decide +kernel

#print axioms sevenTrade
end Distance.Examples
