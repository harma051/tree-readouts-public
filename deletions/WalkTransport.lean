import SevenTrade
namespace Distance.Tree
variable {V W D E : Type} {T : Tree V} {U : Tree W} {R : Tree D} {S : Tree E}
 {L n : Nat} {x : V} {y : W} {z : D}

theorem RC.reverse (e : T.RC U L n x y) : U.RC T L n y x := by
 induction n generalizing x y with
 | zero => exact fun i h => (e i h).symm
 | succ n ih =>
   obtain ⟨p,m,q⟩ := e
   refine ⟨ih p,⟨m.g,m.f,m.right,m.left⟩,?_⟩
   intro v
   have g := q (m.g v)
   rw [m.right] at g
   exact ⟨g.1.symm,ih g.2⟩

theorem RC.chain (e : T.RC U L n x y) (f : U.RC R L n y z) : T.RC R L n x z := by
 induction n generalizing x y z with
 | zero => exact fun i h => (e i h).trans (f i h)
 | succ n ih =>
   obtain ⟨p,m,q⟩ := e
   obtain ⟨a,l,b⟩ := f
   exact ⟨ih p a,⟨l.f ∘ m.f,m.g ∘ l.g,fun v => by simp [l.left,m.left],
     fun v => by simp [m.right,l.right]⟩,
     fun v => ⟨(q v).1.trans (b _).1,ih (q v).2 (b _).2⟩⟩

theorem WC.prefix (e : T.WC U n x y) : T.RC U L n x y := by
 induction n generalizing x y with
 | zero => exact fun i _ => congrFun e i
 | succ n ih =>
   obtain ⟨p,m,_,q⟩ := e
   exact ⟨ih p,m,fun v => ⟨lengthEq (q v).1,ih (q v).2⟩⟩

theorem EqualAt.reverse (e : T.EqualAt U L n) : U.EqualAt T L n := by
 obtain ⟨m,p⟩ := e
 refine ⟨⟨m.g,m.f,m.right,m.left⟩,?_⟩
 intro v
 have a := p (m.g v)
 rw [m.right] at a
 exact a.reverse

theorem EqualAt.chain (e : T.EqualAt U L n) (f : U.EqualAt R L n) : T.EqualAt R L n := by
 obtain ⟨m,p⟩ := e
 obtain ⟨l,q⟩ := f
 exact ⟨⟨l.f ∘ m.f,m.g ∘ l.g,fun v => by simp [l.left,m.left],
   fun v => by simp [m.right,l.right]⟩,fun v => (p v).chain (q _)⟩

theorem Isomorphic.prefix (e : T.Isomorphic U) : T.EqualAt U L n := by
 obtain ⟨m,p⟩ := invariant e n
 exact ⟨m,fun v => (p v).prefix⟩

theorem Isomorphic.trace (e : T.Isomorphic U) : T.trace=U.trace := by
 obtain ⟨m,p⟩ := invariant e 0
 funext n
 apply permSum
 have h := m.maps T.once U.once (fun _ => iff_of_true (T.all _) (U.all _))
 apply List.Perm.trans _ (h.map _)
 rw [List.map_map]
 apply List.Perm.of_eq
 apply List.map_congr_left
 exact fun v _ => congrFun (p v) n

theorem SamePair.prefix (p : T.SamePair U R S) : T.EqualAt U L n ↔ R.EqualAt S L n := by
 rcases p with ⟨a,b⟩|⟨a,b⟩
 · exact ⟨fun g => (a.prefix.reverse.chain g).chain b.prefix,
    fun g => (a.prefix.chain g).chain b.prefix.reverse⟩
 · exact ⟨fun g => (b.prefix.reverse.chain g.reverse).chain a.prefix,
    fun g => (a.prefix.chain g.reverse).chain b.prefix.reverse⟩

theorem Isomorphic.back (e : T.Isomorphic U) : U.Isomorphic T := by
 obtain ⟨m,h⟩ := e
 refine ⟨⟨m.g,m.f,m.right,m.left⟩,?_⟩
 intro x y
 simpa only [m.right] using (h (m.g x) (m.g y)).symm

theorem TwoSites.move {j c} (e : T.TwoSites U j c)
 (a : T.Isomorphic R) (b : U.Isomorphic S) : R.TwoSites S j c := by
 obtain ⟨m,x,y,ne,h,d,l,r,z⟩ := e
 obtain ⟨u,f⟩ := invariant a 0
 obtain ⟨v,g⟩ := invariant b 0
 let w : Match D E := ⟨v.f ∘ m.f ∘ u.g,u.f ∘ m.g ∘ v.g,
   fun i => by simp [v.left,m.left,u.right],fun i => by simp [u.left,m.right,v.right]⟩
 have left (i) : R.walks (u.f i) (u.f i)=T.walks i i := Eq.symm (f i)
 have right (i) : S.walks (w.f (u.f i)) (w.f (u.f i))=U.walks (m.f i) (m.f i) := by
   simp only [w,Function.comp_apply,u.left]
   exact Eq.symm (g (m.f i))
 refine ⟨w,u.f x,u.f y,?_,?_,by rw [right,right,d],by rw [left,right,l],by rw [left,right,r],?_⟩
 · intro t; apply ne; simpa only [u.left] using congrArg u.g t
 · intro i k q
   rw [←u.right i,left,right,h _ _ q]
 · intro i p q k t
   have a : u.g i≠x := fun e => p ((u.right i).symm.trans (congrArg u.f e))
   have b : u.g i≠y := fun e => q ((u.right i).symm.trans (congrArg u.f e))
   rw [←u.right i,left,right,z _ a b _ t]

/-- The same orientation witnesses both first discrepancies. -/
def JointGap (T : Tree V) (U : Tree W) (j : Nat) (c : Int) :=
 T.TwoSites U j c ∧ First (fun k => T.trace k-U.trace k) (j+j) ((↑(j+j) : Int)*c*c)

theorem JointGap.move {j c} (e : T.JointGap U j c)
 (a : T.Isomorphic R) (b : U.Isomorphic S) : R.JointGap S j c :=
 ⟨e.1.move a b,by rw [←a.trace,←b.trace]; exact e.2⟩

def TraceGap (T : Tree V) (U : Tree W) (j : Nat) (c : Int) :=
 T.JointGap U j c ∨ U.JointGap T j c

theorem SamePair.gap (p : T.SamePair U R S) (j : Nat) (c : Int) :
 T.TraceGap U j c ↔ R.TraceGap S j c := by
 rcases p with ⟨a,b⟩|⟨a,b⟩
 · exact ⟨fun h => h.imp (fun g => g.move a b) (fun g => g.move b a),
          fun h => h.imp (fun g => g.move a.back b.back) (fun g => g.move b.back a.back)⟩
 · exact ⟨fun h => h.elim (fun g => .inr (g.move a b)) (fun g => .inl (g.move b a)),
          fun h => h.elim (fun g => .inr (g.move b.back a.back)) (fun g => .inl (g.move a.back b.back))⟩

end Distance.Tree
