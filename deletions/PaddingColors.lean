import FirstLaw
namespace Distance
namespace Tree
variable {V W : Type}

/-- A partial one-to-one correspondence of k vertices of the same color. -/
def Retains (T : Tree V) (U : Tree W) (r k : Nat) :=
 ∃ (I : Type) (s : List I) (f : I → V) (g : I → W),
 s.length=k ∧ (s.map f).Nodup ∧ (s.map g).Nodup ∧ ∀ i∈s, T.Color U r (f i) (g i)

theorem Retains.bound {T : Tree V} {U : Tree W} {n k : Nat}
 (keep : T.Retains U (n+2) k) (p : T.Same U (n+1)) (ne : ¬T.Isomorphic U)
 (small : T.nodes.length<price (n+2)) : price (n+1)+k≤T.nodes.length := by
 obtain ⟨I,s,f,g,h,a,b,c⟩ := keep
 have z := unmatchedMass p ne small a b (by
   rw [List.map_map,List.map_map]
   exact List.Perm.of_eq (List.map_congr_left (fun i u => toneRecover (c i u))))
 rwa [List.length_map,h] at z

end Tree
namespace Piece
open Tree
variable {P Q R S H : Piece} {k n : Nat}

def vacant : Piece := ⟨Empty,[],fun _ => 0,fun _ _ => 0⟩

theorem vacantOK : vacant.Sound := by
 constructor
 · constructor
   · exact List.nodup_nil
   all_goals intro x; cases x
 all_goals intro x; cases x

theorem dust (m n : Nat) :
 ∃ H : Piece, H.Sound ∧ H.nodes.length=m ∧ (∀ x, H.ht x=0) ∧ H.noneGood (n+1) := by
 induction m with
 | zero => exact ⟨vacant,vacantOK,rfl,fun _ => rfl,by intro x; cases x⟩
 | succ m ih =>
   obtain ⟨F,p,l,h,g⟩ := ih
   have t : leaf.noneGood (n+1) := by
     rintro x ⟨_,i,j,ne,_⟩; exact ne rfl
   refine ⟨F.mix leaf 2,p.forest singleton,?_,?_,g.mix t (by decide)⟩
   · simp [mix,leaf,l]
   · rintro (x|x)
     · exact h x
     · rfl

theorem Tall.addDust (p : P.Tall k) (h : ∀ x, H.ht x=0) : (P.mix H 2).Tall k := by
 obtain ⟨b,x,a⟩ := p
 refine ⟨?_,.inl x,a⟩
 rintro (y|y)
 · exact b y
 · exact (h y).symm ▸ Nat.zero_le _

def regroup (P Q H : Piece) :
 Match ((P.mix Q 2).mix H 2).V (P.mix (Q.mix H 2) 2).V where
 f
 | .inl (.inl x) => .inl x
 | .inl (.inr y) => .inr (.inl y)
 | .inr z => .inr (.inr z)
 g
 | .inl x => .inl (.inl x)
 | .inr (.inl y) => .inl (.inr y)
 | .inr (.inr z) => .inr z
 left := by rintro ((_ | _)|_) <;> rfl
 right := by rintro (_|(_|_)) <;> rfl

theorem regroupC (P Q H : Piece) (n x) :
 ((P.mix Q 2).mix H 2).C (P.mix (Q.mix H 2) 2) n x ((regroup P Q H).f x) :=
 isoC (regroup P Q H) (by rintro ((_ | _)|_) <;> rfl)
   (by rintro ((_ | _)|_) ((_ | _)|_) <;> rfl) n x

theorem Fits.join {A B C : Piece} (a : A.Fits B n) (b : B.Fits C n) : A.Fits C n := by
 obtain ⟨f,h⟩ := a
 obtain ⟨g,i⟩ := b
 exact ⟨⟨g.f ∘ f.f,f.g ∘ g.g,by simp [g.left,f.left],by simp [f.right,g.right]⟩,
   fun x => (h x).trans (i _)⟩

theorem paddedFits (H : Piece) (e : (P.mix Q 2).Fits (R.mix S 2) n) :
 (P.mix (Q.mix H 2) 2).Fits (R.mix (S.mix H 2) 2) n :=
 (symmAux).join ((e.mix (H.fitsSelf n) 2).join ⟨regroup R S H,regroupC R S H n⟩)
 where
   symmAux : (P.mix (Q.mix H 2) 2).Fits ((P.mix Q 2).mix H 2) n :=
     Fits.sym ⟨regroup P Q H,regroupC P Q H n⟩

def point (P Q H : Piece) (i : Option H.V) : (P.box (Q.mix H 2)).V :=
 Option.map (fun z => Sum.inr (Sum.inr z)) i

theorem keepPoint (e : (P.mix Q 2).Fits (R.mix S 2) n) (i : Option H.V) :
 (P.box (Q.mix H 2)).C (R.box (S.mix H 2)) (n+1) (point P Q H i) (point R S H i) := by
 obtain ⟨a,b⟩ := (paddedFits H e).up
 cases i with
 | none => exact a
 | some i =>
   have p := (H.self (n+1) i).other e 2
   exact b _ _ (((regroupC P Q H _ (.inr i)).sym.trans p).trans (regroupC R S H _ _))

theorem pointsOnce (P Q : Piece) (h : H.Sound) :
 (H.plant.nodes.map (point P Q H)).Nodup := by
 apply List.Pairwise.map _ _ h.planted.once
 rintro (_|x) (_|y) ne eq
 · contradiction
 · contradiction
 · contradiction
 · exact ne (congrArg some (Sum.inr.inj (Sum.inr.inj (Option.some.inj eq))))

end Piece
end Distance
