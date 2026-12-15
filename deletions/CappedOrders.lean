import CappedGap
import ExactSize

namespace Distance.Tree
def CenteredAt (D r N : Nat) :=
 ∃ (V W : Type) (T : Tree V) (U : Tree W),
 T.nodes.length=N ∧ U.nodes.length=N ∧
 (∀ v, T.deg v≤D+1) ∧ (∀ w, U.deg w≤D+1) ∧
 T.SingleCenter ∧ U.SingleCenter ∧ T.Alike U r ∧ ¬T.Isomorphic U
end Distance.Tree

namespace Distance.Piece
open Tree
variable {P Q R S H : Piece} {D n j k i b : Nat}

theorem rootCap (a : P.Sound) (h : P.Capacity j D) (small : j≤D+1)
 (v : P.plant.V) : (rooted a).deg v≤D+1 := by
 change ((P.plant.nodes.map (P.plant.d v)).count 1)≤D+1
 cases v with
 | none => simpa [plant,List.count_eq_countP,Function.comp_def,h.roots]
 | some x =>
   simp [plant,List.count_eq_countP,Function.comp_def,List.countP_cons,List.countP_map]
   simpa using h.bound x

theorem assemble (p : P.Sound) (q : Q.Sound) (r : R.Sound) (s : S.Sound)
 (a : P.Tall k) (b : Q.Tall k) (c : R.Tall k) (d : S.Tall k)
 (l : (P.mix Q 2).Capacity j D) (m : (R.mix S 2).Capacity j D) (small : j≤D+1)
 (e : (P.mix Q 2).Fits (R.mix S 2) n)
 (ne : ¬((P.mix Q 2).tops i).Perm ((R.mix S 2).tops i)) :
 CenteredAt D n ((P.mix Q 2).nodes.length+1) := by
 have f := rootConvert p q r s a b c d
 have len := (e.choose.maps (p.forest q).once (r.forest s).once
   (by simp [(p.forest q).all,(r.forest s).all])).length_eq
 rw [List.length_map] at len
 obtain ⟨u,v⟩ := e.plant
 refine ⟨_,_,rooted (p.forest q),rooted (r.forest s),?_,?_,
   rootCap _ l small,rootCap _ m small,paddedCenter p q a b,paddedCenter r s c d,
   ⟨u,fun x => (f _ _ _).mpr (v x)⟩,?_⟩
 · change (P.mix Q 2).plant.nodes.length=_
   simp [plant]
 · change (R.mix S 2).plant.nodes.length=_
   simp [plant,len]
 · intro iso
   obtain ⟨w,g⟩ := preserved iso (i+1)
   apply distinctPlant ne
   exact topMatch (p.forest q).planted.toBasic (r.forest s).planted.toBasic
     ⟨w,fun x => (f _ _ _).mp (g x)⟩

/-- A path of height k, optionally with a second leaf at the far end. -/
theorem pathTip (s : 2≤D) (hk : 1≤k) (h : b≤1) :
 ∃ H : Piece, H.Sound ∧ H.Capacity 1 D ∧ H.Tall k ∧ H.nodes.length=k+1+b := by
 have u : leaf.Capacity 1 D := ⟨rfl,fun _ => by simp [leaf]⟩
 have t : leaf.Tall 0 := ⟨fun _ => Nat.le_refl _,(),rfl⟩
 obtain ⟨m,rfl⟩ : ∃ m, k=m+1 := ⟨k-1,by omega⟩
 induction m with
 | zero =>
   rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
   · exact ⟨_,singleton.planted,u.planted (by omega),t.planted,rfl⟩
   · exact ⟨_,(singleton.forest singleton).planted, (u.mix u).planted s,
       (t.mixed t 2).planted,rfl⟩
 | succ k ih =>
   obtain ⟨H,p,c,g,l⟩ := ih (by omega)
   exact ⟨_,p.planted,c.planted (by omega),g.planted,by simp [plant,l];omega⟩

theorem topExtra (p : ¬(P.tops i).Perm (Q.tops i)) (H : Piece) :
 ¬((P.mix H 2).tops i).Perm ((Q.mix H 2).tops i) := by
 rw [mixTops _ _ (by decide : 1≤2),mixTops _ _ (by decide : 1≤2)]
 exact fun g => p (cancel g (.refl _))

/-- For a long extension, increase the heights of both sides together.
    A single added leaf realizes the other parity. -/
theorem longPair (s : 2≤D) (hk : 1≤k) (p : P.Sound) (q : Q.Sound)
 (a : P.Tall k) (b : Q.Tall k) (l : P.Capacity 1 D) (r : Q.Capacity 1 D)
 (e : P.Fits Q n) (ne : ¬(P.tops i).Perm (Q.tops i)) (m : Nat) :
 CenteredAt D n (P.nodes.length+k+2+m) := by
 induction m using Nat.strongRecOn generalizing P Q k i with
 | ind m ih =>
   by_cases h : m≤1
   · obtain ⟨H,u,c,t,v⟩ := pathTip s hk h
     have z := assemble p u q u a t b t (l.mix c) (r.mix c) (by omega)
       (e.mix (H.fitsSelf n) 2) (topExtra ne H)
     have len : (P.mix H 2).nodes.length+1=P.nodes.length+k+2+m := by
       simp [mix,v];omega
     rwa [len] at z
   · have z := ih (m-2) (by omega) (by omega : 1≤k+1) p.planted q.planted
       a.planted b.planted (l.planted (by omega)) (r.planted (by omega))
       e.plant (distinctPlant ne)
     have len : P.plant.nodes.length+(k+1)+2+(m-2)=P.nodes.length+k+2+m := by
       simp [plant];omega
     rwa [len] at z

theorem shortArm (s : 2≤D) (hk : 1≤k) {m : Nat} (h : m≤k+2) :
 ∃ H : Piece, ∃ j, H.Sound ∧ H.Capacity j D ∧ j≤1 ∧
    (∀ v, H.ht v≤k) ∧ H.nodes.length=m := by
 by_cases lo : m≤1
 · rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
   · exact ⟨vacant,0,vacantOK,⟨rfl,by intro x; cases x⟩,by decide,(by intro x; cases x),rfl⟩
   · exact ⟨leaf,1,singleton,⟨rfl,fun _ => by simp [leaf]⟩,by decide,fun _ => Nat.zero_le _,rfl⟩
 let j := min (m-1) k
 obtain ⟨H,u,c,t,v⟩ := pathTip s (by unfold j;omega : 1≤j) (by unfold j;omega : m-j-1≤1)
 exact ⟨H,1,u,c,by decide,fun x => Nat.le_trans (t.1 x) (Nat.min_le_right _ _),
   by unfold j at *;omega⟩

theorem extraTall (a : Q.Tall k) (b : ∀ x, H.ht x≤k) : (Q.mix H 2).Tall k := by
 obtain ⟨u,x,h⟩ := a
 refine ⟨?_,.inl x,h⟩
 rintro (v|v)
 · exact u v
 · exact b v

theorem extendPair (s : 2≤D) (hk : 1≤k)
 (p : P.Sound) (q : Q.Sound) (r : R.Sound) (t : S.Sound)
 (a : P.Tall k) (b : Q.Tall k) (c : R.Tall k) (d : S.Tall k)
 (l : P.Capacity 1 D) (v : Q.Capacity 1 D) (u : R.Capacity 1 D) (w : S.Capacity 1 D)
 (e : (P.mix Q 2).Fits (R.mix S 2) n)
 (ne : ¬((P.mix Q 2).tops i).Perm ((R.mix S 2).tops i)) (m : Nat) :
 CenteredAt D n ((P.mix Q 2).nodes.length+1+m) := by
 by_cases h : m≤k+2
 · obtain ⟨H,j,o,f,g,z,y⟩ := shortArm s hk h
   have bad : ¬((P.mix (Q.mix H 2) 2).tops i).Perm ((R.mix (S.mix H 2) 2).tops i) := by
     simp only [mixTops _ _ (by decide : 1≤2),←List.append_assoc] at ne ⊢
     exact fun perm => ne (cancel perm (.refl _))
   have j := assemble p (q.forest o) r (t.forest o) a (extraTall b z) c (extraTall d z)
     (l.mix (v.mix f)) (u.mix (w.mix f)) (by omega) (paddedFits H e) bad
   have len : (P.mix (Q.mix H 2) 2).nodes.length+1=(P.mix Q 2).nodes.length+1+m := by
     simp [mix,y];omega
   rwa [len] at j
 · have j := longPair s (by omega : 1≤k+1) (p.forest q).planted (r.forest t).planted
     (a.mixed b 2).planted (c.mixed d 2).planted ((l.mix v).planted s) ((u.mix w).planted s)
     e.plant (distinctPlant ne) (m-k-3)
   have len : (P.mix Q 2).plant.nodes.length+(k+1)+2+(m-k-3)=(P.mix Q 2).nodes.length+1+m := by
     simp [plant];omega
   rwa [len] at j

theorem narrowExtension (wide : Bool) (n m : Nat) :
 CenteredAt (slots wide) (n+1) (quota wide (n+1)+1+m) := by
 obtain ⟨P,Q,z⟩ := narrowExists wide n
 have l := (sideCap z.capL z.capL).planted (Nat.le_refl _)
 have v := (sideCap z.capR z.capR).planted (Nat.le_refl _)
 have u := (sideCap z.capL z.capR).planted (Nat.le_refl _)
 have w := (sideCap z.capR z.capL).planted (Nat.le_refl _)
 rw [←z.next.sizeL]
 exact extendPair (by cases wide <;> decide : 2≤slots wide) (by omega : 1≤2*n+1+1+1)
   (sideSound wide z.left z.left).planted (sideSound wide z.right z.right).planted
   (sideSound wide z.left z.right).planted (sideSound wide z.right z.left).planted
   (sideTall wide z.high z.high).planted (sideTall wide z.deep z.deep).planted
   (sideTall wide z.high z.deep).planted (sideTall wide z.deep z.high).planted
   l v u w z.next.agree z.next.diff m

end Distance.Piece
namespace Distance.Tree
variable {wide : Bool} {r N : Nat}

def CappedAt (wide : Bool) (ec : Bool) (r N : Nat) :=
 ∃ (V W : Type) (T : Tree V) (U : Tree W),
 T.nodes.length=N ∧ U.nodes.length=N ∧
 (∀ v, T.deg v≤slots wide+1) ∧ (∀ w, U.deg w≤slots wide+1) ∧
 (if ec then T.Alike U r else T.Same U r) ∧ ¬T.Isomorphic U

theorem cappedAtEC (wide : Bool) (r N : Nat) (pos : 1≤r) :
 CappedAt wide true r N ↔ quota wide r≤N := by
 constructor
 · rintro ⟨V,W,T,U,a,b,c,d,e,g⟩
   exact (cappedThreshold wide r N pos).mp ⟨V,W,T,U,Nat.le_of_eq a,Nat.le_of_eq b,c,d,e,g⟩
 · intro h
   rcases Nat.eq_or_lt_of_le h with e|t
   · subst N
     obtain ⟨V,W,T,U,a,b,c,d,f,_,g⟩ := Piece.cappedWitness wide r pos
     exact ⟨V,W,T,U,a,b,c,d,f,g⟩
   obtain ⟨n,rfl⟩ : ∃ n, r=n+1 := ⟨r-1,by omega⟩
   obtain ⟨m,rfl⟩ : ∃ m, N=quota wide (n+1)+1+m := ⟨N-quota wide (n+1)-1,by omega⟩
   obtain ⟨V,W,T,U,a,b,c,d,_,_,f,g⟩ := Piece.narrowExtension wide n m
   exact ⟨V,W,T,U,a,b,c,d,f,g⟩

/-- Complete order spectrum. Only the exceptional first-round minima
    for a uniform start sit below the interval of attainable orders. -/
theorem cappedAtUniform (wide : Bool) (r N : Nat) (pos : 1≤r) :
 CappedAt wide false r N ↔ (r=1 ∧ N=Catalog.ticket wide true) ∨ quota wide r≤N := by
 constructor
 · rintro ⟨V,W,T,U,a,b,c,d,e,g⟩
   change T.Same U r at e
   have le := (uniformDegrees wide r N pos).mp ⟨V,W,T,U,Nat.le_of_eq a,Nat.le_of_eq b,c,d,e,g⟩
   unfold uniformQuota at le
   split at le
   · next t =>
     subst r
     have gap : N≠Catalog.ticket wide true+1 := fun h => g (skippedOrder wide c e (a.trans h))
     have l : quota wide 1=Catalog.ticket wide true+2 := by cases wide <;> decide
     omega
   · exact .inr le
 · rintro (⟨rfl,rfl⟩|h)
   · cases wide
     · obtain ⟨a,b,t,u,_,_,c,_,ne⟩ := Examples.twenty
       exact ⟨_,_,_,_,a,b,t,u,c,ne⟩
     · obtain ⟨_,⟨a,b,_,_,c,_,ne⟩,_⟩ := Examples.twoPairs
       exact ⟨_,_,_,_,a,b,Examples.smallDegrees.1,Examples.smallDegrees.2,c,ne⟩
   · obtain ⟨V,W,T,U,a,b,c,d,e,g⟩ := (cappedAtEC wide r N pos).mpr h
     change T.Alike U r at e
     obtain ⟨f,v⟩ := e
     exact ⟨V,W,T,U,a,b,c,d,show T.Same U r from ⟨f,fun x => (v x).weaken⟩,g⟩

/-- At every order up to the interior threshold, matching a root color
    at the next step forces its entire new branch inventory to match. -/
theorem cappedBundle {V W : Type} {T : Tree V} {U : Tree W} {x : V} {y : W}
 {n : Nat} (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1)
 (c : T.Same U (n+1)) (ne : ¬T.Isomorphic U) (small : T.size x≤quota wide (n+1))
 (f : T.Color U (n+2) x y) :
 (T.bundle true (n+1) x).Perm (U.bundle true (n+1) y) := by
 apply Classical.byContradiction
 intro bad
 obtain ⟨other,big,big'⟩ := readCap wide cap c ne
 have cost : ChargeAt T U true n (interior wide (quota wide 1) n) false :=
   interiorCharge wide cap (quotaMin wide 1) (Nat.le_refl _)
   (capAt wide false cap other big big') n (fullHistogram c)
 rw [interiorQuota] at cost
 have e := toneRecover (full:=true) f
 have g := toneSeparateAt cost e bad
 have bound := g.budget (a:=[T.tone true (n+1) x]) (b:=[U.tone true (n+1) y])
   (s:=T.woods true (n+1) (T.kids x)) (t:=U.woods true (n+1) (U.kids y))
   (T.trimTone _ _) (U.trimTone _ _) (by simp [e])
 rw [List.length_singleton,T.bundleLen] at bound
 omega

theorem centeredLower {V W : Type} {T : Tree V} {U : Tree W} {n : Nat}
 (wide : Bool) (cap : ∀ v, T.deg v≤slots wide+1) (c : T.Same U (n+1))
 (ne : ¬T.Isomorphic U) (t : T.SingleCenter) : quota wide (n+1)<T.nodes.length := by
 apply Nat.lt_of_not_ge
 intro le
 obtain ⟨x,h,one⟩ := t
 obtain ⟨m,f⟩ := c
 have e (v) := (f v).radius
 have u := (respectsTop m e x).mp h
 have un (v) (a : U.top v) : v=m.f x := by
   have b := one (m.g v) ((respectsTop m e _).mpr (by rwa [m.right]))
   rw [←b,m.right]
 have matchC : T.Color U (n+2) x (m.f x) := by
   apply fullColor
   apply topContext (fullHistogram (n:=n) ⟨m,f⟩) h u (e x)
   rw [bundle,bundle,centerSub h one,centerSub u un]
   exact fullHistogram (n:=n) ⟨m,f⟩
 have a := cappedBundle wide cap ⟨m,f⟩ ne (Nat.le_trans (T.sizeBound _) le) matchC
 rw [bundle,bundle,centerSub h one,centerSub u un] at a
 exact ne (sharpCappedUniform wide cap (by rw [quota];split <;> omega) (fullMatch m a))

theorem centeredSpectrum (wide : Bool) (r N : Nat) (pos : 1≤r) :
 CenteredAt (slots wide) r N ↔ quota wide r<N := by
 obtain ⟨n,rfl⟩ : ∃ n, r=n+1 := ⟨r-1,by omega⟩
 constructor
 · rintro ⟨V,W,T,U,a,_,cap,_,t,_,⟨m,f⟩,ne⟩
   rw [←a]
   exact centeredLower wide cap ⟨m,fun x => (f x).weaken⟩ ne t
 · intro h
   obtain ⟨m,rfl⟩ : ∃ m, N=quota wide (n+1)+1+m := ⟨N-quota wide (n+1)-1,by omega⟩
   exact Piece.narrowExtension wide n m

#print axioms centeredLower
#print axioms centeredSpectrum
#print axioms cappedAtEC
#print axioms cappedAtUniform
end Distance.Tree
