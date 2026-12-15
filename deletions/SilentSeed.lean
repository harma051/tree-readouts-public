import ManyLengths
import CappedOrders
namespace Distance.Piece
open Tree
variable {P Q R S : Piece} {D n k : Nat}

/-- A zero coefficient with arbitrarily large order, for the very same
    two forests. For the ordinary partner a single lead suffices. -/
def Signal (quiet : Bool) (P Q : Piece) :=
 ∀ K : Nat, ∃ i a, (quiet=true → K≤i ∧ a=0) ∧ P.Lead Q i a

structure Duo (D n N depth : Nat) (quiet : Bool) (P Q : Piece) (w : Nat := 2) : Prop where
 left : P.Sound
 right : Q.Sound
 tall : ∃ k, P.Tall k ∧ Q.Tall k
 capL : P.Capacity w D
 capR : Q.Capacity w D
 sizeL : P.nodes.length=N
 sizeR : Q.nodes.length=N
 fits : P.Fits Q n
 diff : ¬(P.tops depth).Perm (Q.tops depth)
 sig : Signal quiet P Q

theorem levelShuffle (P Q R S : Piece) :
 (P.rectangle Q R S 2).Fits (P.rectangle Q S R 2) 0 := by
 let f : (P.rectangle Q R S 2).V → (P.rectangle Q S R 2).V
   | .inl none => .inl none
   | .inr none => .inr none
   | .inl (some (.inl x)) => .inl (some (.inl x))
   | .inl (some (.inr x)) => .inr (some (.inr x))
   | .inr (some (.inl y)) => .inr (some (.inl y))
   | .inr (some (.inr y)) => .inl (some (.inr y))
 let g : (P.rectangle Q S R 2).V → (P.rectangle Q R S 2).V
   | .inl none => .inl none
   | .inr none => .inr none
   | .inl (some (.inl x)) => .inl (some (.inl x))
   | .inl (some (.inr x)) => .inr (some (.inr x))
   | .inr (some (.inl y)) => .inr (some (.inl y))
   | .inr (some (.inr y)) => .inl (some (.inr y))
 exact ⟨⟨f,g,by rintro ((_ | (_|_))|(_ | (_|_))) <;> rfl,
     by rintro ((_ | (_|_))|(_ | (_|_))) <;> rfl⟩,
     by rintro ((_ | (_|_))|(_ | (_|_))) <;> rfl⟩

def paths6 := leaf.plant.plant.mix leaf.plant.plant 2

/-- With z=t², two paths return 2(1-z)/(1-2z), exactly the
    response 1+1/(1-2z) of a leaf and a cherry. -/
theorem pathsLead (i : Nat) : paths6.Lead startL i 0 := by
 intro t
 let u := 1-t*t*1
 let d := u-t*t*1
 have p : leaf.plant.plant.Response t d u := (seed t).raise.raise
 have q : (leaf.mix leaf 2).plant.Response t d 1 := by
   rw [show d=1-t*t*(1+1) by unfold d u; rw [Int.mul_add]; omega]
   exact ((seed t).sum (seed t)).raise
 have z := (seed t).scale d
 rw [Int.mul_one] at z
 have h : sourceOne t 1 := ⟨0,by simp⟩
 exact ⟨d,u+u,1+d,(h.cut 1).cut 1,⟨0,by simp; unfold d u;omega⟩,p.sum p,q.sum z⟩

theorem pathsDiff : ¬(paths6.tops 1).Perm (startL.tops 1) := by
 rw [paths6,startL,mixTops _ _ (by decide : 1≤2),mixTops _ _ (by decide : 1≤2),
   plantTops,plantTops,mixTops _ _ (by decide : 1≤2)]
 intro p
 have h := p.mem_iff.mpr (by simp : bag (leaf.tops 0 ++ leaf.tops 0)∈_)
 simp only [List.mem_append,List.mem_singleton,or_self] at h
 have z := (bagEq.mp h).length_eq
 change 2=1 at z; contradiction

theorem zeroLead : leaf.Lead vacant 0 1 := by
 intro t
 exact ⟨1,1,0,⟨0,by simp⟩,⟨0,by simp⟩,seed t,⟨fun _ => 0,rfl,by intro x; cases x⟩⟩

theorem leafDiff : ¬(leaf.tops n).Perm (vacant.tops n) := by
 intro p
 have h := p.length_eq
 change 1=0 at h; contradiction

theorem mixedTall (p : P.Tall k) (q : ∀ v, Q.ht v≤k) : (P.mix Q 2).Tall k := extraTall p q

theorem tallMax {v : Nat} (a : P.Tall k) (b : Q.Tall v) : (P.mix Q 2).Tall (max k v) := by
 obtain ⟨l,x,t⟩ := a
 obtain ⟨r,y,s⟩ := b
 constructor
 · rintro (z|z)
   · exact Nat.le_trans (l z) (by omega)
   · exact Nat.le_trans (r z) (by omega)
 · by_cases h : k≤v
   · exact ⟨.inr y,s.trans (by omega)⟩
   · exact ⟨.inl x,t.trans (by omega)⟩

theorem quietBase {j i u v : Nat} (p : P.Sound) (q : Q.Sound)
 (a : P.Tall u) (b : Q.Tall v) (h : P.Capacity j D) (g : Q.Capacity j D)
 (room : j+1≤D) (diff : ¬(P.tops i).Perm (Q.tops i))
 (sig : Signal true P Q) :
 Duo D 0 (P.nodes.length+Q.nodes.length+3) (i+1) true
   (P.rectangle Q leaf vacant 2) (P.rectangle Q vacant leaf 2) := by
 have l : leaf.Capacity 1 D := ⟨rfl,fun _ => by simp [leaf]⟩
 have o : vacant.Capacity 0 D := ⟨rfl,by intro x; cases x⟩
 have f (m : Nat) (x : leaf.V) : leaf.ht x≤m := Nat.zero_le _
 have w (m : Nat) (x : vacant.V) : vacant.ht x≤m := by cases x
 refine ⟨(p.forest singleton).planted.forest (q.forest vacantOK).planted,
   (p.forest vacantOK).planted.forest (q.forest singleton).planted,
   ⟨_,tallMax (mixedTall a (f _)).planted (mixedTall b (w _)).planted,
       tallMax (mixedTall a (w _)).planted (mixedTall b (f _)).planted⟩,
   ((h.mix l).planted room).mix ((g.mix o).planted (by omega)),
   ((h.mix o).planted (by omega)).mix ((g.mix l).planted room),?_,?_,levelShuffle _ _ _ _,
   rectangleDistinct diff leafDiff (by decide : 1≤2),?_⟩
 · simp [rectangle,box,plant,mix,leaf,vacant];omega
 · simp [rectangle,box,plant,mix,leaf,vacant];omega
 · intro K
   obtain ⟨i,c,e,t⟩ := sig K
   obtain ⟨u,rfl⟩ := e rfl
   exact ⟨_,_,fun _ => ⟨by omega,rfl⟩,t.mixed zeroLead⟩

/-- For maximum degree three, put each of the two starting forests
    under a parent before performing the leaf exchange. -/
theorem twoRootSeed (s : 2≤D) : ∃ P Q, Duo D 0 15 3 true P Q := by
 have u : leaf.Capacity 1 D := ⟨rfl,fun _ => by simp [leaf]⟩
 have t := (u.planted (by omega)).planted (by omega)
 have h := t.mix t
 have g := ((u.mix u).planted s).mix u
 have l : leaf.Tall 0 := ⟨fun _ => Nat.le_refl _,(),rfl⟩
 have a := l.planted.planted.mixed l.planted.planted 2
 have p := singleton.planted.planted.forest singleton.planted.planted
 exact ⟨_,_,quietBase p.planted start.left.planted a.planted start.high.planted
   (h.planted s) (g.planted s) s (distinctPlant pathsDiff)
   (fun K => ⟨K+2,0,fun _ => ⟨by omega,rfl⟩,(pathsLead K).raise⟩)⟩

theorem beginOrdinary (s : 2≤D) : Duo D 0 4 3 false startL startR := by
 have p := baseStage s
 exact ⟨p.l,p.r,p.tall,p.left,p.right,rfl,rfl,start.agree,distinctNext (distinctNext startDiff),
   fun _ => ⟨_,_,by simp,firstLead⟩⟩

namespace TripleSeed

def cherry := (leaf.mix leaf 2).plant
def forked := (leaf.plant.mix leaf.plant 2).plant
def left11 := cherry.mix (cherry.plant.mix cherry.plant 2) 2
def right11 := forked.mix (leaf.plant.plant.mix leaf.plant.plant 2) 2

theorem soundL : left11.Sound := by
  have a := (singleton.forest singleton).planted
  exact a.forest (a.planted.forest a.planted)

theorem soundR : right11.Sound := by
  have a := singleton.planted
  exact (a.forest a).planted.forest (a.planted.forest a.planted)

theorem heights : left11.Fits right11 0 := by
  have h : (left11.nodes.map left11.ht).Perm (right11.nodes.map right11.ht) :=
    sortedPerm (p := fun a b => decide (a ≤ b)) (by decide +kernel)
  obtain ⟨f,g,x,y⟩ := assign (show left11.V from .inl none) (show right11.V from .inl none) h
    soundL.once soundR.once
  exact ⟨⟨f,g,fun i => (x i (soundL.all i)).2.1,fun j => (y j (soundR.all j)).2.1⟩,
    fun i => (x i (soundL.all i)).2.2⟩

/-- The cherry has two leaf children. The only root on the right
    with two children has two non-leaf children. -/
theorem distinct : ¬ (left11.tops 2).Perm (right11.tops 2) := by
  intro h
  simp only [left11,right11,cherry,forked,mixTops _ _ (by decide : 1≤2),plantTops,
    show leaf.tops 1=[bag ([] : List (Shape 0))] from rfl, List.cons_append, List.nil_append] at h
  have m := h.mem_iff.mp (List.mem_cons_self ..)
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at m
  rcases m with a|a
  · have k := (bagEq.mp a).mem_iff.mp (List.mem_cons_self ..)
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at k
    have z := (bagEq.mp k).length_eq
    change 0=1 at z
    contradiction
  · have z := (bagEq.mp a).length_eq
    change 2=1 at z
    contradiction

theorem response (i : Nat) : left11.Lead right11 i 0 := by
  intro t
  let u := 1-t*t*1
  let v := 1-t*t*(1+1)
  let w := v-t*t*1
  have a : cherry.Response t v 1 := ((seed t).sum (seed t)).raise
  have b : leaf.plant.plant.Response t v u := by
    rw [show v=u-t*t*1 by unfold v u; rw [Int.mul_add]; omega]
    exact (seed t).raise.raise
  have c : forked.Response t w u := by
    rw [show w=u-t*t*(1+1) by unfold w u v; rw [Int.mul_add]; omega]
    exact ((seed t).raise.sum (seed t).raise).raise
  have p := (a.raise.sum a.raise).scale v
  have q := c.scale v
  rw [Int.mul_comm v] at p q
  have h : sourceOne t 1 := ⟨0,by simp⟩
  refine ⟨_,_,_,((h.cut (1+1)).cut 1).prod (h.cut (1+1)),?_,
    (a.scale w).sum p,q.sum ((b.sum b).scale w)⟩
  refine ⟨0,?_⟩
  unfold w v u
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one,
    Int.zero_add,Int.mul_zero,Int.mul_assoc]
  omega

theorem triple (lo : 2 ≤ D) : Duo D 0 11 2 true left11 right11 3 := by
  have p : leaf.Capacity 1 D := ⟨rfl,fun _ => by simp [leaf]⟩
  have w := p.planted (by omega)
  have a := (p.mix p).planted lo
  have b := a.planted (by omega)
  have c := w.planted (by omega)
  have l : leaf.Tall 0 := ⟨fun _ => Nat.le_refl _,(),rfl⟩
  have e := (l.mixed l 2).planted
  have h := e.planted.mixed e.planted 2
  have u := (l.planted.mixed l.planted 2).planted
  have z : left11.Tall 2 := by
    obtain ⟨f,i,g⟩ := h
    refine ⟨?_,.inr i,g⟩
    rintro (x|x)
    · exact Nat.le_succ_of_le (e.1 x)
    · exact f x
  exact ⟨soundL,soundR,⟨_,z,u.mixed (l.planted.planted.mixed l.planted.planted 2) 2⟩,
    a.mix (b.mix b),((w.mix w).planted lo).mix (c.mix c),rfl,rfl,heights,distinct,
    fun K => ⟨K,0,fun _ => ⟨Nat.le_refl _,rfl⟩,response K⟩⟩

end TripleSeed

/-- D counts available children. Three roots fit directly at D=5,
    or under a required stem at D=3. D=4 needs one extra parent. -/
def initialWidth (D n : Nat) :=
  if n=0 then (if D=2 then 2 else if D=4 then 1 else 3) else 2

def surcharge (D : Nat) := if D=2 then 11 else if D=4 then 8 else 7

theorem beginQuiet (s : 2≤D) :
    ∃ P Q, Duo D 0 (4+surcharge D) 3 true P Q (initialWidth D 0) := by
  by_cases k : D=2
  · subst D
    exact twoRootSeed s
  have p := TripleSeed.triple s
  obtain ⟨j,a,b⟩ := p.tall
  by_cases h : D=4
  · subst D
    refine ⟨TripleSeed.left11.plant,TripleSeed.right11.plant,p.left.planted,p.right.planted,
      ⟨_,a.planted,b.planted⟩,p.capL.planted (by decide),p.capR.planted (by decide),
      rfl,rfl,p.fits.plant,distinctPlant p.diff,?_⟩
    exact fun K => ⟨K+2,0,fun _ => ⟨by omega,rfl⟩,(TripleSeed.response K).raise⟩
  simp only [initialWidth,surcharge,if_neg k,if_neg h,↓reduceIte]
  exact ⟨_,_,p.left,p.right,p.tall,p.capL,p.capR,p.sizeL,p.sizeR,p.fits,distinctNext p.diff,p.sig⟩

#print axioms pathsLead
#print axioms beginQuiet
end Distance.Piece
