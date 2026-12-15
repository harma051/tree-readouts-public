import Source
import RowCode
namespace Distance
namespace Tree
variable {V W : Type} {T : Tree V} {U : Tree W}

def freq (T : Tree V) (j : Nat) (a : Int) :=
 (T.nodes.map (fun v => T.walks v v j)).count a

theorem initialMatch (e : T.WalkSame U 0) (j a) : T.freq j a=U.freq j a := by
 obtain ⟨m,z⟩ := e
 exact counts (T:=T) (U:=U) m (fun v => T.walks v v j) (fun v => U.walks v v j)
   (fun v => congrFun (z v) j) a
end Tree

namespace Piece
structure Motion (P : Piece) where
 m : Match P.V P.V
 ht : ∀ i, P.ht i=P.ht (m.f i)
 dist : ∀ i j, P.d i j=P.d (m.f i) (m.f j)

variable {P Q : Piece}

def swapCopies (P : Piece) (k) : Motion (P.mix P k) :=
 ⟨⟨Sum.swap,Sum.swap,by rintro (_|_) <;> rfl,by rintro (_|_) <;> rfl⟩,
   by rintro (_|_) <;> rfl,by rintro (_|_) (_|_) <;> rfl⟩

def Motion.grow (s : Motion P) : Motion P.plant :=
 ⟨s.m.opt,by rintro (_|x); exact rfl; exact congrArg Nat.succ (s.ht x),by
   rintro (_|x) (_|y)
   · rfl
   · exact congrArg Nat.succ (s.ht y)
   · exact congrArg Nat.succ (s.ht x)
   · exact s.dist x y⟩

def Motion.both (s : Motion P) (t : Motion Q) (k) : Motion (P.mix Q k) :=
 ⟨s.m.add t.m,by rintro (x|y); exact s.ht x; exact t.ht y,by
   rintro (x|x) (y|y)
   · exact s.dist x y
   · change P.ht x+Q.ht y+k=P.ht (s.m.f x)+Q.ht (t.m.f y)+k
     rw [←s.ht,←t.ht]
   · change Q.ht x+P.ht y+k=Q.ht (t.m.f x)+P.ht (s.m.f y)+k
     rw [←t.ht,←s.ht]
   · exact t.dist x y⟩

theorem Motion.preserves (s : Motion (P.linked Q)) (p : P.Sound) (q : Q.Sound)
 (x j) : (tree p q).walks x x j=(tree p q).walks (s.m.f x) (s.m.f x) j := by
 have z := Tree.invariantAt (T:=tree p q) (U:=tree p q) s.m
    (fun i w => by change (P.linked Q).d i w=1 ↔ _; rw [s.dist]; rfl) 0 x
 exact congrFun z j

theorem evenFreq (p : P.Sound) (j a) : (tree p p).freq j a%2=0 := by
 let f (x) := (tree p p).walks x x j
 have eq : (fun v : P.plant.V => f (.inl v))=(fun v => f (.inr v)) :=
   funext fun i => (swapCopies P.plant 1).preserves p p (.inl i) j
 change (((P.plant.nodes.map Sum.inl ++ P.plant.nodes.map Sum.inr).map f).count a)%2=0
 rw [List.map_append,List.count_append,List.map_map,List.map_map]
 change ((P.plant.nodes.map (fun v => f (.inl v))).count a+
   (P.plant.nodes.map (fun v => f (.inr v))).count a)%2=0
 rw [eq]; omega

theorem oddFreq (p : (P.mix P 2).Sound) (q : (Q.mix Q 2).Sound)
 (j) (h : (tree p q).walks (.inl none) (.inl none) j ≠ (tree p q).walks (.inr none) (.inr none) j) :
 ∃ a, (tree p q).freq j a%2=1 := by
 let f (x) := (tree p q).walks x x j
 let s := ((swapCopies P 2).grow.both (swapCopies Q 2).grow 1)
 have l : (fun v : P.V => f (.inl (some (.inr v))))=(fun v => f (.inl (some (.inl v)))) :=
   funext fun i => s.preserves p q (.inl (some (.inr i))) j
 have r : (fun v : Q.V => f (.inr (some (.inr v))))=(fun v => f (.inr (some (.inl v)))) :=
   funext fun i => s.preserves p q (.inr (some (.inr i))) j
 have n : f (.inr none)≠f (.inl none) := Ne.symm h
 refine ⟨f (.inl none),?_⟩
 change (((P.box P).nodes.map Sum.inl ++ (Q.box Q).nodes.map Sum.inr).map f).count (f (.inl none))%2=1
 simp only [box,plant,mix,List.map_append,List.map_cons,List.map_map,List.count_append,
    List.count_cons,beq_self_eq_true,beq_iff_eq,n,if_false,if_true,Function.comp_def]
 rw [l,r]; omega

end Piece
end Distance
