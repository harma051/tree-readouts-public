import Ports
namespace Deletion
set_option maxHeartbeats 4000000
def vx (v : Twin.V) : Val X :=
 (v.a,(v.b,(v.c,(v.d,(),()),()),()),(v.e,(v.f,(),()),(v.g,(v.h,(v.i,(v.j,(),()),(v.k,(),())),()),())))
def vy (v : Twin.V) : Val Y :=
 (v.h,(v.g,(v.e,(v.f,(),()),(v.a,(v.b,(v.c,(v.d,(),()),()),()),())),()),(v.i,(v.j,(),()),(v.k,(),())))

def ix : Val X → Twin.V
 | (a,(b,(c,(d,(),()),()),()),(e,(f,(),()),(g,(h,(i,(j,(),()),(k,(),())),()),()))) =>
    ⟨a,b,c,d,e,f,g,h,i,j,k⟩
def iy : Val Y → Twin.V
 | (h,(g,(e,(f,(),()),(a,(b,(c,(d,(),()),()),()),())),()),(i,(j,(),()),(k,(),()))) =>
    ⟨a,b,c,d,e,f,g,h,i,j,k⟩

theorem xTick (v : Twin.V) (i : Int) : tick X (vx v) i=vx (Twin.tick v i 0) := by
 simp [vx,X,path,leaf,tick,root,Twin.tick,Int.add_comm,Int.add_assoc,Int.add_left_comm]

theorem yTick (v : Twin.V) (i : Int) : tick Y (vy v) i=vy (Twin.tick v 0 i) := by
 simp [vy,Y,path,leaf,tick,root,Twin.tick,Int.add_comm,Int.add_assoc,Int.add_left_comm]

theorem transposed (u v : Twin.V) :
 dot Y (vy (Twin.M u)) (vy v) = dot X (vx u) (vx (Twin.M v)) := by
 simp only [X,Y,path,leaf,dot,vx,vy,Twin.M,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,
   Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
 simp only [←Int.mul_assoc]
 omega

variable {x : Mask X} {y : Mask Y}

def seedX (h : removed X x=0) (g : removed Y y=0) : Port X Y x y where
 M s := vy (Twin.M (ix s))
 f _ := y
 top := rfl
 atRoot _ := rfl
 advance := by
   intro w i
   have e (v : Twin.V) :
       vy (Twin.M (ix (tick X (vx v) i)))=tick Y (vy (Twin.M v)) (7*i) := by
     rw [xTick,yTick]
     exact congrArg vy (Twin.commutes v i 0)
   exact e (ix w)
 const := by
   intro i
   let z (k : Int) : Twin.V := ⟨k,k,k,k,k,k,k,k,k,k,k⟩
   have e : Twin.M (z i) = z (7*i) := by
     apply Twin.V.ext <;> simp only [z,Twin.M] <;> omega
   exact congrArg vy e
 below := by
   intro j hj
   obtain ⟨rfl,hj'⟩ := (emptyMask x h).2 j hj
   have c := ((emptyMask y g).2 y (insideSelf _ _)).2
   refine ⟨insideSelf _ _,?_,?_⟩
   · rw [(emptyMask _ h).1,(emptyMask _ g).1,roots]
   · intro w; rw [hj',c]

def seedY (h : removed Y y=0) (g : removed X x=0) : Port Y X y x where
 M s := vx (Twin.M (iy s))
 f _ := x
 top := rfl
 atRoot _ := rfl
 advance := by
   intro w i
   have e (v : Twin.V) :
       vx (Twin.M (iy (tick Y (vy v) i)))=tick X (vx (Twin.M v)) (7*i) := by
     rw [yTick,xTick]
     exact congrArg vx (Twin.commutes v 0 i)
   exact e (iy w)
 const := by
   intro i
   let z (k : Int) : Twin.V := ⟨k,k,k,k,k,k,k,k,k,k,k⟩
   have e : Twin.M (z i) = z (7*i) := by
     apply Twin.V.ext <;> simp only [z,Twin.M] <;> omega
   exact congrArg vx e
 below := by
   intro j hj
   obtain ⟨rfl,hj'⟩ := (emptyMask y h).2 j hj
   have c := ((emptyMask x g).2 x (insideSelf _ _)).2
   refine ⟨insideSelf _ _,?_,?_⟩
   · rw [(emptyMask _ h).1,(emptyMask _ g).1,roots]
   · intro w; rw [hj',c]

theorem invX (h : removed X x=0) (g : removed Y y=0) : Inverse (seedX h g) (seedY g h) := by
 constructor
 · exact fun j hj => ((emptyMask _ h).2 j hj).1.symm
 · intro w; exact congrArg vx (Twin.square (ix w))
 · intro w z
   exact transposed (ix w) (iy z)

theorem invY (h : removed Y y=0) (g : removed X x=0) : Inverse (seedY h g) (seedX g h) := by
 constructor
 · exact fun j hj => ((emptyMask _ h).2 j hj).1.symm
 · intro w; exact congrArg vy (Twin.square (iy w))
 · intro w z
   rw [dotComm,dotComm Y]; exact (transposed (ix z) (iy w)).symm

theorem Aligned.bridge {t u m n} (h : Aligned t u m n) : Nonempty (Bridge t u m n) := by
 induction h with
 | refl m => exact ⟨_,_,identPortInv _ m,identPortInv _ m⟩
 | seed h g => exact ⟨_,_,invX h g,invY g h⟩
 | symm _ ih =>
   obtain ⟨e⟩ := ih
   exact ⟨_,_,e.right,e.left⟩
 | pair i _ _ l r =>
   obtain ⟨p⟩ := l
   obtain ⟨q⟩ := r
   exact ⟨_,_,sidePortInv i p.left q.left,sidePortInv i p.right q.right⟩
 | flip i _ _ l r =>
   obtain ⟨p⟩ := l
   obtain ⟨q⟩ := r
   exact ⟨_,_,crossPortInv i p.left q.left,crossPortInv i q.right p.right⟩

theorem simultaneous (q : Nat) (h : 1≤q) :
 ∃ b : Pairing (family q false) (family q true) q,
 ∀ m, removed _ m < q → Nonempty (Bridge _ _ m (b.f m)) := by
 obtain ⟨b⟩ := marked q h
 exact ⟨b,fun m hm => (b.hits m hm).bridge⟩

#print axioms simultaneous
end Deletion
