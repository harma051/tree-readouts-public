import Determinant
namespace Deletion
open Tree

/-- A matching of the marked skeleton, allowing only changes of rooting
    inside unmarked seeds. Includes both possible orders at every node. -/
inductive Aligned : (t u : Tree) → Mask t → Mask u → Prop where
 | refl {t} (m : Mask t) : Aligned t t m m
 | seed {x : Mask X} {y : Mask Y} : removed X x=0 → removed Y y=0 → Aligned X Y x y
 | symm {t u x y} : Aligned t u x y → Aligned u t y x
 | pair {a b c d x y z w} (i : Bool) : Aligned a c x z → Aligned b d y w →
     Aligned (node a b) (node c d) (i,x,y) (i,z,w)
 | flip {a b c d x y z w} (i : Bool) : Aligned a c x z → Aligned b d y w →
     Aligned (node a b) (node d c) (i,x,y) (i,w,z)

structure Pairing (t u : Tree) (q : Nat) where
 f : Mask t → Mask u
 g : Mask u → Mask t
 back : ∀ x, g (f x)=x
 forth : ∀ y, f (g y)=y
 count : ∀ x, removed u (f x)=removed t x
 hits : ∀ x, removed t x < q → Aligned t u x (f x)

theorem Pairing.reverseCount {t u q} (a : Pairing t u q) (y) :
 removed t (a.g y) = removed u y := by rw [←a.count,a.forth]
theorem Pairing.reverseHits {t u q} (a : Pairing t u q) (y) (h : removed u y < q) :
 Aligned u t y (a.g y) := by
 have r := a.hits (a.g y) (by rw [a.reverseCount]; exact h)
 rw [a.forth] at r
 exact r.symm

/-- Masks on the two seed rootings in vertex order 0 through 10. -/
def toY : Mask X → Mask Y
 | (i,(b,(c,(d,(),()),()),()),(e,(f,(),()),(g,(h,(j,(k,(),()),(l,(),())),()),()))) =>
    (h,(g,(e,(f,(),()),(i,(b,(c,(d,(),()),()),()),())),()),(j,(k,(),()),(l,(),())))
def toX : Mask Y → Mask X
 | (h,(g,(e,(f,(),()),(i,(b,(c,(d,(),()),()),()),())),()),(j,(k,(),()),(l,(),()))) =>
    (i,(b,(c,(d,(),()),()),()),(e,(f,(),()),(g,(h,(j,(k,(),()),(l,(),())),()),())))

theorem toYcount : ∀ x, removed Y (toY x)=removed X x := by
   rintro ⟨_,⟨_,⟨_,⟨_,⟨⟩,⟨⟩⟩,⟨⟩⟩,⟨⟩⟩,⟨_,⟨_,⟨⟩,⟨⟩⟩,⟨_,⟨_,⟨_,⟨_,⟨⟩,⟨⟩⟩,⟨_,⟨⟩,⟨⟩⟩⟩,⟨⟩⟩,⟨⟩⟩⟩⟩
   simp only [X,Y,leaf,path,toY,removed]; omega

def initialPair : Pairing X Y 1 where
 f := toY
 g := toX
 back _ := rfl
 forth _ := rfl
 count := toYcount
 hits x h := by
   have c := toYcount x
   exact .seed (by omega) (by omega)

abbrev fork (a b c d : Tree) := node (node a b) (node c d)

variable {x y u v : Tree} {a b : Nat}
def shuffle (A : Pairing x y a) (B : Pairing u v b) :
 Mask (fork x u y v) → Mask (fork x v y u)
 | (i,(j,l,r),(k,m,s)) =>
   if removed u r + removed v s < b then
     (i,(j,l,B.f r),(k,m,B.g s))
   else
     (i,(k,A.g m,s),(j,A.f l,r))

def invert (A : Pairing x y a) (B : Pairing u v b) :
 Mask (fork x v y u) → Mask (fork x u y v)
 | (i,(j,l,r),(k,m,s)) =>
   if removed v r + removed u s < b then
     (i,(j,l,B.g r),(k,m,B.f s))
   else
     (i,(k,A.g m,s),(j,A.f l,r))

def combine (A : Pairing x y a) (B : Pairing u v b) :
 Pairing (fork x u y v) (fork x v y u) (a+b) where
 f := shuffle A B
 g := invert A B
 back := by
   rintro ⟨i,⟨j,l,r⟩,⟨k,m,s⟩⟩
   simp only [shuffle]
   split <;> simp only [invert,B.count,B.reverseCount,A.back,A.forth,B.back,B.forth] <;>
     split <;> first | rfl | omega
 forth := by
   rintro ⟨i,⟨j,l,r⟩,⟨k,m,s⟩⟩
   simp only [invert]
   split <;> simp only [shuffle,B.count,B.reverseCount,A.back,A.forth,B.back,B.forth] <;>
     split <;> first | rfl | omega
 count := by
   rintro ⟨i,⟨j,l,r⟩,⟨k,m,s⟩⟩
   simp only [shuffle]
   split <;> simp only [fork,removed,A.count,A.reverseCount,B.count,B.reverseCount] <;> omega
 hits := by
   rintro ⟨i,⟨j,l,r⟩,⟨k,m,s⟩⟩ h
   simp only [fork,removed] at h
   simp only [shuffle]
   split
   · exact .pair i (.pair j (.refl _) (B.hits _ (by omega)))
       (.pair k (.refl _) (B.reverseHits _ (by omega)))
   · exact .flip i (.pair j (A.hits _ (by omega)) (.refl _))
       (.pair k (A.reverseHits _ (by omega)) (.refl _))

theorem marked (q : Nat) (h : 1≤q) : Nonempty (Pairing (family q false) (family q true) q) := by
 induction q using Nat.strongRecOn with
 | ind q ih =>
   by_cases t : q<2
   · obtain rfl : q=1 := by omega
     rw [family,family,dif_pos (by decide),dif_pos (by decide)]
     exact ⟨initialPair⟩
   obtain ⟨A⟩ := ih (q/2) (by omega) (by omega)
   obtain ⟨B⟩ := ih (q-q/2) (by omega) (by omega)
   rw [build (by omega : 2≤q) false,build (by omega : 2≤q) true]
   have e := combine A B
   rw [show q/2+(q-q/2)=q by omega] at e
   exact ⟨e⟩
#print axioms marked
end Deletion
