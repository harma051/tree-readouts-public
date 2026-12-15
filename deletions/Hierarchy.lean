import Padding
import Experiments

namespace Deletion.Hierarchy
open Threshold Tree

/-- At position j (zero based), the component has threshold q+j. -/
def encode : Nat → List Bool → Tree
 | _,[] => X
 | q,b::bs => node (encode (q+1) bs) (family q b)

def firstDiff : Nat → List Bool → List Bool → Nat
 | q,b::bs,c::cs => if b=c then firstDiff (q+1) bs cs else q
 | q,_,_ => q

def cost : Nat → Nat → Nat
 | _,0 => 11
 | q,d+1 => cost (q+1) d + vertices (family q false) + 1

theorem size (q) (s : List Bool) (hq : 2≤q) : vertices (encode q s) = cost q s.length := by
 induction s generalizing q with
 | nil => rfl
 | cons b s ih =>
   rw [encode,vertices,List.length_cons,cost,ih _ (by omega)]
   cases b
   · rfl
   · rw [equalOrder q (by omega)]

theorem stable (q) (s : List Bool) : reduce (coeff (deck (encode q s)) 0) = v := by
 induction s generalizing q with
 | nil => exact baseData
 | cons b s ih =>
   rw [encode,nodeDeck,coeffJoin (finite _) (finite _) (base _) (base _),reduceBil,ih]
   rw [show reduce (coeff (deck (family q b)) 0)=v from fixed q b]
   exact initial.1

def Agree (q : Nat) (x y : Tree) := Starts (diff (deck x) (deck y)) q

variable {q : Nat} {a b c d : Tree}
theorem chain (h : Agree q a b) (g : Agree q b c) : Agree q a c := by
 intro i j e
 have p := h i j e
 have r := g i j e
 unfold diff at *
 omega

theorem lhs (h : Agree q a b) (t) : Agree q (node a t) (node b t) :=
 Starts.prod h (base (deck t))

theorem rhs (h : Agree q a b) (t) : Agree q (node t a) (node t b) := by
 unfold Agree
 rw [nodeDeck,nodeDeck,commute (finite t) (finite a),commute (finite t) (finite b)]
 exact lhs h t

theorem allAgree {s t : List Bool} (len : s.length=t.length) (hq : 2≤q) :
 Agree q (encode q s) (encode q t) := by
 induction s generalizing t q with
 | nil =>
   cases t with
   | nil => intro f g _; simp [diff]
   | cons => simp at len
 | cons i s ih =>
   cases t with
   | nil => simp at len
   | cons j t =>
     rw [encode,encode]
     have p := ih (q:=q+1) (t:=t) (by simpa using len) (by omega)
     have w : Agree q (encode (q+1) s) (encode (q+1) t) :=
       fun f g h => p f g (fun z hz => h z (by omega))
     refine chain (lhs w (family q i)) (rhs ?_ _)
     have e : Agree q (family q false) (family q true) := (inductiveBound (by omega : 1≤q)).1
     cases i <;> cases j
     · intro f g _; simp [diff]
     · exact e
     · intro f g h; have u := e f g h; unfold diff at *; omega
     · intro f g _; simp [diff]

/-- Replacing a tail with agreement through level q leaves the leading
    difference at q unchanged. -/
theorem tailSame {z} (p : Gap q a b z) (h : Agree (q+1) b c) : Gap q a c z := by
 have w : Agree q b c := fun i j g => h i j (fun z hz => g z (by omega))
 refine ⟨chain p.1 w,?_⟩
 have e : layer (diff (deck a) (deck c)) q = layer (diff (deck a) (deck b)) q := by
   funext f
   have u := h (low q f) (fun _ => 0) (fun x hx => if_neg (by omega))
   rw [(Finite.minus (finite _) (finite _)).zero] at u
   unfold layer diff
   rw [Int.sub_eq_zero.mp u]
 unfold coeff; rw [e]; exact p.2

def Detect (q : Nat) (a b : Tree) :=
 ∃ z, Gap q a b z ∧ (ray k z ∨ ray l z)

theorem survives (z) (h : ray k z ∨ ray l z) :
 (ray k (B z v) ∨ ray l (B z v)) ∧ z.1≠0 := by
 rcases h with h|h <;> rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem place {i} (h : Detect q a b) (s : Bool) :
 Detect q (node a (family i s)) (node b (family i s)) := by
 obtain ⟨z,p,hz⟩ := h
 have e := attach p (family i s)
 rw [show reduce (coeff (deck (family i s)) 0)=v from fixed i s] at e
 exact ⟨_,e,(survives z hz).1⟩

theorem hit {s t : List Bool} (len : s.length=t.length) (hq : 2≤q) :
 Detect q (encode q (false::s)) (encode q (true::t)) := by
 have p : Gap q (family q false) (family q true) (lead q) := inductiveBound (by omega)
 have u := attach p (encode (q+1) s)
 rw [stable] at u
 unfold Gap at u
 rw [nodeDeck,nodeDeck,commute (finite _) (finite (encode _ _)),
     commute (finite (family q true)) (finite (encode _ _))] at u
 have h := classify q hq
 have r : ray k (lead q) ∨ ray l (lead q) := by
   unfold dir at h; split at h
   · exact Or.inl h
   · exact Or.inr h
 exact ⟨_,tailSame (a:=encode q (false::s)) (b:=encode q (true::s)) u
   (lhs (allAgree len (by omega : 2≤q+1)) _),(survives _ r).1⟩


theorem detect {s t : List Bool} (len : s.length=t.length) (ne : s≠t) (hq : 2≤q) :
 let k := firstDiff q s t
 Detect k (encode q s) (encode q t) ∨ Detect k (encode q t) (encode q s) := by
 induction s generalizing t q with
 | nil => cases t <;> simp_all
 | cons i s ih =>
   cases t with
   | nil => simp at len
   | cons j t =>
     have e : s.length=t.length := by simpa using len
     by_cases h : i=j
     · subst j
       have u := ih e (fun eq => ne (by rw [eq])) (by omega : 2≤q+1)
       simp only [firstDiff,if_true,encode]
       exact u.imp (fun p => place p i) (fun p => place p i)
     · simp only [firstDiff,if_neg h]
       cases i <;> cases j
       · contradiction
       · exact Or.inl (hit e hq)
       · exact Or.inr (hit e.symm hq)
       · contradiction

def FirstAt (k : Nat) (a b : Tree) :=
 (∀ j<k, multiplicity a j=multiplicity b j) ∧ multiplicity a k ≠ multiplicity b k

theorem separates (h : Detect q a b) : FirstAt q a b := by
 obtain ⟨z,p,e⟩ := h
 exact p.separates (survives z e).2

theorem hierarchy {s t : List Bool} (len : s.length=t.length) (ne : s≠t) (hq : 2≤q) :
 vertices (encode q s)=cost q s.length ∧ vertices (encode q t)=cost q s.length ∧
 FirstAt (firstDiff q s t) (encode q s) (encode q t) := by
 refine ⟨size _ _ hq,(size _ _ hq).trans (by rw [len]),?_⟩
 rcases detect len ne hq with p|p
 · exact separates p
 · obtain ⟨e,g⟩ := separates p
   exact ⟨fun j h => (e j h).symm,Ne.symm g⟩

theorem hierarchyPair {s t : List Bool} (len : s.length=t.length) (hq : 2≤q) :
 Nonempty (Pairing (encode q s) (encode q t) (firstDiff q s t)) := by
 induction s generalizing t q with
 | nil =>
   cases t with
   | nil => exact ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => .refl _⟩
   | cons => simp at len
 | cons i s ih =>
   cases t with
   | nil => simp at len
   | cons j t =>
     have e : s.length=t.length := by simpa using len
     obtain ⟨p⟩ := ih e (by omega : 2≤q+1)
     let k := firstDiff q (i::s) (j::t)
     have b : Nonempty (Pairing (family q i) (family q j) k) := by
       by_cases h : i=j
       · subst j; exact ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => .refl _⟩
       have r : k=q := if_neg h
       rw [r]
       obtain ⟨w⟩ := marked q (by omega)
       cases i <;> cases j
       · contradiction
       · exact ⟨w⟩
       · exact ⟨w.g,w.f,w.forth,w.back,w.reverseCount,w.reverseHits⟩
       · contradiction
     obtain ⟨w⟩ := b
     have hk : k ≤ firstDiff (q+1) s t := by
       have ge (l : List Bool) (u : List Bool) (n) : n ≤ firstDiff n l u := by
         induction l generalizing n u with
         | nil => exact Nat.le_refl _
         | cons b l ih =>
           cases u with
           | nil => exact Nat.le_refl _
           | cons c u => rw [firstDiff]; split <;> have := ih u (n+1) <;> omega
       have := ge s t (q+1)
       unfold k; rw [firstDiff]; split <;> omega
     rw [encode,encode]
     refine ⟨fun x => (x.1,p.f x.2.1,w.f x.2.2),fun y => (y.1,p.g y.2.1,w.g y.2.2),?_,?_,?_,?_⟩
     · rintro ⟨_,_,_⟩; simp only [p.back,w.back]
     · rintro ⟨_,_,_⟩; simp only [p.forth,w.forth]
     · intro x; simp only [removed,p.count,w.count]
     · rintro ⟨x,y,z⟩ h
       simp only [removed] at h
       exact .pair x (p.hits y (by omega)) (w.hits z (by omega))

#print axioms hierarchy
#print axioms hierarchyPair
end Deletion.Hierarchy
