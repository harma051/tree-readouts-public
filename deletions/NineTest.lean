import Inside
namespace Distance.Catalog

abbrev Change := Code × Code
/-- Encode a signed score difference as a natural number. Equality of
    combined row inventories forces equality of these keys when the
    second change is reversed. There is no injectivity assumption. -/
def direction (bi : Bool) (x : Change) :=
 let a := score bi x.1
 let b := score bi x.2
 if a≤b then 2*(b-a) else 2*(a-b)+1

def star (n : Nat) : Code := plant (⟨n,List.replicate n (1,1)⟩)
def shortTree (a b c d : Nat) : Code :=
 plant (cat (cat (star a) (star b)) (cat (star c) (star d)))

def A9 := shortTree 0 0 2 2
def B9 := shortTree 1 1 1 1
def C9 := shortTree 0 1 1 2

def trio (x y z w : Code) :=
 ((copy x A9 && copy y B9) || (copy x B9 && copy y A9)) && copy z C9 && copy w C9

def special (a b : Change) :=
 trio a.1 b.2 a.2 b.1 || trio a.2 b.1 a.1 b.2

def compatible (bi : Bool) (a b : Change) :=
 direction bi a != direction bi b || copy a.1 b.1 || special a b

def bitAt (bi : Bool) (k : Nat) (a : Change) := ((direction bi a >>> k) % 2 == 0)

/-- Split on bits of the key to avoid checking all ordered pairs.
    The lemma below proves that no equal-key pair is skipped. -/
def checkPairs (bi : Bool) : Nat → List Change → Bool
 | 0,s => s.all fun a => s.all (compatible bi a)
 | k+1,s => checkPairs bi k (s.filter (bitAt bi k)) && checkPairs bi k (s.filter fun x => !bitAt bi k x)

theorem sameSlot {bi : Bool} {s : List Change} {k a b} (h : checkPairs bi k s=true) (x : a∈s) (y : b∈s)
 (e : direction bi a=direction bi b) : compatible bi a b=true := by
 induction k generalizing s with
 | zero => exact List.all_eq_true.mp (List.all_eq_true.mp h _ x) _ y
 | succ k ih =>
   have u := Bool.and_eq_true_iff.mp h
   by_cases f : bitAt bi k a=true
   · exact ih u.1 (List.mem_filter.mpr ⟨x,f⟩)
       (List.mem_filter.mpr ⟨y,by unfold bitAt at *; rw [←e]; exact f⟩)
   · have g : bitAt bi k b≠true := by unfold bitAt at *; rw [←e]; exact f
     exact ih u.2 (List.mem_filter.mpr ⟨x,by simp [f]⟩) (List.mem_filter.mpr ⟨y,by simp [g]⟩)

set_option maxHeartbeats 30000000
set_option maxRecDepth 32000
theorem allNine : checkPairs false 10 (changes 9)=true := by decide +kernel
end Distance.Catalog
