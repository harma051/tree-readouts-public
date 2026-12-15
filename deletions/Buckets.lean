import Thin
namespace Distance.Catalog

def value (bi : Bool) (x : Change) :=
 let a := score bi x.1
 let b := score bi x.2
 if a≤b then 2*(b-a) else 2*(a-b)+1

def agrees (bi : Bool) (a b : Change) :=
 value bi a != value bi b || (bi && decide (20<a.1.d%31+b.1.d%31)) || copy a.1 b.1

def sideBit (bi : Bool) (k : Nat) (a : Change) := ((value bi a >>> k) % 2 == 0)

def buckets (bi : Bool) : Nat → List Change → Bool
 | 0,s => s.all fun a => s.all (agrees bi a)
 | k+1,s => buckets bi k (s.filter (sideBit bi k)) &&
   buckets bi k (s.filter fun x => !sideBit bi k x)

theorem slot {bi s k a b} (h : buckets bi k s=true) (x : a∈s) (y : b∈s)
 (e : value bi a=value bi b) : agrees bi a b=true := by
 induction k generalizing s with
 | zero => exact List.all_eq_true.mp (List.all_eq_true.mp h _ x) _ y
 | succ k ih =>
   have u := Bool.and_eq_true_iff.mp h
   by_cases f : sideBit bi k a=true
   · exact ih u.1 (List.mem_filter.mpr ⟨x,f⟩)
       (List.mem_filter.mpr ⟨y,by unfold sideBit at *; rw [←e]; exact f⟩)
   · have g : sideBit bi k b≠true := by unfold sideBit at *; rw [←e]; exact f
     exact ih u.2 (List.mem_filter.mpr ⟨x,by simp [f]⟩) (List.mem_filter.mpr ⟨y,by simp [g]⟩)

theorem noSlot {bi s k a b} (h : buckets bi k s=true) (x : a∈s) (y : b∈s)
 (le : bi=true → a.1.d%31+b.1.d%31≤20) (ne : copy a.1 b.1=false)
 (e : (tags bi a.1++tags bi b.2).Perm (tags bi a.2++tags bi b.1)) : False := by
 have z := scorePerm e
 simp only [List.map_append,sumCat] at z
 change score bi a.1+score bi b.2=score bi a.2+score bi b.1 at z
 have v : value bi a=value bi b := by
   simp only [value]; split <;> split <;> omega
 have q := slot h x y v
 simp [agrees,v,ne] at q
 exact Nat.not_lt_of_ge (le q.1) q.2

set_option maxRecDepth 32000
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem binaryTen : buckets false 10 (moves 2 10)=true := by decide +kernel
theorem ternaryNine : buckets false 10 (moves 3 9)=true := by decide +kernel

def edgeStock := moves 2 8 ++ moves 2 9 ++ moves 2 10
theorem binaryEdge : buckets true 10 edgeStock=true := by decide +kernel

end Distance.Catalog
