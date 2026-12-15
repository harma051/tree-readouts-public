import Cube
namespace HC
open T

def pairs : List T → List T
 | [] => []
 | a::as => ((a::as).map (n a)) ++ pairs as

def bank : Nat → List T
 | 0 => []
 | 1 => [leaf,n leaf leaf]
 | r+2 => pairs (bank (r+1))

theorem triangular (l : List T) : 2*(pairs l).length = l.length*(l.length+1) := by
 induction l with
 | nil => rfl
 | cons a l ih =>
   rw [pairs,List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.mul_add l.length]
   omega

theorem growth (r : Nat) : r+2 ≤ (bank (r+1)).length := by
 induction r with
 | zero => decide
 | succ r ih =>
   rw [bank]
   have h := triangular (bank (r+1))
   generalize (bank (r+1)).length = p at *
   have j := Nat.mul_le_mul_left p (show 2≤p by omega)
   rw [Nat.mul_add] at h
   omega

theorem fromPairs {l : List T} {u} (h : u ∈ pairs l) :
 ∃ a ∈ l, ∃ b ∈ l, u = n a b := by
 induction l with
 | nil => simp [pairs] at h
 | cons a l ih =>
   rw [pairs,List.mem_append] at h
   rcases h with p|p
   · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp p
     exact ⟨a,by simp,b,hb,rfl⟩
   · obtain ⟨b,hb,c,hc,rfl⟩ := ih p
     exact ⟨b,by simp [hb],c,by simp [hc],rfl⟩

theorem valid (r : Nat) : ∀ u ∈ bank r, Tag r u := by
 match r with
 | 0 => simp [bank]
 | 1 =>
   intro u h
   simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with rfl|rfl
   · exact .l
   · exact .f
 | r+2 =>
   intro u h
   rw [bank] at h
   obtain ⟨a,p,b,q,rfl⟩ := fromPairs h
   exact .grow (valid _ a p) (valid _ b q)

def Unique (k : Nat) (l : List T) := l.Pairwise (fun a b => cut k a ≠ cut k b)
theorem uniquePairs {k l} (h : Unique k l) : Unique (k+1) (pairs l) := by
 induction l with
 | nil => exact .nil
 | cons a l ih =>
   have hh := List.pairwise_cons.mp h
   rw [Unique,pairs,List.pairwise_append]
   refine ⟨List.pairwise_map.mpr (List.Pairwise.imp ?_ h),ih hh.2,?_⟩
   · intro b c ne eq
     rw [cut,cut] at eq
     exact ne (by have := ji eq; omega)
   · intro b hb c hc eq
     obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
     obtain ⟨d,p,f,q,rfl⟩ := fromPairs hc
     rw [cut,cut] at eq
     rcases ji eq with e|e
     · exact hh.1 d p e.1
     · exact hh.1 f q e.1

theorem uniqueBank (r : Nat) : Unique (r+1) (bank r) := by
 match r with
 | 0 => exact .nil
 | 1 => unfold Unique; decide
 | r+2 => exact uniquePairs (uniqueBank (r+1))

theorem available (d : Nat) : ∃ r : Nat, 2≤r ∧ d≤(bank r).length :=
 ⟨d+2,by omega,Nat.le_trans (by omega : d ≤ d+1+2) (growth (d+1))⟩

theorem selectTags {r d} (h : d≤(bank r).length) :
 let us := (bank r).take d
 us.length = d ∧ Unique (r+1) us ∧ (∀ u ∈ us, Tag r u) := by
 have s := List.take_sublist d (bank r)
 exact ⟨by simp [Nat.min_eq_left h],List.Pairwise.sublist s (uniqueBank r),
   fun u hu => valid r u (s.subset hu)⟩
end HC
