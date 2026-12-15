import Signals
namespace WalkTree
open TreeReadout T Wire

variable [Layout]

def reference (h : Nat) : Nat → Pulse
  | 0 => ⟨1,arm h 0⟩
  | k+1 => (reference h k).next

def B (h : Nat) := (reference h (h+1)).s.p

/-- A common trajectory with the matched setting at every switch. -/
def base (h d : Nat) : Nat → Board
  | 0 => start h 0 d
  | k+1 => advance [] 0 (base h d k)

def tree (h : Nat) (w : List Bool) := build w (start h 0 w.length)

theorem branch_ones (h k : Nat) : ones (branch h k) = branch h k := by
  induction h generalizing k with
  | zero => simp only [branch]; split <;> rfl
  | succ h ih => simp only [branch,ones,ih]

omit [Layout] in
theorem fresh_leg (h : Nat) : fresh (leg h) = leg h := by
  induction h <;> simp_all [fresh,leg]

theorem start_blank (h q d : Nat) : (start h q d).map Block.blank = start h q d := by
  induction d generalizing q with
  | zero => rfl
  | succ d ih =>
    simp only [start,List.map_cons,ih,Block.blank,lane,Lane.blank,arm,Side.blank,
      branch_ones,fresh_leg]

theorem base_shape (h d k : Nat) : (base h d k).map Block.blank = start h 0 d := by
  induction k with
  | zero => exact start_blank _ _ _
  | succ k ih => rw [base,same_shape,ih]

theorem base_len (h d k : Nat) : (base h d k).length = d := by
  have st (q d : Nat) : (start h q d).length = d := by
    induction d generalizing q <;> simp_all [start]
  rw [← List.length_map (f := Block.blank),base_shape,st]

theorem sync_base (h d k n : Nat) (cap : 2*d ≤ slots h + 1) (time : k+n=h+1) :
    Bank n (reference h k) 0 (base h d k) := by
  induction k generalizing n with
  | zero =>
    rw [show n = h+1 by omega]
    exact initial h 0 d (by omega)
  | succ k ih =>
    exact (bank_step [] [] 0 (ih (n+1) (by omega))).2

theorem early (h d : Nat) (w : List Bool) (len : w.length = d)
    (cap : 2*d ≤ slots h + 1) (k : Nat) (time : k ≤ h+1) :
    walk (tree h w) k = build w (base h d k) := by
  induction k with
  | zero => rw [walk,tree,len,compile_ones,start_blank,base]
  | succ k ih =>
    have e := sync_base h d k (h-k+1) cap (by omega)
    rw [walk,ih (by omega),compile_tick,(bank_step w [] 0 e).1,base]

theorem late (h d : Nat) (w : List Bool) (len : w.length = d)
    (cap : 2*d ≤ slots h + 1) :
    walk (tree h w) (h+2) = build w (advance w 0 (base h d (h+1))) := by
  rw [walk,early h d w len cap (h+1) (by omega),compile_tick]

omit [Layout] in
theorem pair_final {p : Pulse} {q : Nat} {x : Block} (r s : Nat)
    (h : Ready 0 p q x) (bit : Bool) :
    let y := x.up bit r s
    let u := p.s.p + q
    y.a.c = u + (if bit then u else u+1) ∧
    y.b.c = u+1 + (if bit then u+1 else u) ∧
    y.bg = (x.up true r s).bg ∧
    x.stat (· * ·) y = x.stat (· * ·) (x.up true r s) := by
  simp only [Ready,Sync,Signal] at h
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ := h
  cases bit <;> simp [Block.up,Block.weave,Lane.up,Block.bg,Block.stat,Lane.stat,
    a,b,c,d,e,f,Nat.mul_add] <;> omega

omit [Layout] in
theorem final_step (p : Pulse) (q : Nat) (s : Board) (r : Nat) (w : List Bool)
    (len : w.length = s.length) (hb : Bank 0 p q s) :
    cList (advance w r s) = centers (p.s.p + q) w ∧
    back (advance w r s) = back (advance [] r s) ∧
    stats (· * ·) s (advance w r s) = stats (· * ·) s (advance [] r s) := by
  induction s generalizing q r w with
  | nil =>
    have : w = [] := by simpa using len
    subst w
    exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    cases w with
    | nil => simp at len
    | cons a w =>
      rw [Bank] at hb
      obtain ⟨hc,hd,he⟩ := ih (q+2) x.b.top w (by simpa using len) hb.2
      have m := pair_final r (top xs) hb.1 a
      simp only [advance,List.headD_cons,List.headD_nil,List.tail_cons,List.tail_nil,
        cList,back,stats,m.1,m.2.1,m.2.2.1,m.2.2.2,hc,hd,he]
      cases a <;> simp [centers,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem pattern (h d : Nat) (w : List Bool) (len : w.length = d)
    (cap : 2*d ≤ slots h + 1) :
    (scores (tree h w) (h+2)).Perm (centers (B h) w ++ back (base h d (h+2))) := by
  have e := final_step (reference h (h+1)) 0 (base h d (h+1)) 0 w
    (by rw [base_len,len]) (sync_base _ _ _ _ cap rfl)
  rw [scores,late h d w len cap,base]
  have u := hist w (advance w 0 (base h d (h+1)))
  rw [e.1,e.2.1,Nat.add_zero] at u
  exact u

theorem early_hist (h d : Nat) (x y : List Bool) (lx : x.length = d) (ly : y.length = d)
    (cap : 2*d ≤ slots h + 1) (k : Nat) (hk : k ≤ h+1) :
    (scores (tree h x) k).Perm (scores (tree h y) k) := by
  rw [scores,scores,early h d x lx cap k hk,early h d y ly cap k hk]
  exact (hist _ _).trans (hist _ _).symm

theorem same_total (h d : Nat) (x y : List Bool) (lx : x.length = d) (ly : y.length = d)
    (cap : 2*d ≤ slots h + 1) (r : Nat) (hr : r ≤ 2*(h+2)-1) :
    (scores (tree h x) r).sum = (scores (tree h y) r).sum := by
  have shape (i j : Nat) : (base h d i).map Block.blank = (base h d j).map Block.blank := by
    rw [base_shape,base_shape]
  by_cases lastRound : r = h+1 + (h+2)
  · have final (w : List Bool) (len : w.length = d) :
        (scores (tree h w) r).sum = stats (· * ·) (base h d (h+1)) (base h d (h+2)) := by
      rw [lastRound,split,early h d w len cap _ (by omega),late h d w len cap,
        compile_stat _ _ _ _ (by rw [same_shape])]
      exact (final_step (reference h (h+1)) 0 (base h d (h+1)) 0 w
        (by rw [base_len,len]) (sync_base _ _ _ _ cap rfl)).2.2
    rw [final x lx,final y ly]
  · let i := min r (h+1)
    let j := r-i
    have h1 : i ≤ h+1 := Nat.min_le_right _ _
    have h2 : j ≤ h+1 := by unfold j i; omega
    have hij : r = i + j := by unfold j i; omega
    rw [hij,split,split,
      early h d x lx cap _ h1,early h d x lx cap _ h2,
      early h d y ly cap _ h1,early h d y ly cap _ h2,
      compile_stat _ x _ _ (shape i j),compile_stat _ y _ _ (shape i j)]

theorem all_dimensions (h : Nat) (x y : List Bool) (len : x.length = y.length)
    (cap : 2*x.length ≤ slots h + 1) :
    let t := h+2
    let X := scores (tree h x) t
    let Y := scores (tree h y) t
    D X Y = 2 * ham x y ∧
    cost (readout (B h) X x.length) (readout (B h) Y x.length) = D X Y ∧
    (∀ k < t, (scores (tree h x) k).Perm (scores (tree h y) k)) ∧
    (∀ r ≤ 2*t-1, (scores (tree h x) r).sum = (scores (tree h y) r).sum) := by
  have px := pattern h x.length x rfl cap
  have py := pattern h x.length y len.symm cap
  exact ⟨cube _ _ x y len px py,isometry _ _ x y len px py,
    fun k hk => early_hist h _ x y rfl len.symm cap k (by omega),
    same_total h _ x y rfl len.symm cap⟩

end WalkTree
