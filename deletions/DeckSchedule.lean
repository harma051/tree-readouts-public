import DeckRelay
namespace Deletion.Relay
open Tree Signal Hierarchy AnySize
variable {I : Type} {f : I → I → Nat}

abbrev Schedule (I : Type) := Nat → List (I → Bool)
def bits (s : Schedule I) (k : Nat) (x : I) := (s k).map (fun b => b x)
def count (s : Schedule I) : Nat → Nat
 | 0 => 0
 | k+1 => count s k+(s (k+1)).length

def Fits (s : Schedule I) (f : I → I → Nat) :=
 ∀ x y, x≠y → ∀ k, (k<f x y → bits s k x=bits s k y) ∧
   (k=f x y → bits s k x≠bits s k y)

def Safe (q : Nat) (x y : Tree) := ∀ n, 2^n≤q → Play.Online n x y

theorem onlineBlock {q m : Nat} {x y a b : Tree} (w : Safe q x y)
 (l : m≤q) (v : Safe m a b) {s t : List Bool} (e : s.length=t.length) :
 Safe m (block x y a s) (block x y b t) := by
 intro n h
 have u := w n (Nat.le_trans h l)
 induction s generalizing t with
 | nil => cases t with
   | nil => exact v n h
   | cons => simp at e
 | cons c s ih =>
   cases t with
   | nil => simp at e
   | cons d t => exact (ih (by simpa using e : s.length=t.length)).both (u.picks c d)

def Live (m : Nat) (a b : Tree) :=
 Agree m a b ∧ readout (gap m a b)≠0 ∧ Matched m a b ∧ Safe m a b

theorem extendLive {q m : Nat} {x y a b : Tree} {i j : Int}
 (g : Good q x y i) (w : Matched q x y) (o : Safe q x y) (hi : i≠0)
 (p : atZero a=mul j lineV) (hj : j≠0)
 {s t : List Bool} (len : s.length=t.length)
 (old : m<q → Live m a b) (same : m=q → a=b ∧ s≠t) (bound : m≤q) :
 Live m (block x y a s) (block x y b t) := by
 rcases Nat.eq_or_lt_of_le bound with rfl|lt
 · obtain ⟨rfl,ne⟩ := same rfl
   obtain ⟨u,v⟩ := send g p len
   refine ⟨u,?_,align w bound (Matched.same _ _) len,
     onlineBlock o bound (fun n _ => Play.Online.same n _) len⟩
   intro e
   rw [e,Int.mul_zero] at v
   have h : (digits s:Int)-digits t≠0 := fun a => ne (unique len (by omega))
   exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero hj (power hi _)) h) (detected _ g.live) v.symm
 · obtain ⟨h,n,z,tie⟩ := old lt
   obtain ⟨u,v⟩ := relay g lt h len
   exact ⟨u,by rw [v];exact Int.mul_ne_zero (power hi _) n,align w bound z len,
     onlineBlock o bound tie len⟩

theorem assemble (s : Schedule I) (p : Fits s f) (pos : ∀ x y, x≠y → 1≤f x y)
 (Q : Nat) :
 ∃ (T : I → Tree) (n : Nat) (j : Int), j≠0 ∧
 8*n ≤ 8+count s Q*(195*Q*Q) ∧
 (∀ x, vertices (T x)=n ∧ atZero (T x)=mul j lineV) ∧
 ∀ x y, x≠y → (Q<f x y → T x=T y) ∧ (f x y≤Q → Live (f x y) (T x) (T y)) := by
 induction Q with
 | zero =>
   refine ⟨fun _ => leaf,1,1,by decide,by simp [count],fun x => ⟨rfl,by rw [zeroFull];rfl⟩,?_⟩
   exact fun x y e => ⟨fun _ => rfl,fun l => False.elim (by have := pos x y e;omega)⟩
 | succ Q ih =>
   obtain ⟨T,n,j,hj,r,u,v⟩ := ih
   obtain ⟨x,y,i,g,w,o,e,z⟩ := buildOnline (Q+1) (by omega)
   have hi : i≠0 := by intro a; have l := g.scalar; rw [a] at l; revert l; decide
   let d := (s (Q+1)).length
   have len (a) : (bits s (Q+1) a).length=d := List.length_map _
   refine ⟨fun a => block x y (T a) (bits s (Q+1) a),n+d*(vertices x+1),j*(16*i)^d,
     Int.mul_ne_zero hj (power (Int.mul_ne_zero (by decide) hi) _),?_,?_,?_⟩
   · have a := upper (Q+1) (by omega) false
     rw [Nat.mul_assoc] at a
     have cost : 8*(vertices x+1) ≤ 195*(Q+1)*(Q+1) := by rw [Nat.mul_assoc 195];omega
     have extra := Nat.mul_le_mul_left d cost
     have past := Nat.mul_le_mul_left (count s Q)
       (Nat.mul_le_mul (Nat.mul_le_mul_left 195 (Nat.le_succ Q)) (Nat.le_succ Q))
     rw [count,Nat.add_mul,Nat.mul_add 8, Nat.mul_left_comm 8 d]
     simp only [Nat.succ_eq_add_one] at past
     unfold d at *
     omega
   · intro a
     rw [blockSize e,(u a).1,blockZero g (u a).2,len]
     exact ⟨rfl,rfl⟩
   · intro a b ne
     have t := p a b ne (Q+1)
     have old := v a b ne
     constructor
     · intro l
       dsimp only
       rw [old.1 (by omega),t.1 l]
     intro le
     exact extendLive g w o hi (u a).2 hj ((len a).trans (len b).symm)
       (fun h => old.2 (by omega)) (fun h => ⟨old.1 (by omega),t.2 h.symm⟩) le

theorem realize (s : Schedule I) (p : Fits s f) (pos : ∀ x y, x≠y → 1≤f x y)
 (Q : Nat) (bound : ∀ x y, x≠y → f x y≤Q) :
 ∃ (N : Nat) (T : Nat → I → Tree), 8*N ≤ 48+count s Q*(195*Q*Q) ∧
 (∀ k x, vertices (T k x)=N+k) ∧
 ∀ k x y, x≠y → certified (f x y) (T k x) (T k y) ∧
   score (f x y) (T k x) ≠ score (f x y) (T k y) ∧
   Safe (f x y) (T k x) (T k y) ∧
   ∀ r, 2^(r+1)≤f x y → Play.SameColors r (T k x) (T k y) := by
 obtain ⟨t,n,j,_,r,u,v⟩ := assemble s p pos Q
 refine ⟨n+5,fun k x => cap k (t x),by omega,fun k x => by rw [capSize,(u x).1],?_⟩
 intro k x y ne
 obtain ⟨h,d,w,tie⟩ := (v x y ne).2 (bound x y ne)
 have a : score (f x y) (cap k (t x)) ≠ score (f x y) (cap k (t y)) := by
   intro e
   have z := transfer h k
   rw [e,Int.sub_self] at z
   omega
 exact ⟨⟨exactLevel h k a,((w.extend _).extend _).protect⟩,a,fun n hn => ((tie n hn).extend _).extend _,
   fun n hn => Play.colors (((tie (n+1) hn).extend _).extend _)⟩

#print axioms realize
end Deletion.Relay
