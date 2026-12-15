import Pieces
namespace Distance.Piece
variable {P Q : Piece} {k : Nat}

def Tight (P : Piece) := ∀ x y, P.ht x=0 → P.d x y=P.ht y

theorem tight (P : Piece) : P.plant.Tight := by
 intro x y; cases x <;> cases y <;> simp [plant]

theorem Sound.basicMix (p : P.Sound) (q : Q.Sound) (pos : 1≤k)
 (l : k=1 → P.Tight) (r : k=1 → Q.Tight) : (P.mix Q k).Basic := by
 constructor
 · apply List.pairwise_append.mpr
   refine ⟨List.Pairwise.map Sum.inl (fun _ _ ne h => ne (Sum.inl.inj h)) p.once,
     List.Pairwise.map Sum.inr (fun _ _ ne h => ne (Sum.inr.inj h)) q.once,?_⟩
   intro x u y v
   obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
   obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
   simp
 · intro x; cases x <;> simp [mix,p.all,q.all]
 · intro x y; cases x <;> cases y <;> simp [mix,p.zero,q.zero] <;> omega
 · intro x y; cases x <;> cases y <;> simp only [mix] <;>
     first | apply p.sym | apply q.sym | omega
 · intro x y z
   rcases x with x|x <;> rcases y with y|y <;> rcases z with z|z <;> simp only [mix]
   · exact p.tri _ _ _
   · have := p.lip x y; omega
   · have := p.bound x z; omega
   · have := q.lip z y; rw [q.sym z y] at this; omega
   · have := p.lip z y; rw [p.sym z y] at this; omega
   · have := q.bound x z; omega
   · have := q.lip x y; omega
   · exact q.tri _ _ _
 · intro x y u v a b ne
   rcases x with x|x <;> rcases y with y|y <;> rcases u with u|u <;> rcases v with v|v <;>
     simp only [mix,ne_eq,Sum.inl.injEq,Sum.inr.injEq] at a b ne ⊢
   · exact p.split _ _ _ _ a b ne
   · have := l (by omega) x y (by omega); omega
   · have := l (by omega) x y (by omega); omega
   · have := r (by omega) u v (by omega); exact False.elim (ne ((q.zero u v).mp (by omega)))
   · have := p.down _ _ _ a b ne; omega
   · have := p.grow x u (by omega) a; omega
   · have := p.grow x v (by omega) b; omega
   · have := r (by omega) u v (by omega); exact False.elim (ne ((q.zero u v).mp (by omega)))
   · have := l (by omega) u v (by omega); exact False.elim (ne ((p.zero u v).mp (by omega)))
   · have := q.grow x v (by omega) b; omega
   · have := q.grow x u (by omega) a; omega
   · have := q.down _ _ _ a b ne; omega
   · have := l (by omega) u v (by omega); exact False.elim (ne ((p.zero u v).mp (by omega)))
   · have := r (by omega) x y (by omega); omega
   · have := r (by omega) x y (by omega); omega
   · exact q.split _ _ _ _ a b ne

theorem Sound.forest (p : P.Sound) (q : Q.Sound) : (P.mix Q 2).Sound := by
 refine ⟨p.basicMix q (by decide) (by simp) (by simp),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro x y; cases x <;> cases y <;> simp only [mix,Sum.elim_inl,Sum.elim_inr] <;>
     first | apply p.lip | apply q.lip | omega
 · intro x y; cases x <;> cases y <;> simp only [mix,Sum.elim_inl,Sum.elim_inr] <;>
     first | apply p.bound | apply q.bound | omega
 · rintro (x|x)
   · rcases p.up x with h|⟨z,e,h⟩
     · exact Or.inl h
     · exact Or.inr ⟨.inl z,e,h⟩
   · rcases q.up x with h|⟨z,e,h⟩
     · exact Or.inl h
     · exact Or.inr ⟨.inr z,e,h⟩
 · intro x u v a b ne
   cases x <;> cases u <;> cases v <;>
     simp only [mix,Sum.elim_inl,Sum.elim_inr,ne_eq,Sum.inl.injEq,Sum.inr.injEq] at a b ne ⊢ <;>
     first | exact p.down _ _ _ a b ne | exact q.down _ _ _ a b ne | omega
 · rintro (x|x) (y|y) ne
   · rcases p.step x y (fun e => ne (congrArg Sum.inl e)) with ⟨z,e,h⟩|g
     · exact Or.inl ⟨.inl z,e,h⟩
     · exact Or.inr g
   · rcases p.up x with h|⟨z,e,h⟩
     · right; simp [mix,h]
     · exact Or.inl ⟨.inl z,e,by simp only [mix]; omega⟩
   · rcases q.up x with h|⟨z,e,h⟩
     · right; simp [mix,h]
     · exact Or.inl ⟨.inr z,e,by simp only [mix]; omega⟩
   · rcases q.step x y (fun e => ne (congrArg Sum.inr e)) with ⟨z,e,h⟩|g
     · exact Or.inl ⟨.inr z,e,h⟩
     · exact Or.inr g
 · intro x y a
   cases x <;> cases y <;> simp only [mix,Sum.elim_inl,Sum.elim_inr] at * <;>
     first | exact p.branch _ _ a | exact q.branch _ _ a | omega
 · intro x y z a b c
   rcases x with x|x <;> cases y <;> rcases z with z|z <;>
     simp only [mix,Sum.elim_inl,Sum.elim_inr] at * <;> try omega
   · exact p.away _ _ _ a b c
   · have := p.grow x z a c; omega
   · have := q.grow x z a c; omega
   · exact q.away _ _ _ a b c
 · intro x y z a b ne
   cases x <;> cases y <;> cases z <;>
     simp only [mix,Sum.elim_inl,Sum.elim_inr,ne_eq,Sum.inl.injEq,Sum.inr.injEq] at * <;>
     first | exact p.separate _ _ _ a b ne | exact q.separate _ _ _ a b ne | omega
 · intro x y a b
   cases x <;> cases y <;> simp only [mix,Sum.elim_inl,Sum.elim_inr] at * <;>
     first | exact p.grow _ _ a b | exact q.grow _ _ a b | omega
end Distance.Piece
