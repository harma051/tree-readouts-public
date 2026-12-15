import SilentSeed
namespace Distance.Piece
open Tree
variable {D n N M d x y : Nat} {P Q R S : Piece} {b : Bool}

theorem shortDiff (u : x≤1) (e : ¬(P.tops d).Perm (Q.tops d)) :
 ¬((P.stem x).tops (d+1)).Perm ((Q.stem x).tops (d+1)) := by
 rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
 · exact distinctNext e
 · exact distinctPlant e

def joinSize (N M x y : Nat) := 2*N+2*M+2+2*(x+y)

def stemWidth (w x : Nat) := if x=0 then w else 1

variable {w : Nat}

theorem adjustedCap (a : P.Capacity w D) (ok : w ≤ D) (v : x ≤ 1) :
    (P.stem x).Capacity (stemWidth w x) D := by
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
  · exact a
  · exact a.planted ok

theorem Duo.next (a : Duo D n N d b P Q w) (g : Duo D n M d false R S)
 (lo : 2≤D) (room : w≤D) (ok : stemWidth w x+ports y≤D) (f : x≤1) (h : y≤1) :
 Duo D (n+1) (joinSize N M x y) (d+2) b
   ((P.stem x).rectangle (Q.stem x) (R.stem y) (S.stem y) 2)
   ((P.stem x).rectangle (Q.stem x) (S.stem y) (R.stem y) 2) := by
 have l := stemSound a.left x
 have r := stemSound a.right x
 have t := stemSound g.left y
 have u := stemSound g.right y
 have A := adjustedCap a.capL room f
 have B := adjustedCap a.capR room f
 have C := stemCap g.capL lo y
 have F := stemCap g.capR lo y
 obtain ⟨k,p,q⟩ := a.tall
 obtain ⟨j,v,w⟩ := g.tall
 have z := stemTall p x
 have z' := stemTall q x
 have o := stemTall v y
 have o' := stemTall w y
 refine ⟨(l.forest t).planted.forest (r.forest u).planted,
   (l.forest u).planted.forest (r.forest t).planted,
   ⟨_,(tallMax z o).planted.mixed (tallMax z' o').planted 2,
    (tallMax z o').planted.mixed (tallMax z' o).planted 2⟩,
   ((A.mix C).planted ok).mix ((B.mix F).planted ok),
   ((A.mix F).planted ok).mix ((B.mix C).planted ok),?_,?_,
   (stemFits a.fits x).rectangle (stemFits g.fits y) 2,
   rectangleDistinct (shortDiff f a.diff) (shortDiff h g.diff) (by decide : 1≤2),?_⟩
 · simp only [rectangle,box,mix,plant,List.length_append,List.length_cons,List.length_map,
     stemSize,a.sizeL,a.sizeR,g.sizeL,g.sizeR,joinSize];omega
 · simp only [rectangle,box,mix,plant,List.length_append,List.length_cons,List.length_map,
     stemSize,a.sizeL,a.sizeR,g.sizeL,g.sizeR,joinSize];omega
 · intro K
   obtain ⟨i,c,e,s⟩ := a.sig K
   obtain ⟨m,z,_,t⟩ := g.sig K
   refine ⟨_,_,?_,(s.stem x).mixed (t.stem y)⟩
   intro yes
   obtain ⟨bound,rfl⟩ := e yes
   exact ⟨by omega,by simp⟩

def SilentAt {V W : Type} (D r N : Nat) (T : Tree V) (U : Tree W) :=
 T.nodes.length=N ∧ U.nodes.length=N ∧
 (∀ x, T.deg x≤D+1) ∧ (∀ y, U.deg y≤D+1) ∧
 T.Alike U r ∧ T.Same U r ∧ ¬T.Isomorphic U ∧ ∀ k, T.trace k=U.trace k

def SilentPair (D r N : Nat) :=
 ∃ (V W : Type) (T : Tree V) (U : Tree W), SilentAt D r N T U

theorem fixedQuiet (a : Duo D n N d true P Q w) (g : Duo D n M d false R S)
 (lo : 2≤D) (room : w≤D) (ok : stemWidth w x+ports y≤D) (f : x≤1) (h : y≤1) :
 SilentAt D (n+1) (joinSize N M x y)
   (tree ((stemSound a.left x).forest (stemSound g.left y))
     ((stemSound a.right x).forest (stemSound g.right y)))
   (tree ((stemSound a.left x).forest (stemSound g.right y))
     ((stemSound a.right x).forest (stemSound g.left y))) := by
 have l := (stemSound a.left x).forest (stemSound g.left y)
 have r := (stemSound a.right x).forest (stemSound g.right y)
 have t := (stemSound a.left x).forest (stemSound g.right y)
 have u := (stemSound a.right x).forest (stemSound g.left y)
 have A := adjustedCap a.capL room f
 have B := adjustedCap a.capR room f
 have C := stemCap g.capL lo y
 have F := stemCap g.capR lo y
 obtain ⟨k,p,q⟩ := a.tall
 obtain ⟨j,v,w⟩ := g.tall
 have z := stemTall p x
 have z' := stemTall q x
 have o := stemTall v y
 have o' := stemTall w y
 have law := fitsIff l r t u (tallMax z o) (tallMax z' o') (tallMax z o') (tallMax z' o)
 have c := (law _).mpr ((stemFits a.fits x).rectangle (stemFits g.fits y) 1)
 refine ⟨?_,?_,
   cappedLe ok l r (A.mix C) (B.mix F),cappedLe ok t u (A.mix F) (B.mix C),c,?_,?_,?_⟩
 · change (((P.stem x).mix (R.stem y) 2).linked ((Q.stem x).mix (S.stem y) 2)).nodes.length=_
   simp only [linked,mix,plant,List.length_append,List.length_cons,List.length_map,
     stemSize,a.sizeL,a.sizeR,g.sizeL,g.sizeR,joinSize];omega
 · change (((P.stem x).mix (S.stem y) 2).linked ((Q.stem x).mix (R.stem y) 2)).nodes.length=_
   simp only [linked,mix,plant,List.length_append,List.length_cons,List.length_map,
     stemSize,a.sizeL,a.sizeR,g.sizeL,g.sizeR,joinSize];omega
 · obtain ⟨m,b⟩ := c
   exact ⟨m,fun z => (b z).weaken⟩
 · intro iso
   apply rectangleDistinct (shortDiff f a.diff) (shortDiff h g.diff) (by decide : 1≤1)
   exact topMatch (basicLinked l r) (basicLinked t u) ((law _).mp (preserved iso _))
 · intro K
   obtain ⟨i,c,m,e⟩ := a.sig K
   obtain ⟨j,b,_,p⟩ := g.sig K
   have := (m rfl).1
   have v := mixedTrace (e.stem x) (p.stem y)
     (stemSound a.left x) (stemSound a.right x) (stemSound g.left y) (stemSound g.right y)
     l r t u
   exact Int.sub_eq_zero.mp (v.1 _ (by omega))

theorem finishQuiet (a : Duo D n N d true P Q w) (g : Duo D n M d false R S)
 (lo : 2≤D) (room : w≤D) (ok : stemWidth w x+ports y≤D) (f : x≤1) (h : y≤1) :
 SilentPair D (n+1) (joinSize N M x y) :=
 ⟨_,_,_,_,fixedQuiet a g lo room ok f h⟩

#print axioms Duo.next
#print axioms finishQuiet
end Distance.Piece
