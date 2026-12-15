import Std
namespace Deletion.Codes

/-- Unordered pairs with repetition from 00, 01, 10, 11 in that order. -/
inductive Symbol where
 | aa | ab | ac | ad | bb | bc | bd | cc | cd | dd
 deriving DecidableEq, Repr

def unpack : Symbol → (Bool × Bool) × (Bool × Bool)
 | .aa => ((false,false),(false,false))
 | .ab => ((false,false),(false,true))
 | .ac => ((false,false),(true,false))
 | .ad => ((false,false),(true,true))
 | .bb => ((false,true),(false,true))
 | .bc => ((false,true),(true,false))
 | .bd => ((false,true),(true,true))
 | .cc => ((true,false),(true,false))
 | .cd => ((true,false),(true,true))
 | .dd => ((true,true),(true,true))

inductive Stage where
 | row | col | link
 deriving DecidableEq

def paint : Stage → Symbol → Nat
 | .row,s => (unpack s).1.1.toNat + (unpack s).2.1.toNat
 | .col,s => (unpack s).1.2.toNat + (unpack s).2.2.toNat
 | .link,s => if s=.ad then 1 else 0

theorem sorted (s t : Symbol) (e : paint .row s=paint .row t) :
 (unpack s).1.1=(unpack t).1.1 ∧ (unpack s).2.1=(unpack t).2.1 := by
 cases s <;> cases t <;> revert e <;> decide

theorem options (s t : Symbol) (e : paint .row s=paint .row t) (f : paint .col s=paint .col t) :
 s=t ∨ (s=.ad ∧ t=.bc) ∨ (s=.bc ∧ t=.ad) := by
 cases s <;> cases t <;> revert e f <;> decide

abbrev Word := List Symbol

def before (j : Stage) (s t : Word) :=
 (j≠.row → s.map (paint .row)=t.map (paint .row)) ∧
 (j=.link → s.map (paint .col)=t.map (paint .col))

theorem determined {s t : Word} (h : before .link s t)
 (e : s.map (paint .link)=t.map (paint .link)) : s=t := by
 induction s generalizing t with
 | nil => cases t <;> simp_all
 | cons a s ih =>
   cases t with
   | nil => simp at e
   | cons b t =>
     have p := h.1 (by decide)
     have r := h.2 rfl
     simp only [List.map_cons,List.cons.injEq] at p r e
     have u := ih ⟨fun _ => p.2,fun _ => r.2⟩ e.2
     rcases options _ _ p.1 r.1 with eq|⟨rfl,rfl⟩|⟨rfl,rfl⟩
     · rw [eq,u]
     · exact False.elim ((by decide : paint .link .ad ≠ paint .link .bc) e.1)
     · exact False.elim ((by decide : paint .link .bc ≠ paint .link .ad) e.1)

def number (j : Stage) : Word → Nat
 | [] => 0
 | a::s => number j s + 16^s.length * paint j a

theorem bound (j : Stage) (s : Word) : number j s < 16^s.length := by
 induction s with
 | nil => simp [number]
 | cons a s ih =>
   have p : paint j a ≤ 2 := by cases j <;> cases a <;> decide
   have := Nat.mul_le_mul_left (16^s.length) p
   rw [number,List.length_cons,Nat.pow_succ]
   omega

theorem unique {s t : Word} {j : Stage} (len : s.length=t.length)
 (h : number j s = number j t) : s.map (paint j)=t.map (paint j) := by
 induction s generalizing t with
 | nil => cases t <;> simp_all
 | cons a s ih =>
   cases t with
   | nil => simp at len
   | cons b t =>
     have e : s.length=t.length := by simpa using len
     have x := bound j s
     have y := bound j t
     rw [number,number,e] at h
     rw [e] at x
     have z : paint j a=paint j b := by
       apply Classical.byContradiction; intro ne
       rcases Nat.lt_or_gt_of_ne ne with p|p
       · have := Nat.mul_le_mul_left (16^t.length) (show paint j a+1 ≤ paint j b by omega)
         rw [Nat.mul_succ] at this; omega
       · have := Nat.mul_le_mul_left (16^t.length) (show paint j b+1 ≤ paint j a by omega)
         rw [Nat.mul_succ] at this; omega
     rw [z] at h
     rw [List.map_cons,List.map_cons,z,ih e (by omega)]

end Deletion.Codes
