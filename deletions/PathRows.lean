import FourPoint
import Trails
namespace Distance.Tree
open Classical Profile
noncomputable section
variable {V : Type} (T : Tree V) {x y z w : V}

def coords (x y z : V) : Edge := (T.d x z,T.d y z)
def line (x y z : V) := T.d x z+T.d y z=T.d x y
def axis (x y) := T.nodes.filter fun z => decide (T.line x y z)
def sides (x y) := T.nodes.filter fun z => !(decide (T.line x y z))
def extras (x y) := (T.sides x y).filter fun z => decide (T.d x z≠T.d y z)
def neutral (x y) := (T.sides x y).filter fun z => !(decide (T.d x z≠T.d y z))

theorem alongLine (x y : V) {a b} (h : a+b=T.d x y) :
 ∃ z, T.d x z=a ∧ T.d y z=b := by
 induction a generalizing x with
 | zero => exact ⟨x,(T.zero _ _).mpr rfl,by rw [T.sym]; omega⟩
 | succ a ih =>
   obtain ⟨u,c,d⟩ := T.step x y (fun e => by have := (T.zero _ _).mpr e; omega)
   obtain ⟨z,s,t⟩ := ih u (by omega)
   have := T.tri x u z
   have := T.tri x z y
   rw [T.sym z y] at this
   exact ⟨z,by omega,t⟩

theorem uniqueLine (a : T.line x y z) (b : T.line x y w) (h : T.d x z=T.d x w) :
 z=w := by
 have := T.fourPoint x y z w
 unfold line at *
 exact (T.zero _ _).mp (by omega)

theorem axisMem : z∈T.axis x y ↔ T.line x y z := by simp [axis,T.all]
theorem extrasMem : z∈T.extras x y ↔ ¬T.line x y z ∧ T.d x z≠T.d y z := by
 simp [extras,sides,T.all,and_comm]

theorem axisRows (x y) :
 ((T.axis x y).map (T.coords x y)).Perm
   ((List.range (T.d x y+1)).map (fun i => (i,T.d x y-i))) := by
 apply byMem
 · apply List.pairwise_map.mpr
   refine List.Pairwise.imp_of_mem ?_ (show (T.axis x y).Nodup from
     List.Nodup.sublist List.filter_sublist T.once)
   intro a b i j ne e
   exact ne (T.uniqueLine (T.axisMem.mp i) (T.axisMem.mp j) (Prod.mk.inj e).1)
 · exact List.Pairwise.map _ (by intro a b ne e; exact ne (Prod.mk.inj e).1) List.nodup_range
 rintro ⟨a,b⟩
 constructor
 · intro p
   obtain ⟨z,i,e⟩ := List.mem_map.mp p
   obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
   have h := T.axisMem.mp i
   unfold line at h
   exact List.mem_map.mpr ⟨_,List.mem_range.mpr (show T.d x z<T.d x y+1 by omega),
     Prod.ext rfl (show T.d x y-T.d x z=T.d y z by omega)⟩
 · intro p
   obtain ⟨i,g,e⟩ := List.mem_map.mp p
   have := List.mem_range.mp g
   obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
   obtain ⟨z,s,t⟩ := T.alongLine x y (show i+(T.d x y-i)=T.d x y by omega)
   exact List.mem_map.mpr ⟨z,T.axisMem.mpr (by unfold line; omega),Prod.ext s t⟩

theorem axisFlip (x y) :
 ((T.axis x y).map (T.coords x y)).Perm ((T.axis x y).map (T.coords y x)) := by
 have k : T.axis x y=T.axis y x := by
   unfold axis
   apply List.filter_congr
   intro z _
   apply Bool.eq_iff_iff.mpr
   simp only [decide_eq_true_eq,line,T.sym x y,Nat.add_comm (T.d x z)]
 apply (T.axisRows x y).trans
 conv => rhs; rw [k]
 rw [T.sym x y]
 exact (T.axisRows y x).symm

theorem parts (x y) :
 (T.nodes).Perm ((T.axis x y ++ T.neutral x y) ++ T.extras x y) := by
 rw [List.append_assoc]
 have i : (T.axis x y ++ T.sides x y).Perm T.nodes := List.filter_append_perm _ _
 have j : (T.extras x y ++ T.neutral x y).Perm (T.sides x y) := List.filter_append_perm _ _
 exact i.symm.trans ((j.symm.trans List.perm_append_comm).append_left _)

theorem extrasFit (x y) : Fit (T.d x y) ((T.extras x y).map (T.coords x y)) := by
 intro a b i
 obtain ⟨z,v,e⟩ := List.mem_map.mp i
 obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
 obtain ⟨h,g⟩ := T.extrasMem.mp v
 unfold line at h
 have t := T.tri x z y
 rw [T.sym z y] at t
 have f := T.offParity x y z
 obtain ⟨w,k,l⟩ := T.closer (show T.d x y<T.d x z+T.d y z by omega)
 refine ⟨by omega,by omega,g,f,?_⟩
 by_cases q : T.d x z+T.d y z=T.d x y+2
 · exact .inl q
 exact .inr (List.mem_map.mpr ⟨w,T.extrasMem.mpr (by unfold line; omega),
   Prod.ext (show T.d x w=T.d x z-1 by omega) (show T.d y w=T.d y z-1 by omega)⟩)

end
end Distance.Tree
