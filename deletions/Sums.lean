import Marginal
namespace Deletion.Sums
open Tree Signal Hierarchy Codes

variable {x y u w : Tree} {a b : Nat} {i j : Int}

def baseV (i j) := bil (mul i unitV) (mul j unitV)
def branch (x y u w : Tree) (s : Bool × Bool) :=
 node (pick x y s.1) (pick u w s.2)
def piece (x y u w : Tree) (s : Symbol) :=
 norm (node (branch x y u w (unpack s).2) (branch x y u w (unpack s).1))

def atLevel (a b : Nat) : Stage → Nat
 | .row => a
 | .col => b
 | .link => a+b

def strength (x y u w : Tree) (a b : Nat) (i j : Int) : Stage → Int
 | .row => response (baseV i j) (bil (gap a x y) (mul j unitV))
 | .col => response (baseV i j) (bil (gap b u w) (mul i unitV))
 | .link => test (gap (a+b) (piece x y u w .ad) (piece x y u w .bc))

theorem branchZero (p : Good a x y i) (r : Good b u w j) (s) :
 atZero (branch x y u w s)=baseV i j := by
 rw [branch,zeroNode,chosen p,chosen r]; rfl

theorem pieceZero (p : Good a x y i) (r : Good b u w j) (s) :
 atZero (piece x y u w s)=mul (mass i j) unitV :=
 normZero (chosen p _) (chosen p _) (chosen r _) (chosen r _)

theorem pieceSize (e : vertices x=vertices y) (f : vertices u=vertices w) (s) :
 vertices (piece x y u w s)+1=2*(vertices x+1)+2*(vertices u+1)+5 := by
 have g (v) : vertices (pick x y v)=vertices x := by cases v; exact e.symm; rfl
 have h (v) : vertices (pick u w v)=vertices u := by cases v; exact f.symm; rfl
 simp only [piece,norm,branch,vertices,g,h,show vertices tip=3 by rfl]
 omega

theorem live (p : Good a x y i) (r : Good b u w j) (s) : strength x y u w a b i j s ≠ 0 := by
 cases s
 · exact visible p r.scalar
 · rw [strength,baseV,symmetric (mul i unitV)]
   exact visible r p.scalar
 · exact detected _ (nextGood p r).live

def bit (late : Bool) (s : Bool × Bool) := if late then s.2 else s.1
def stageOf (late : Bool) : Stage := if late then .col else .row

theorem branchLaw (p : Good a x y i) (r : Good b u w j) (h : a<b)
 (late : Bool) (s t : Bool × Bool) (e : late=true → s.1=t.1) :
 let n := atLevel a b (stageOf late)
 Agree n (branch x y u w s) (branch x y u w t) ∧
 response (baseV i j) (gap n (branch x y u w s) (branch x y u w t)) =
 ((↑(bit late s).toNat : Int)-(bit late t).toNat)*strength x y u w a b i j (stageOf late) := by
 cases late
 · have f := (nextAgree p s.1 t.1).1
   obtain ⟨g,z⟩ := earlier (nextAgree r s.2 t.2).1 h
   refine ⟨chain (lhs f _) (rhs g _),?_⟩
   simp only [branch,stageOf,Bool.false_eq_true,if_false,atLevel,bit,strength]
   rw [twoChanges f g,linear,chosen r,signed,z]
   simp [response,shape,test,bil]
 · have f := (nextAgree r s.2 t.2).1
   obtain ⟨g,z⟩ := fixedGap b (pick x y t.1)
   have ht := e rfl
   simp only [branch,stageOf,if_true,atLevel,bit,strength]
   rw [ht]
   refine ⟨rhs f _,?_⟩
   rw [twoChanges g f,linear,chosen p,z,signed]
   simp [response,shape,test,bil]

theorem firstTwo (p : Good a x y i) (r : Good b u w j) (h : a<b)
 (late : Bool) (s t : Symbol) (e : late=true → paint .row s=paint .row t) :
 let k := stageOf late
 let n := atLevel a b k
 Agree n (piece x y u w s) (piece x y u w t) ∧
 test (gap n (piece x y u w s) (piece x y u w t)) =
 ((paint k s : Int)-paint k t)*strength x y u w a b i j k := by
 obtain ⟨f,v⟩ := branchLaw p r h late (unpack s).2 (unpack t).2 (fun l => (sorted _ _ (e l)).2)
 obtain ⟨g,z⟩ := branchLaw p r h late (unpack s).1 (unpack t).1 (fun l => (sorted _ _ (e l)).1)
 have m := chain (lhs f _) (rhs g _)
 refine ⟨lhs (lhs m _) _,?_⟩
 unfold piece
 rw [throughNorm m,twoChanges f g,branchZero p r,branchZero p r]
 have eq (l k t) : test (shape (plus (bil l t) (bil k t))) = response t l+response t k := by
   rw [←bilPlus]; exact linear _ _ _
 rw [eq,v,z]
 have code (s) : paint (stageOf late) s =
   (bit late (unpack s).1).toNat + (bit late (unpack s).2).toNat := by cases late <;> rfl
 rw [code,code]
 simp only [Int.natCast_add,Int.sub_mul,Int.add_mul]
 omega

theorem lastTwo {n} {X Y : Tree} (h : Agree n X Y) :
 Agree n Y X ∧ test (gap n Y X) = (0-1)*test (gap n X Y) := by
 constructor
 · intro f g e; have t := h f g e; unfold diff at t ⊢; omega
 · simp only [gap,test,coeffDiff,minus]; omega

theorem reader (p : Good a x y i) (r : Good b u w j) (h : a<b) :
 Reader (piece x y u w) (mass i j) (atLevel a b) (strength x y u w a b i j) := by
 have nz : mass i j ≠ 0 := by
   intro e
   have z := massSign p.scalar r.scalar
   rw [e] at z; revert z; decide
 refine ⟨pieceZero p r,nz,live p r,?_⟩
 intro k s t e f
 cases k
 · exact firstTwo p r h false s t (by simp)
 · exact firstTwo p r h true s t (fun _ => e (by decide))
 · have l : Agree (a+b) (piece x y u w .ad) (piece x y u w .bc) := (nextGood p r).small
   rcases options s t (e (by decide)) (f rfl) with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact ⟨(fixedGap _ _).1,by rw [(fixedGap _ _).2]; simp [test]⟩
   · refine ⟨l,?_⟩
     have z (m : Int) : m = (1-0)*m := by omega
     exact z _
   · exact lastTwo l

/-- Any two distinct positive thresholds and their sum. -/
theorem three (a b : Nat) (ha : 0<a) (h : a<b) :
 ∃ (encode : Word → Tree) (A B : Nat),
 12*(3*A+5) = 65*(vertices (family a false)+1) ∧
 12*(3*B+5) = 65*(vertices (family b false)+1) ∧
 (∀ s, vertices (encode s) = 7+s.length*(2*A+2*B+5)) ∧
 ∀ (s t : Word), s.length=t.length → s≠t →
 FirstAt (atLevel a b (stage s t)) (encode s) (encode t) := by
 obtain ⟨x,y,i,p,e,g⟩ := buildGood a ha
 obtain ⟨u,w,j,r,f,k⟩ := buildGood b (by omega)
 refine ⟨fun s => endCap (Codes.line (piece x y u w) s),vertices x+1,vertices u+1,by omega,by omega,?_,?_⟩
 · intro s
   change vertices (endCap (Codes.line (piece x y u w) s)) = _
   rw [endCap,vertices,Codes.size (pieceSize e f),show vertices bulb=5 by rfl]; omega
 · exact fun _ _ len ne => reading (reader p r h) len ne

#print axioms reader
#print axioms three
end Deletion.Sums
