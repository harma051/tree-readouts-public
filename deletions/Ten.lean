import Reading
import Tiles
namespace Deletion.Codes
open Tree Signal Hierarchy Mixed

theorem uniformReader {x y : Tree} {q : Nat} {i : Int}
 (g : Good q x y i) (h : 0<q) :
 Reader (tile x y) (factor i) (fun j => level j q) (fun j => gain j x y i q) :=
 ⟨tileZero g,nontrivial g,live g h,tileLaw g h⟩

/-- Ten symbols per position. First disagreement of the row counts,
    column counts or pairing determines the exact deletion threshold. -/
theorem ten (q : Nat) (h : 0<q) :
 ∃ (encode : Word → Tree) (width : Nat),
 12*(3*width+5) = 65*(vertices (family q false)+1) ∧
 (∀ s, vertices (encode s) = 7+s.length*(32*width+8)) ∧
 ∀ (s t : Word), s.length=t.length → s≠t →
 FirstAt (level (stage s t) q) (encode s) (encode t) := by
 obtain ⟨x,y,i,g,e,z⟩ := buildGood q h
 refine ⟨fun s => endCap (line (tile x y) s),vertices x+1,by omega,?_,?_⟩
 · intro s
   change vertices (endCap (line (tile x y) s)) = _
   have w (a) : vertices (tile x y a)+1=32*(vertices x+1)+8 := by rw [tileSize e]
   rw [endCap,vertices,size w,show vertices bulb=5 by rfl]; omega
 · exact fun _ _ len ne => reading (uniformReader g h) len ne

#print axioms ten
end Deletion.Codes
