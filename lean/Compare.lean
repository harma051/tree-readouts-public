import Certified
/- Optional implementation cross-check. No theorem depends on this output. -/
open WalkTree

def bits : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * bits bs

def crossCheck [m : Layout] : IO Unit := do
  for d in [1,2,3,4,5,6] do
    let t := round d
    for w in words d do
      let v := scores (family w) t
      let z := (scores (family w) (2*t)).sum
      IO.println s!"{if m.single then 1 else 0} {d} {bits w} {t} {B (levels d)} {z} {v}"

#eval @crossCheck original
#eval @crossCheck compact
