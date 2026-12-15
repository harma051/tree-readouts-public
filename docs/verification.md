# Checking the finite walk-count construction

Run the commands below from the repository root. Python 3.10+ and Lean 4.19.0 are sufficient for these checks. The Lean build uses the standard library and has no external packages. Keep Python assertions enabled.

## Quick check

```sh
python demo.py
python demo.py --compact
```

Each run constructs the four adjacency lists and updates every vertex for $2t$ rounds. The six distances in row order should be **2, 2, 4, 4, 2, 2**. The demo compares direct sorted matching with counts over all vertices and with twice the Hamming distance.

| Layout | Vertices | $t$ | Midpoints | Common total at $t$ | Total at $2t$ for `00` |
| --- | ---: | ---: | --- | ---: | ---: |
| Original | 112 | 5 | 85, 89 | 6,418 | 488,780 |
| Compact | 72 | 4 | 33, 37 | 1,690 | 48,316 |

## Lean build and independent comparison

[The toolchain file](../lean-toolchain) pins the compiler version. With Lean and Lake available, `lake build` compiles the proof library, including the four explicit trees. To audit from scratch, run one of the following commands.

```sh
python verify.py
python verify.py /path/to/lean
```

[The verifier](../verify.py) creates a fresh directory in the repository, sets `LEAN_PATH` to it, copies the toolchain file and compiles each module from source with warnings treated as errors. It prints source hashes and checks the selected axiom reports. The main theorem uses `propext`, `Classical.choice` and `Quot.sound`. The verifier checks for unexpected dependencies and rejects proof placeholders. The explicit examples require direct kernel computation and can take longer than the other modules.

The two success lines are

```text
PASS: 12 proof and audit modules, 46 dependency reports.
PASS: 252 trees across both layouts. Depth, ports, sorted scores and totals agree.
```

The first line counts selected declaration reports. The second comes from [Compare.lean](../lean/Compare.lean), which evaluates every word of lengths one through six in both layouts. Python checks the depth, both banks of port scores at $t-1$, the complete sorted list at $t$ and the total at $2t$. No theorem relies on these comparisons or on Python.

## Where the proof lives

Start at [`WalkTree.certified`](../lean/Certified.lean). Its input is a layout and a positive dimension. The construction supplies the tree, the update rule and the distinguishing round. To inspect the two specializations in a Lean file under `lean/` after building, use

```lean
import Certified
open WalkTree

#check @certified original
#check @certified compact
#print axioms certified
```

| Question | Source |
| --- | --- |
| Why can common scores be removed after sorting? | [TreeReadout](../lean/TreeReadout.lean) proves cancellation, the center distance and the midpoint readout identity. |
| Does the assembled tree update correctly? | [WalkTree](../lean/WalkTree.lean) defines states and walk reversal. [Switches](../lean/Switches.lean) proves `compile_tick`. |
| When do the port differences arrive? | [Signals](../lean/Signals.lean) tracks the branches and paths. [TreeCube](../lean/TreeCube.lean) derives the score pattern and agreement of earlier totals. |
| Which height works? | [Family](../lean/Family.lean) proves capacity, the order bound and the first weight-dependent total. |
| Are these ordinary unrooted trees? | [Vertices](../lean/Vertices.lean) proves the graph properties. [GraphTheorem](../lean/GraphTheorem.lean) connects the labels to explicit neighbors and allows isomorphisms that move the root. |
| How do the claims fit together? | [Certified](../lean/Certified.lean) collects the theorem and proves the layout savings and clipped readout identity. [Audit](../lean/Audit.lean) reports dependencies. |
| What else is checked? | [FourTrees](../lean/FourTrees.lean) computes the four original examples directly. [Dimension](../lean/Dimension.lean) proves an abstract dimension bound with a natural-number instance. |

## Additional checks

Run `python experiments/tree_cube.py` to check 510 original-layout trees and 43,435 pairs in dimensions 1–8. The script prints each result.

[adversary.py](../experiments/adversary.py) reconstructs the trees from edges and tests how shortening the tails can break the construction. [finite_check.py](../experiments/finite_check.py) regenerates [FourTrees.lean](../lean/FourTrees.lean) from a separate enumeration of the 112-vertex trees.
